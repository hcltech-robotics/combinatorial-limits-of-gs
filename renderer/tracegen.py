"""Build a separate observer from the installed, hash-checked gsplat CUDA file.

Never edit the stock package. Retain the original ray creation, shared layout,
and opacity evaluation, including the cutoff. Continue after early termination to
recover all isolated responses. Save the stopped and complete replays separately.
"""

import hashlib
from pathlib import Path
from reference import SOURCE_SHA256


def generate(root):
    file = "cuda/csrc/RasterizeToPixelsFromWorld3DGSFwd.cu"
    raw = (root.parent / file).read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256[file]:
        raise ValueError("Different gsplat source")
    base = raw.decode()
    src = base[
        base.index("#include <cooperative_groups.h>") : base.index(
            "template <uint32_t CDIM>\nvoid launch_"
        )
    ]
    src = src.replace('#include "Rasterization.h"', "")
    src = src.replace(
        "namespace gsplat {",
        """
namespace gsplat {
struct Hit { int id; float alpha; double mu,sd; };
struct Row {float via[3]; float all[3]; float trans; float total;};
static_assert(sizeof(Hit)==24);
""",
    )
    src = src.replace("rasterize_to_pixels_from_world_3dgs_fwd_kernel", "log_rays")
    src = src.replace(
        "int32_t *__restrict__ last_ids",
        """int32_t *__restrict__ last_ids,
    int x0,int y0,int w,int h, int* counts,int* active,Row* replay,const int* start,Hit* hits,float* rays""",
    )
    src = src.replace("block.group_index().y", "(block.group_index().y+y0/tile_size)").replace(
        "block.group_index().z", "(block.group_index().z+x0/tile_size)"
    )
    src = src.replace(
        "bool inside = (i < image_height && j < image_width);",
        """bool inside=i>=y0 && j>=x0 && i<y0+h && j<x0+w;
    int r=(int(i)-y0)*w+(int(j)-x0);
    if(inside&&!hits) for(int k=0;k<3;k++){rays[6*r+k]=ray_o[k];rays[6*r+3+k]=ray_d[k];}
    Row rr={};
    int number=0,nexec=0;
    bool halted=false; float Q=1.f;""",
    )
    # The public entry point does not support arbitrary masks or backgrounds.
    src = (
        src[: src.index("            const float next_T = T *")]
        + """
            const int label=id_batch[t];
            if(hits){
                vec3 v=iscl_rot*ray_d;
                double vv=double(v.x)*v.x+double(v.y)*v.y+double(v.z)*v.z;
                double uv=double(gro.x)*v.x+double(gro.y)*v.y+double(gro.z)*v.z;
                hits[start[r]+number]={label,alpha,-uv/vv,1.0/sqrt(vv)};
            } else {
                float next=T*(1.f-alpha);
                if(next<=1e-4f)halted=true;
                float e=T*alpha,f=Q*alpha;
                for(int c=0;c<3;c++){
                    if(!halted)rr.via[c]+=colors[3*label+c]*e;
                    rr.all[c]+=colors[3*label+c]*f;
                }
                if(!halted){nexec++;T=next;}
                Q*=1.f-alpha;
            }
            number++;
        }
    }
    if(inside&&!hits){
        counts[r]=number;active[r]=nexec;
        rr.trans=T;rr.total=Q;replay[r]=rr;
    }
}
extern "C" int observe(int W,int H,int x,int y,int w,int h,int n,int N,
    const float* view,const float* K,const vec3* means,const vec4* quat,
    const vec3* scales,const float* op,const float* colors,const int* ids,
    const int* offsets,int* counts,int* active,Row* replay,const int* start,Hit* hits,
    float* rays,cudaStream_t st){
    dim3 threads(16,16),blocks(1,(y%16+h+15)/16,(x%16+w+15)/16);

    log_rays<3,float><<<blocks,threads,256*(sizeof(int)+sizeof(vec4)+sizeof(mat3)),st>>>(
        1,1,N,n,false,means,quat,scales,colors,op,nullptr,nullptr,W,H,16,(W+15)/16,(H+15)/16,
        view,nullptr,K,CameraModelType::PINHOLE,UnscentedTransformParameters{},ShutterType::GLOBAL,
        nullptr,nullptr,nullptr,FThetaCameraDistortionParameters{},offsets,ids,
        reinterpret_cast<float*>(replay),rays,counts,x,y,w,h,counts,active,replay,start,hits,rays);
    return int(cudaGetLastError());
}
} // namespace
"""
    )
    # Remove unused stock output address offsets and mask branch to avoid aliasing.
    src = src[: src.index("    render_colors += iid")] + src[src.index("    float px =") :]
    src = (
        src[: src.index("    // when the mask is provided")]
        + src[src.index("    // have all threads") :]
    )
    return "#include <cuda_runtime.h>\n" + src
