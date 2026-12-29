#pragma once
// One extra piece on small rays. The recipe table gives insertion positions,
// independent of the scene. Each recipe moves one of the two strongest opacities
// across the other, keeping the relative order of all remaining labels.
#include "recipes.cuh"
namespace one_piece {
struct Line {
    Vec a,b;
};
struct Choice {
    float err, w;
    unsigned recipe;
};
__device__ __forceinline__ void probe(Choice& best,Vec diff,Vec d,float num,float den,
                                      unsigned recipe) {
    float w = __saturatef(__fdividef(num,den));
    float e = (diff - d*w).norm();
    if (e < best.err)
        best = {e,w,recipe};
}
__device__ __forceinline__ void minimax(Choice& best,Vec y, Line c,unsigned code) {
    Vec r=y-c.a, d=c.b-c.a;
    // A minimum of max |r_i - w*d_i| occurs at an endpoint, a zero or
    // an intersection of two signed affine functions.
    probe(best,r,d,0,1,code);
    probe(best,r,d,1,1,code);
    probe(best,r,d,r.x,d.x,code);
    probe(best,r,d,r.y,d.y,code);
    probe(best,r,d,r.z,d.z,code);
    probe(best,r,d,r.x+r.y,d.x+d.y,code);
    probe(best,r,d,r.x-r.y,d.x-d.y,code);
    probe(best,r,d,r.x+r.z,d.x+d.z,code);
    probe(best,r,d,r.x-r.z,d.x-d.z,code);
    probe(best,r,d,r.y+r.z,d.y+d.z,code);
    probe(best,r,d,r.y-r.z,d.y-d.z,code);
}
// The code encodes which label is duplicated, the position of the other
// label in the shorter list and the two insertion slots.
template<bool render>
__device__ __forceinline__ Line evaluate(const Series* data,int n,int i,int j,
                                         unsigned code,float w) {
    int p=(code & 512u) ? j:i, q=p==i?j:i;
    int s=(code>>6)&7, f=(code>>3)&7, b=code&7;
    unsigned rest=((1u<<n)-1u)&~((1u<<p)|(1u<<q));
    float t=1.f,u=1.f;
    float opacity=data[p].alpha;
    float head=(1.f-w)*opacity;
    float tail=render ? __fdiv_rn(w*opacity,1.f-head) : 0.f;
    Line line={};
#pragma unroll 1
    for (int k=0;k<=n;k++) {
        bool front=k==f, back=k==b+1;
        int id=p;
        if (!front && !back) {
            if (k==s+1) id=q;
            else {
                id=__ffs(rest)-1;
                rest&=rest-1;
            }
        }
        auto a=data[id];
        Vec c={a.x,a.y,a.z};
        if constexpr(render) {
            float alpha=front?head:back?tail:a.alpha;
            line.a=line.a+c*(t*alpha);
            t*=1.f-alpha;
        } else {
            if(!back) {
                line.a=line.a+c*(t*a.alpha);
                t*=1.f-a.alpha;
            }
            if(!front) {
                line.b=line.b+c*(u*a.alpha);
                u*=1.f-a.alpha;
            }
        }
    }
    return line;
}
__device__ __noinline__ bool attempt(const Series* a,int n,int lane,Vec goal,float Q,Vec* result,
                                      int* flag,float* journal) {
    float alpha=lane<n ? a[lane].alpha : 0.f;
    unsigned x=__float_as_uint(alpha);
    unsigned top=__reduce_max_sync(ALL,x);
    int i=__ffs(__ballot_sync(ALL,x==top))-1;
    x=lane==i?0:x;
    top=__reduce_max_sync(ALL,x);
    int j=__ffs(__ballot_sync(ALL,x==top))-1;
    Choice best={2.f,0,0};
    int start=offsets[n], end=offsets[n+1];
    for(int k=start+lane;k<end;k+=32) {
        unsigned code=recipes[k];
        auto edges=evaluate<false>(a,n,i,j,code,0);
        minimax(best,goal,edges,code);
    }
    unsigned win=__reduce_min_sync(ALL,__float_as_uint(best.err));
    int owner=__ffs(__ballot_sync(ALL,__float_as_uint(best.err)==win))-1;
    unsigned recipe=__shfl_sync(ALL,best.recipe,owner);
    float w=__shfl_sync(ALL,best.w,owner);
    if(!(w>0 && w<1 && __uint_as_float(win)+Q<.00970f)) return false;
    Vec rgb=evaluate<true>(a,n,i,j,recipe,w).a;
    if(!((rgb-goal).norm()+Q<.00980f))return false;
    if(!lane) {
        *result=rgb;
        *flag=5;
        if(journal) {
            journal[0]=float(i);
            journal[1]=float(j);
            journal[2]=float(recipe);
            journal[3]=w;
        }
    }
    return true;
}
} // namespace one_piece
