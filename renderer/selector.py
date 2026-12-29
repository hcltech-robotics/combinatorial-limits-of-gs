"""Single camera, one RGB frame, integral tiles. Identical stock projection and tile keys."""
from pathlib import Path
import ctypes as ct
import torch
from records import ptr,stream
from gsplat.cuda._wrapper import fully_fused_projection_with_ut,isect_tiles,isect_offset_encode
def project(m):
    W,H=m.width,m.height
    if W%16 or H%16 or W<=0 or H<=0: raise ValueError('This experiment requires integral 16-pixel tiles')
    radii,means2d,depths,_,_=fully_fused_projection_with_ut(
        m.m,m.q,m.s,m.op,m.cam,m.K,W,H,eps2d=.3,near_plane=.01,far_plane=1000.,radius_clip=0.,
        calc_compensations=False,camera_model='pinhole')
    _,isect_ids,ids=isect_tiles(means2d,radii,depths,16,W//16,H//16,n_images=1)
    offset=isect_offset_encode(isect_ids,1,W//16,H//16)
    return dict(isect_offsets=offset,flatten_ids=ids,opacities=m.op[None])
class Layout:
    def __init__(self,m,lib='selective'):
        self.m=m;self.lib=ct.CDLL(str(Path('.work/'+lib+'.so').resolve()))
        self.capacity=0;self.size=0;self.storage=None
        self.local=torch.empty((m.N,64),device='cuda',dtype=torch.uint8)
        self.stage()
    def stage(self):
        m=self.m
        ts=m.m,m.q,m.s,m.op,m.rgb
        if any((not x.is_contiguous()) or (not x.is_cuda) or x.dtype!=torch.float32 for x in ts):
            raise TypeError('The capture requires contiguous float32 CUDA arrays.')
        if m.bg.shape!=(1,3) or bool(torch.count_nonzero(m.bg)):
            raise ValueError('This capture assumes black background.')
        r=self.lib.stage(m.N,*map(ptr,(m.m,m.q,m.s,m.op,m.rgb,self.local)),stream())
        if r:raise RuntimeError(f'Cannot pack scene, CUDA error {r}')
    def run(self,z):
        self.z=z
        m=self.m;ids=z['flatten_ids'];self.size=n=ids.numel()
        if n>2**29:raise ValueError("Too many tile intersections")
        if n>self.capacity or self.storage is None:
            self.capacity=max(n,1)
            self.storage=torch.empty((self.capacity,64),device='cuda',dtype=torch.uint8)
        ts=m.cam,m.K,self.local,ids,self.storage
        assert all(t.is_contiguous() and t.is_cuda for t in ts)
        e=self.lib.plan(m.width,m.height,n,*map(ptr,ts),stream());assert not e,e
        return self
    def args(self):
        m=self.m
        return [m.width,m.height,self.size,*map(ptr,(m.cam,m.K,self.z['isect_offsets'],self.z['flatten_ids'],self.storage))]


class Selective(Layout):
    """Static scene, fixed intrinsics dimensions. Refresh stage() after scene edits.

    Calls reuse scratch buffers and return a borrowed image. Clone a frame before
    the next render if it needs to survive. This comparator is inference only.
    """
    def __init__(self,m,lib='selective',record=False):
        super().__init__(m,lib)
        self.frame=torch.empty((m.height,m.width,3),device='cuda')
        self.target=torch.empty_like(self.frame)
        self.Q=torch.empty((m.height,m.width),device='cuda')
        self.depth=torch.empty_like(self.Q,dtype=torch.int32)
        self.mark=torch.empty_like(self.depth)
        self.jobs=torch.empty((m.height*m.width*7+8,),dtype=torch.int32,device='cuda')
        self.counts=self.jobs[:m.height*m.width].view(m.height,m.width)
        self.journal=torch.zeros((*self.mark.shape,20),device='cuda')if record else None
    def run(self,z):
        if tuple(self.frame.shape)!=(self.m.height,self.m.width,3):raise ValueError("Create fresh buffers for a new size")
        super().run(z)
        n=((self.size+31)//32+self.m.width*self.m.height//256)*256
        if not hasattr(self,'bits') or self.bits.numel()<n:
            self.bits=torch.empty((n,),device='cuda',dtype=torch.int32)
        return self
    def mask(self):
        r=self.lib.tilemask(*self.args(),ptr(self.counts),ptr(self.bits),stream());assert not r,r
    def shader(self,lim=14,tol=.006,gate=.0037,stop=.0028):
        r=self.lib.scene(*self.args(),*map(ptr,(self.frame,self.target,self.Q,self.depth,self.mark,self.counts,self.bits,self.journal)),ct.c_float(tol),ct.c_float(gate),ct.c_float(stop),lim,stream());assert not r,r
        return self.frame
    def forward(self):
        z=project(self.m);self.run(z);self.mask();self.shader()
        if self.pending():
            raise RuntimeError('One or more rays are unresolved. Run render_checked for the interval fallback.')
        return self.frame
    def pending(self):
        return int(self.jobs[self.m.width*self.m.height+6].item())
    def render_checked(self):
        """Full pass with an independent CPU enclosure fallback on flagged pixels."""
        z=project(self.m);self.run(z);self.mask();self.shader()
        failed=self.pending()
        if failed:
            from validation import rescue
            rescue(self,z)
        return self.frame,failed
