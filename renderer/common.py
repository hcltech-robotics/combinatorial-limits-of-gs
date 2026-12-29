"""Frozen inputs, stock comparator and measurement helpers."""
from pathlib import Path
import ctypes as ct
import time,json,hashlib
import torch,numpy as np
from scipy.special import ndtri,roots_legendre
from capture import RealModel,realcam,npy
from records import Trace,HIT,ptr,stream

W,H=768,480
RECT=(0,0,W,H)
PATCH=(158,208,64,64)
CAM=dict(az=14,el=-16,radius=2.0,W=W,H=H,rel=1.15,ox=-.38,oy=0.,pitch=-4,ang=6e-6)
HOLDOUT=dict(CAM,az=18.5,el=-13.5,radius=2.07,pitch=-3.4,ang=.031)
def pose(m,name):
    if name not in ('A','B','C'):raise ValueError(name)
    return realcam(m,-1 if name=='A' else 1,**(HOLDOUT if name=='C' else CAM))
def norm(a,b):return np.abs(a.astype('f8')-b.astype('f8')).max(-1)
def summary(a):
    low,median,high=np.percentile(a,[10,50,90])
    return dict(p10=float(low),median=float(median),p90=float(high))
def stamp():
    torch.cuda.synchronize()
    return time.perf_counter_ns()
def save(name,data):
    d=Path('reports');d.mkdir(exist_ok=True)
    (d/(name+'.json')).write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
def sha(a):return hashlib.sha256(memoryview(np.ascontiguousarray(a))).hexdigest()
def cpu(a):
    if not a.flags.c_contiguous: raise ValueError('noncontiguous array')
    return ct.c_void_p(a.ctypes.data)
def dll(name):return ct.CDLL(str(Path('.work/'+name+'.so').resolve()))
class Previous:
    def __init__(self, t, gate=.007, ledger=False):
        x, w = roots_legendre(16)
        self.q = torch.tensor(
            np.stack([ndtri(0.5 * (1 + x)), 0.5 * w], axis=1),
            device="cuda",
            dtype=torch.float32,
        )
        self.lib = ct.CDLL(str(Path(".work/fir_select.so").resolve()))
        self.t = t
        self.gate = gate
        self.proposal = torch.empty((t.h, t.w, 3), device="cuda")
        self.mark = torch.empty((t.h, t.w), device="cuda", dtype=torch.int32)
        self.log = torch.zeros((t.h, t.w, 17), device="cuda")
        self.perms = (
            torch.full((t.h, t.w, 4, 32), 255, device="cuda", dtype=torch.uint8)
            if ledger
            else None
        )

    def run(self, v):
        t = self.t
        assert v.shape == (1, t.m.height, t.m.width, 3) and v.is_contiguous()
        r = self.lib.mixer(
            t.x,
            t.y,
            t.m.width,
            t.w,
            t.N,
            ptr(t.start),
            ptr(t.hits),
            ptr(t.m.rgb),
            ptr(v),
            len(self.q),
            ptr(self.q),
            ptr(self.proposal),
            ptr(self.mark),
            ptr(self.log),
            ptr(self.perms),
            ct.c_float(self.gate),
            stream(),
        )
        if r:
            raise RuntimeError("mixer launch failed: " + str(r))
