"""Extract all isolated opacities in gsplat tile order. Check the actual early-stop image."""

import ctypes as ct
import json
from pathlib import Path
import numpy as np
import torch
from PIL import Image
from scene import Model, display, npy

HIT = np.dtype([("id", "<i4"), ("a", "<f4"), ("mu", "<f8"), ("sd", "<f8")])


def ptr(t):
    return ct.c_void_p(t.data_ptr()) if t is not None else None


def stream():
    return ct.c_void_p(torch.cuda.current_stream().cuda_stream)


class Trace:
    def __init__(self, model, rect):
        self.m = model
        self.rect = rect
        self.x, self.y, self.w, self.h = rect
        if (
            min(self.x, self.y) < 0
            or self.w < 1
            or self.h < 1
            or self.x + self.w > model.width
            or self.y + self.h > model.height
        ):
            raise ValueError(rect)
        self.sl = np.s_[self.y : self.y + self.h, self.x : self.x + self.w]
        self.c = ct.CDLL(str(Path(".work/trace.so").resolve()))
        self.N = self.w * self.h

        def fresh(*shape, dtype=torch.int32):
            return torch.empty(shape, device="cuda", dtype=dtype)

        self.count = fresh(self.N)
        self.prefix = fresh(self.N)
        self.replay = fresh(self.N, 8, dtype=torch.float32)
        self.rays = fresh(self.N, 6, dtype=torch.float32)
        self.start = fresh(self.N + 1)
        self.start[0] = 0
        self.buffer = None
        self.capacity = 0

    def _call(self, meta, hits=None):
        m = self.m
        ts = (
            m.cam,
            m.K,
            m.m,
            m.q,
            m.s,
            meta["opacities"],
            m.rgb,
            meta["flatten_ids"],
            meta["isect_offsets"],
            self.count,
            self.prefix,
            self.replay,
            self.start,
            hits,
            self.rays,
        )
        if not all(t is None or (t.is_cuda and t.is_contiguous()) for t in ts):
            raise ValueError("Non-contiguous input")
        r = self.c.observe(
            m.width,
            m.height,
            *self.rect,
            meta["flatten_ids"].numel(),
            m.N,
            *map(ptr, ts),
            stream(),
        )
        if r:
            raise RuntimeError(f"CUDA trace launch failed with {r}")

    def run(self, meta):
        self._call(meta)
        torch.cumsum(self.count, dim=0, out=self.start[1:], dtype=torch.int32)
        n = int(self.start[-1].item())
        if n < 0 or n > 100_000_000:
            raise RuntimeError("Invalid hit count")
        if self.buffer is None or n > self.capacity:
            self.capacity = max(1, n)
            self.buffer = torch.empty((self.capacity, 24), dtype=torch.uint8, device="cuda")
        self.hits = self.buffer[:n]
        self._call(meta, self.buffer)
        return self

    def check(self, v, a):
        stock = npy(v[0][self.sl]).reshape(-1, 3)
        alpha = npy(a[0][self.sl]).reshape(-1)
        rep = npy(self.replay)
        delta = np.abs(rep[:, :3] - stock).max(-1)
        switched = npy(self.count) != npy(self.prefix)
        diff = np.abs(rep[:, 3:6] - stock).max(-1)
        c = npy(self.count)
        info = dict(
            roi=list(self.rect),
            rays=int(c.size),
            hits=int(c.sum()),
            empty=int((c == 0).sum()),
            counts=np.percentile(c, [0, 1, 5, 10, 25, 50, 75, 90, 95, 99, 100]).tolist(),
            replay_max=float(delta.max()),
            mismatch=int(np.sum(delta != 0)),
            early_exit=int(switched.sum()),
            no_stop_max=float(diff.max()),
            alpha_max=float(np.abs(1 - rep[:, 6] - alpha).max()),
        )
        if max(info["replay_max"], info["alpha_max"]) > 2e-6:
            raise ValueError(info)
        return info

    def host(self):
        hits = npy(self.hits).view(HIT).reshape(-1)
        return dict(
            start=npy(self.start),
            hits=hits,
            prefix=npy(self.prefix),
            rays=npy(self.rays),
            replay=npy(self.replay),
        )

    def isolated_check(self, records, coords):
        maxerr = 0.0
        err = 0
        total = 0
        for x, y in coords:
            j = (y - self.y) * self.w + x - self.x
            a, b = records["start"][j : j + 2]
            for hit in records["hits"][a:b]:
                assert isinstance(hit["id"], np.int32)
                true = self.m.isolate(int(hit["id"]))[y, x].item()
                gap = abs(true - float(hit["a"]))
                total += 1
                err += int(gap != 0)
                maxerr = max(gap, maxerr)
        return dict(total=total, nonzero=err, max_abs=maxerr)
