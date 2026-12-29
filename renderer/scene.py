"""Pinned gsplat surface and shared display transfer."""

import os, json, hashlib
from pathlib import Path
import numpy as np
from PIL import Image, ImageDraw
import torch
import gsplat
from pin import provenance
from reference import OPTIONS


def display(y):
    v = np.clip(y, 0.0, 1.0)
    return np.rint(
        np.where(v <= 0.0031308, 12.92 * v, 1.055 * v ** (1 / 2.4) - 0.055) * 255
    ).astype("uint8")


def npy(a):
    return a.detach().cpu().numpy()


def cuda(a):
    return torch.as_tensor(a, dtype=torch.float32, device="cuda").contiguous()


class Model:
    def render(self):
        return gsplat.rasterization(
            self.m,
            self.q,
            self.s,
            self.op,
            self.rgb,
            self.cam,
            self.K,
            self.width,
            self.height,
            near_plane=0.01,
            far_plane=1000.0,
            backgrounds=self.bg,
            **OPTIONS,
        )

    def isolate(self, i):
        sl = slice(i, i + 1)
        return gsplat.rasterization(
            self.m[sl],
            self.q[sl],
            self.s[sl],
            self.op[sl],
            torch.ones_like(self.rgb[sl]),
            self.cam,
            self.K,
            self.width,
            self.height,
            near_plane=0.01,
            far_plane=1000.0,
            backgrounds=self.bg,
            **OPTIONS,
        )[0][0, :, :, 0]
