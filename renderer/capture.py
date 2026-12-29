"""Decode ChristmasTree.splat and reproduce the two pinned views."""

from scene import Model, npy, cuda, provenance, display
from records import Trace, HIT
from PIL import Image
from pathlib import Path
import hashlib, numpy as np, torch

data = Path("inputs")


class RealModel(Model):
    def __init__(self, name="ChristmasTree", file=None):
        self.src = provenance()
        self.name = name
        f = Path(file) if file else data / (name + ".splat")
        if f.suffix == ".splat":
            buf = f.read_bytes()
            sig = hashlib.sha256(buf).hexdigest()
            if name == "ChristmasTree":
                assert (
                    sig
                    == "b302f4caf087b9a382783fb7a34709ef275e42c939c6a8023fdae0480de1c6c1"
                )
            a = np.frombuffer(buf, np.uint8).reshape(-1, 32).copy()
            geo = a.view("<f4")[:, :6]
            self.m = cuda(geo[:, :3])
            self.s = cuda(geo[:, 3:])
            self.q = torch.nn.functional.normalize(
                cuda(a[:, 28:32].astype(float) - 128.0), dim=-1
            )
            self.op = cuda(a[:, 27].astype(np.float64) / 255)
            self.code = cuda(a[:, 24:27].astype(np.float64) / 255)
        else:
            d = np.load(f)
            self.m = cuda(d["xyz"])
            self.s = cuda(d["scale"])
            self.q = torch.nn.functional.normalize(cuda(d["q"]), dim=-1)
            self.op = cuda(d["opacity"])
            self.code = cuda(d["code"])
        self.N = len(self.m)
        self.rgb = torch.where(
            self.code <= 0.04045,
            self.code / 12.92,
            ((self.code + 0.055) / 1.055) ** 2.4,
        ).contiguous()
        self.bg = cuda([[0.0, 0.0, 0.0]])

    def point(self, origin, aim, W=320, H=240, f=1.15, up=(0, -1, 0)):
        origin, aim = np.array(origin), np.array(aim)
        view = aim - origin
        view = view / np.linalg.norm(view)
        right = np.cross(view, up)
        right = right / np.linalg.norm(right)
        down = np.cross(view, right)
        return self.frame(origin, [right, down, view], W, H, f * H)

    def frame(self, origin, R, W, H, f):
        M = np.eye(4)
        M[:3, :3] = R
        M[:3, 3] = -M[:3, :3] @ origin
        self.pos = cuda(origin)
        self.cam = cuda(M[None])
        self.width = W
        self.height = H
        self.K = cuda([[[f, 0, W / 2], [0, f, H / 2], [0, 0, 1]]])
        self.info = dict(
            name=self.name,
            width=W,
            height=H,
            position=origin.tolist(),
            world_to_camera=npy(self.cam[0]).tolist(),
            K=npy(self.K[0]).tolist(),
        )
        return self


def tree(m, az, el, d, W=196, H=260, f=0.93, aim=(0.09, 0.11, 0.19)):
    up = np.array([0.199, 0.112, 1.0])
    up /= np.linalg.norm(up)
    B = np.array([-1.0, 0.0, 0.0])
    B -= B.dot(up) * up
    B /= np.linalg.norm(B)
    A = np.cross(up, B)
    z, r = np.deg2rad([az, el])
    look = (np.cos(z) * B + np.sin(z) * A) * np.cos(r) + up * np.sin(r)
    return m.point(np.array(aim) + look * d, aim, W, H, f, up)


def compose_view(m, az, el, d, W=240, H=180, f=0.78, c=(0.02, -0.075, -0.092), roll=0):
    tree(m, az, el, d, W, H, f, c)
    R = npy(m.cam[0, :3, :3]).copy()
    axis = np.array([0.035, 0.405, 0.913])
    vec = R @ axis
    angle = np.arctan2(-vec[0], -vec[1]) + roll
    R0 = np.array(
        [
            [np.cos(angle), -np.sin(angle), 0],
            [np.sin(angle), np.cos(angle), 0],
            [0, 0, 1],
        ]
    )
    return m.frame(npy(m.pos), R0 @ R, W, H, f * H)


PA = (109, 1237)


def base_eye(m):
    compose_view(m, 0, -5, 1.78, W=228, H=174, f=0.86)
    o = npy(m.pos).astype(float)
    R = npy(m.cam[0, :3, :3]).astype(float)
    return o, R


def pan(
    m,
    delta=0.0,
    W=720,
    H=400,
    focal=275.0,
    ox=0.0,
    oy=0.0,
    pitch=0.0,
    eye=None,
    up=None,
):
    o, orig = base_eye(m)
    if eye is not None:
        o = np.asarray(eye)
    a, b = npy(m.m[list(PA)]).astype(float)
    d = (b - a) / np.linalg.norm(b - a)
    look = (a + b) / 2 - o
    u = look - d.dot(look) * d
    u /= np.linalg.norm(u)
    v = np.cross(d, u)
    v /= np.linalg.norm(v)
    rad = np.deg2rad(pitch)
    f = u * np.cos(rad) + v * np.sin(rad)
    F = f * np.cos(delta) + d * np.sin(delta)
    if up is None:
        up = np.array([0.035, 0.405, 0.913])
    right = np.cross(F, up)
    right /= np.linalg.norm(right)
    down = np.cross(F, right)
    m.frame(o, [right, down, F], W, H, focal)
    m.K[0, 0, 2] += ox
    m.K[0, 1, 2] += oy
    m.info.update(delta=float(delta), pitch=float(pitch), K=npy(m.K[0]).tolist())
    return m


def position(m, az, el, r):
    tree(m, az, el, r, aim=(0.02, -0.075, -0.092))
    return npy(m.pos).astype(float)


def realcam(
    m,
    sign,
    az=15,
    el=-15,
    radius=1.85,
    W=768,
    H=480,
    rel=1.28,
    ox=-0.38,
    oy=0.0,
    pitch=-8,
    ang=6e-6,
):
    eye = position(m, az, el, radius)
    return pan(m, sign * ang, W, H, rel * H, W * ox, H * oy, pitch, eye=eye)


