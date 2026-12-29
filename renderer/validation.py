"""Independent per-frame validator. The renderer has no access to the reference."""

from common import (
    Trace,
    Previous,
    RECT,
    HIT,
    RealModel,
    pose,
    norm,
    stamp,
    dll,
    cpu,
    sha,
    npy,
    save,
)
from records import ptr
from selector import Selective
from scipy.special import roots_legendre
from itertools import combinations
import numpy as np
import torch
import time, ctypes as ct
from pathlib import Path


def host(t):
    buff = torch.empty_like(t.hits, device="cpu", pin_memory=True)
    buff.copy_(t.hits)
    return dict(start=npy(t.start), hits=buff.numpy().view(HIT).reshape(-1), rgb=npy(t.m.rgb))


def integral(data, ids=None, order=8, step=2.0, direct=False):
    n = len(data["start"]) - 1
    ids = np.arange(n, dtype="i4") if ids is None else np.ascontiguousarray(ids, dtype="i4")
    x, w = roots_legendre(order)
    out = np.empty((len(ids), 3))
    mass = np.empty(len(ids))
    dll("integral").integrate(
        len(ids),
        cpu(ids),
        cpu(data["start"]),
        cpu(data["hits"]),
        cpu(data["rgb"]),
        cpu(out),
        cpu(mass),
        order,
        cpu(x),
        cpu(w),
        ct.c_double(step),
        int(direct),
        8,
    )
    if not np.isfinite(out).all() or not np.isfinite(mass).all():
        raise ValueError("Invalid integral")
    return out, mass


def domains(data):
    h = data["hits"]
    if np.diff(data["start"]).max() > 1024:
        raise ValueError("The verifier covers at most 1,024 accepted labels per ray")
    for batch in range(0, len(h), 1_000_000):
        a = h[batch : batch + 1_000_000]
        s, z = a["sd"], a["mu"]
        ok = (
            (s > 1e-8)
            & (s < 10)
            & (z > 7.51 * s)
            & (1000 - z > 7.51 * s)
            & (a["a"] >= 0.003)
            & (a["a"] < 0.9995)
        )
        if not np.all(ok):
            raise ValueError("Outside the verified finite-ray domain")
    if not np.all((0 <= data["rgb"]) & (data["rgb"] <= 1)):
        raise ValueError("Expected colours between 0 and 1")


def enclose(lib, data, ids, cells):
    ids = np.ascontiguousarray(ids, dtype="i4")
    box = np.empty((len(ids), 3, 2))
    lib.fieldbox(
        len(ids),
        cpu(ids),
        cpu(data["start"]),
        cpu(data["hits"]),
        cpu(data["rgb"]),
        cells,
        cpu(box),
        8,
    )
    return box


def replay(data, keys, record, marks, image):
    r = np.empty(marks.size)
    dll("replay").replay(
        len(r),
        cpu(data["start"]),
        cpu(data["hits"]),
        cpu(data["rgb"]),
        cpu(marks),
        cpu(record),
        cpu(keys),
        cpu(image),
        cpu(r),
        8,
    )
    if not np.all(np.isfinite(r)) or r.max() > 2e-5:
        raise RuntimeError(("Replay discrepancy", r.max()))
    return r


def distance(box, img):
    return np.nextafter(np.abs(img.reshape(-1, 3, 1) - box).max(axis=(1, 2)), np.inf)


def audit(data, img, replay_radius=None, goal=0.01):
    lib = dll("interval")
    t = time.perf_counter()
    domains(data)
    sizes = np.diff(data["start"])
    n = len(sizes)
    ids = np.flatnonzero(sizes)
    if not np.isfinite(img).all() or not (img.reshape(-1, 3)[sizes == 0] == 0).all():
        raise ValueError("Invalid image")
    box = np.zeros((n, 3, 2))
    used = np.zeros(n, np.int32)
    rows = []
    if replay_radius is None:
        replay_radius = np.zeros(n)
    for k in [16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]:
        if len(ids) == 0:
            break
        t0 = time.perf_counter()
        b = enclose(lib, data, ids, k)
        if k == 16:
            box[ids] = b
        else:
            box[ids, :, 0] = np.maximum(box[ids, :, 0], b[:, :, 0])
            box[ids, :, 1] = np.minimum(box[ids, :, 1], b[:, :, 1])
        used[ids] = k
        u = distance(box, img)
        if not np.all(box[:, :, 0] <= box[:, :, 1]):
            raise ValueError("Inconsistent enclosures")
        count = len(ids)
        ids = np.flatnonzero(
            np.nextafter(u + replay_radius, np.inf) >= (goal if k < 256 else 0.01) - 1e-13
        )
        rows.append(
            dict(cells=k, rays=count, unresolved=len(ids), seconds=time.perf_counter() - t0)
        )
    u = distance(box, img)
    legal = np.nextafter(u + replay_radius, np.inf)
    stats = dict(
        steps=rows,
        seconds=time.perf_counter() - t,
        upper=float(u.max()),
        upper_including_stack_replay=float(legal.max()),
        unresolved=int(np.sum(legal >= 0.01 - 1e-13)),
    )
    return stats, box, u, used


def inspect(m, v, z, t, g):
    # The regular build and an instrumented build must agree bit for bit.
    w = Selective(m, lib="check", record=True)
    keys = torch.zeros((len(t.hits), 4), dtype=torch.int32, device="cuda")
    status = torch.zeros(2, dtype=torch.int32, device="cuda")
    r = w.lib.bind_audit(*map(ptr, (t.start, t.hits, keys, status)))
    assert r == 0
    y = w.forward()
    assert torch.equal(g.frame, y) and torch.equal(g.mark, w.mark) and torch.equal(g.Q, w.Q), [
        int((aa != bb).sum()) for aa, bb in [(g.frame, y), (g.mark, w.mark), (g.Q, w.Q)]
    ]
    assert torch.equal(w.counts.ravel(), t.count) and torch.equal(g.counts, w.counts)
    assert (npy(status) == 0).all(), npy(status)
    for name in ["opacities", "flatten_ids", "isect_offsets"]:
        assert torch.equal(g.z[name], z[name])
    raw = torch.empty_like(keys, device="cpu", pin_memory=True)
    raw.copy_(keys)
    return raw.numpy().view("u4"), npy(w.journal), npy(status).tolist()


def capture(name):
    m = pose(RealModel(), name)
    v, a, z = m.render()
    stock = npy(v[0]).copy()
    t = Trace(m, RECT).run(z)
    dbg = t.check(v, a)
    assert dbg["replay_max"] == 0 and dbg["alpha_max"] == 0
    b = Previous(t)
    old = v.clone()
    b.run(old)
    g = Selective(m)
    y, failed = g.render_checked()
    print(name, "trace", dbg["hits"], "max n", dbg["counts"][-1], "fallback", failed, flush=True)
    if failed:
        raise RuntimeError("Expected full coverage in these fixed captures")
    keys, record, status = inspect(m, v, z, t, g)
    print(name, "all accepted IDs, opacities and double profiles matched", status, flush=True)
    data = host(t)
    t0 = time.perf_counter()
    image = npy(y)
    mark = npy(g.mark)
    radii = replay(data, keys, record, mark, image)
    sec = time.perf_counter() - t0
    print(name, "interval stack replay", radii.max(), sec, flush=True)
    arrays = dict(
        img=image,
        mark=mark,
        stock=stock,
        matched=npy(t.replay)[:, 3:6].reshape(y.shape).copy(),
        prev=npy(old[0]),
        previous_mark=npy(b.mark),
        counts=npy(g.counts),
        estimate=npy(g.target),
        Q=npy(g.Q),
        rounds=npy(g.depth),
        prefix=record[:, :, 18].astype("i4"),
        iters=record[:, :, 16].astype("i4"),
        radius=radii.reshape(mark.shape),
    )
    report = dict(
        camera=m.info,
        model=m.src,
        check=dbg,
        failed=failed,
        profile_mismatches=status,
        stack_replay_max=float(radii.max()),
        stack_replay_seconds=sec,
        hashes={k: sha(v) for k, v in arrays.items()},
        trace_sha256=sha(data["hits"]),
        keys_sha256=sha(keys),
    )
    return arrays, data, report


def support_mixture(h, rgb, goal, slack):
    """Project onto at most four whole-order colours. No target from quadrature."""
    a = h["a"].astype("f8")
    c = rgb[h["id"]].astype("f8")

    def stack(ids):
        w = a[ids] * np.r_[1.0, np.cumprod(1.0 - a[ids][:-1])]
        return w @ c[ids]

    ids = np.arange(len(h))
    vertices = [stack(ids)]
    orders = [ids]
    result = vertices[0]
    w = np.array([1.0])
    for _ in range(96):
        if np.max(abs(result - goal)) < slack:
            return result.astype("f4"), orders, w
        if len(vertices) == 4:
            break
        d = goal - result
        ids = np.argsort(-(c @ d), kind="stable")
        vertices.append(stack(ids))
        orders.append(ids)
        best = None
        for k in range(1, len(vertices) + 1):
            for choice in combinations(range(len(vertices)), k):
                v = np.stack([vertices[i] for i in choice])
                if k > 1:
                    x = np.linalg.lstsq((v[1:] - v[0]).T, goal - v[0], rcond=None)[0]
                    weights = np.r_[1.0 - x.sum(), x]
                else:
                    weights = np.ones(1)
                if np.any(weights < 0):
                    continue
                point = weights @ v
                dist = float(np.dot(point - goal, point - goal))
                if best is None or dist < best[0]:
                    best = (dist, choice, point, weights)
        if best is None:
            break
        _, idx, result, w = best
        vertices = [vertices[i] for i in idx]
        orders = [orders[i] for i in idx]
    raise RuntimeError("No verified legal mixture found. Ray remains unresolved.")


def rescue(g, z, force=None):
    """Independent slow path. A failed proof raises before any image is returned."""
    marks = npy(g.mark).reshape(-1)
    ids = np.flatnonzero(marks < 0) if force is None else np.asarray(force, dtype="i4")
    if not len(ids):
        return []
    if np.any((ids < 0) | (ids >= marks.size)):
        raise IndexError("Invalid ray")
    m = g.m
    t = Trace(m, (0, 0, m.width, m.height)).run(z)
    d = host(t)
    domains(d)
    lib = dll("interval")
    certs = []
    for p in ids:
        h = d["hits"][slice(*d["start"][p : p + 2])]
        if not len(h):
            certs.append((int(p), np.zeros(3, "f4"), 0, 0.0, 0))
            continue
        for k in [16, 32, 64, 128, 256, 512, 1024, 2048, 4096]:
            box = enclose(lib, d, [p], k)[0]
            if (box[:, 1] - box[:, 0]).max() < 0.006:
                break
        else:
            raise RuntimeError(f"Outward enclosure unresolved on ray {p}")
        result, orders, w = support_mixture(h, d["rgb"], box.mean(1), 0.0045)
        err = float(np.nextafter(np.abs(box - result[:, None]).max(), np.inf))
        if not err < 0.01 - 1e-13:
            raise RuntimeError(f"Fallback unresolved on ray {p}")
        certs.append((int(p), result, len(orders), err, k))
    for p, result, k, err, cells in certs:
        g.frame.view(-1, 3)[p].copy_(torch.as_tensor(result, device="cuda"))
        g.mark.view(-1)[p] = k
        g.target.view(-1, 3)[p].copy_(g.frame.view(-1, 3)[p])
        g.Q.view(-1)[p] = float(np.nextafter(np.float32(err), np.float32(np.inf)))
        g.depth.view(-1)[p] = -cells
    if bool((g.mark < 0).any()):
        raise RuntimeError("Some rays remain unresolved")
    g.jobs[m.width * m.height + 6].zero_()
    return certs
