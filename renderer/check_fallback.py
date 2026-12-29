"""Exercise the CPU fallback by marking a few view A pixels unresolved. Untimed."""

import numpy as np
import torch

from common import RECT, W, RealModel, Trace, npy, pose
from selector import Selective
from validation import host, integral, rescue


@torch.inference_mode()
def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    model = pose(RealModel(), "A")
    draw = Selective(model, lib="piece")
    frame, _ = draw.render_checked()
    original = npy(frame).reshape(-1, 3).copy()
    counts = npy(draw.counts).ravel()
    marks = npy(draw.mark).ravel()
    # Cover empty and single-hit rays, the most populated ray, two fixed pixels
    # in the crop, and one example of every output type present in this frame.
    ids = np.unique(
        np.r_[
            np.flatnonzero(counts == 0)[:1],
            np.flatnonzero(counts == 1)[:1],
            counts.argmax(),
            238 * W + 189,
            224 * W + 159,
            [np.flatnonzero(marks == code)[0] for code in np.unique(marks)],
        ]
    )
    draw.mark.view(-1)[ids] = -2
    draw.frame.view(-1, 3)[ids] = float("nan")
    draw.jobs[draw.counts.numel() + 6] = len(ids)
    certs = rescue(draw, draw.z)
    assert not draw.pending()
    assert [item[0] for item in certs] == ids.tolist()
    after = npy(draw.frame).reshape(-1, 3)
    untouched = np.ones(len(after), dtype=bool)
    untouched[ids] = False
    assert np.array_equal(original[untouched], after[untouched])
    data = host(Trace(model, RECT).run(draw.z))
    ref, _ = integral(data, ids, order=16, step=1.0, direct=True)
    errors = np.max(np.abs(after[ids] - ref), axis=1)
    bounds = np.array([item[3] for item in certs])
    assert np.isfinite(after).all() and (bounds < 0.01).all()
    assert (errors <= bounds + 1e-12).all()
    print(
        f"Checked {len(ids)} forced recoveries. Largest upper bound {bounds.max():.8f}."
    )


if __name__ == "__main__":
    main()
