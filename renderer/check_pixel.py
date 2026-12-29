"""Bound each saved method's error against a fresh continuous enclosure at one pixel."""

import argparse
import json
import os
from pathlib import Path

import numpy as np

from fetch_scene import SCENE, SHA256, check


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="the benchmark --out directory")
    parser.add_argument("--view", choices=("A", "B", "C"), required=True)
    parser.add_argument("--pixel", nargs=2, type=int, metavar=("X", "Y"), required=True)
    parser.add_argument("--cells", type=int, default=4096)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use Python with assertions enabled.")
    root = args.directory.resolve()
    os.chdir(Path(__file__).resolve().parent)
    check(SCENE)
    report = json.loads((root / "benchmark.json").read_text())
    if args.view not in report["views"]:
        parser.error("The chosen view is absent from the saved run.")
    if not 16 <= args.cells <= 8192:
        parser.error("--cells must be between 16 and 8192.")
    if report["environment"]["scene"]["sha256"] != SHA256:
        parser.error("The saved scene differs from the pinned capture.")

    import torch
    from common import RealModel, Trace, dll, pose, sha
    from validation import domains, enclose, host, integral

    view = report["views"][args.view]
    u, v = args.pixel
    with torch.inference_mode():
        model = pose(RealModel(), args.view)
        if not (0 <= u < model.width and 0 <= v < model.height):
            parser.error(
                "Pixel coordinates are zero-based and must fall inside the view."
            )
        if json.loads(json.dumps(model.info)) != view["camera"]:
            parser.error("The saved camera differs from this view.")
        x, y = (u // 16) * 16, (v // 16) * 16
        p = (v - y) * 16 + (u - x)
        rgb, alpha, meta = model.render()
        trace = Trace(model, (x, y, 16, 16)).run(meta)
        trace.check(rgb, alpha)
        data = host(trace)
        domains(data)
        hits = int(trace.count[p].item())
        box = (
            enclose(dll("interval"), data, [p], args.cells)[0]
            if hits
            else np.zeros((3, 2))
        )
        target = integral(data, [p], order=16, step=1.0, direct=True)[0][0]
        if not np.isfinite(box).all() or np.any(box[:, 0] > box[:, 1]):
            raise RuntimeError("Invalid continuous enclosure.")
        print(f"View {args.view} at ({u}, {v}), {hits} hits and {args.cells} cells")
        print("Method          lower      numerical       upper       0.01")
        for name, result in view["methods"].items():
            image = np.load(root / f"{args.view}-{name}.npy", allow_pickle=False)
            if sha(image) != result["linear_rgb_sha256"]:
                raise ValueError(f"Saved RGB checksum mismatch for {name}")
            sample = image[v, u].astype(np.float64)
            if name == "stock" and not np.array_equal(
                sample, rgb[0, v, u].cpu().numpy()
            ):
                raise ValueError(
                    "Stock output differs on this system. Repeat the run locally."
                )
            lo = max((box[:, 0] - sample).max(), (sample - box[:, 1]).max())
            lower = max(0.0, np.nextafter(lo, -np.inf))
            upper = np.nextafter(np.abs(sample[:, None] - box).max(), np.inf)
            error = np.abs(sample - target).max()
            status = (
                "within"
                if upper < 0.01 - 1e-13
                else "outside"
                if lower > 0.01 + 1e-13
                else "unresolved"
            )
            print(f"{name:<12} {lower:11.8f}   {error:11.8f}  {upper:11.8f}   {status}")


if __name__ == "__main__":
    main()
