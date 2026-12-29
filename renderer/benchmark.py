"""Compare stock gsplat with selective compositing on the pinned Christmas Tree capture."""

import argparse
import hashlib
from importlib import metadata
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import subprocess
from time import perf_counter

import numpy as np

from fetch_scene import SCENE, SHA256, URL, check

HERE = Path(__file__).resolve().parent
DEFAULT = ("stock", "selective", "hybrid")
METHODS = DEFAULT + ("direct", "search", "previous")
TOLERANCE = 0.01
CORRECTED = {"selective", "hybrid", "search", "direct"}
LIBRARIES = ("selective", "piece", "trace", "interval", "integral", "fir_select")


def positive(value):
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--views",
        choices=("A", "B", "C"),
        nargs="+",
        default=["A", "B", "C"],
        help="fixed views to render (default: A B C)",
    )
    parser.add_argument(
        "--methods",
        choices=METHODS,
        nargs="+",
        default=list(DEFAULT),
        help="methods to compare (default: stock selective hybrid)",
    )
    parser.add_argument(
        "--warmup", type=positive, default=3, help="untimed frames per method and view"
    )
    parser.add_argument(
        "--repeats", type=positive, default=15, help="timed frames per method and view"
    )
    parser.add_argument(
        "--verify",
        action="store_true",
        help="audit the last output per method outside timing",
    )
    parser.add_argument(
        "--out",
        type=Path,
        help="new directory for JSON timings, linear RGB arrays and display PNGs",
    )
    args = parser.parse_args(argv)
    for name in ("views", "methods"):
        if len(set(getattr(args, name))) != len(getattr(args, name)):
            parser.error(f"duplicate --{name} entry")
    if args.out is not None:
        args.out = args.out.resolve()
        if args.out.exists():
            parser.error(f"{args.out} already exists. Choose a new output directory.")
    return args


def schedule(methods):
    """Cycle all orders for small comparisons, otherwise rotate and reverse."""
    if len(methods) <= 3:
        return list(permutations(methods))
    orders = [methods[i:] + methods[:i] for i in range(len(methods))]
    return orders + [row[::-1] for row in orders]


def stats(ms):
    p10, median, p90 = np.percentile(ms, [10, 50, 90])
    return {"p10": float(p10), "median": float(median), "p90": float(p90)}


def describe_marks(mark, hybrid):
    if mark.min() < 0 or mark.max() > (5 if hybrid else 4):
        raise RuntimeError("Unresolved ray or invalid representation code")
    counts = np.bincount(mark.ravel(), minlength=6)
    return {
        "whole_or_empty": int(counts[0] + counts[1]),
        "one_split": int(counts[5]),
        "blend_2": int(counts[2]),
        "blend_3": int(counts[3]),
        "blend_4": int(counts[4]),
    }


def gpu_status():
    """A coarse indication of concurrent load. Never queried inside timed frames."""
    import torch

    fields = (
        "driver_version",
        "utilization.gpu",
        "clocks.sm",
        "temperature.gpu",
        "power.draw",
    )
    try:
        props = torch.cuda.get_device_properties(torch.cuda.current_device())
        uid = str(props.uuid).removeprefix("GPU-")
        values = (
            subprocess.check_output(
                [
                    "nvidia-smi",
                    "-i",
                    "GPU-" + uid,
                    "--query-gpu=" + ",".join(fields),
                    "--format=csv,noheader,nounits",
                ],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=5,
            )
            .strip()
            .split(",")
        )
        driver, util, clock, temp, power = [v.strip() for v in values]
    except (OSError, ValueError, AttributeError, subprocess.SubprocessError):
        return {}

    def number(value):
        try:
            return float(value)
        except ValueError:
            return None

    return {
        "driver": driver,
        "utilization_pct": number(util),
        "sm_clock_mhz": number(clock),
        "temperature_c": number(temp),
        "power_w": number(power),
    }


def environment(model):
    import torch

    return {
        **model.src,
        "driver": gpu_status().get("driver"),
        "os": platform.system(),
        "python": platform.python_version(),
        "architecture": platform.machine(),
        "compute_capability": list(torch.cuda.get_device_capability()),
        "packages": {k: metadata.version(k) for k in ("numpy", "scipy", "pillow")},
        "primitives": model.N,
        "scene": {"url": URL, "sha256": SHA256},
        "resolution": [model.width, model.height],
        "library_sha256": {
            name: hashlib.sha256(Path(f".work/{name}.so").read_bytes()).hexdigest()
            for name in LIBRARIES
        },
    }


def create_methods(m, names):
    """Allocate per-method storage once. Each function returns RGB and its rescue count."""
    import torch
    from common import Previous, RECT, Trace
    from selector import Selective, project

    draws, runners = {}, {}
    if "stock" in names:

        def stock():
            return m.render()[0][0], 0

        runners["stock"] = stock
    if "previous" in names:
        earlier = Previous(Trace(m, RECT))

        def previous():
            # Preserve the two intermediate synchronisations of the earlier implementation.
            rgb, _, meta = m.render()
            torch.cuda.synchronize()
            earlier.t.run(meta)
            torch.cuda.synchronize()
            earlier.run(rgb)
            return rgb[0], 0

        runners["previous"] = previous
    for name in names:
        if name not in CORRECTED:
            continue
        g = Selective(m, lib="piece" if name == "hybrid" else "selective")
        draws[name] = g
        if name in ("selective", "hybrid"):
            runners[name] = g.render_checked
        elif name == "search":

            def search(draw=g):
                draw.run(project(m))
                draw.mask()
                draw.shader(gate=-1.0)
                if draw.pending():
                    raise RuntimeError("The forced-search control left unresolved rays")
                return draw.frame, 0

            runners[name] = search
        elif name == "direct":

            def direct(draw=g):
                draw.run(project(m))
                draw.mask()
                draw.shader(lim=-1)
                invalid = (
                    (draw.mark < 0)
                    | ~(draw.Q < 0.00994)
                    | ~torch.isfinite(draw.target).all(2)
                )
                if bool(invalid.any()):
                    raise RuntimeError("The direct estimate left unresolved rays")
                return draw.target, 0

            runners[name] = direct
    return runners, draws


def measure(runners, names, warmup, repeats):
    """No image export, telemetry, or independent validation inside a timed interval."""
    import torch

    order = schedule(names)
    start, end = (torch.cuda.Event(enable_timing=True) for _ in range(2))
    start.record()
    end.record()
    last, rows = {}, []
    for i in range(-warmup, repeats):
        for name in order[i % len(order)]:
            torch.cuda.synchronize()
            t0 = perf_counter()
            start.record()
            frame, fallback = runners[name]()
            end.record()
            torch.cuda.synchronize()
            wall_ms = (perf_counter() - t0) * 1000
            if i >= 0:
                rows.append(
                    {
                        "iteration": i,
                        "method": name,
                        "wall_ms": wall_ms,
                        "stream_ms": start.elapsed_time(end),
                        "fallback_rays": int(fallback),
                    }
                )
            if i == repeats - 1:
                # Each method owns a separate buffer. Transfer after all timed calls.
                last[name] = frame
            del frame
    return rows, {name: t.detach().cpu().numpy().copy() for name, t in last.items()}


def quality(pixels, target):
    """One error per pixel, using linear RGB before display conversion."""
    if pixels.shape != target.shape or pixels.ndim != 3 or pixels.shape[-1] != 3:
        raise ValueError("Expected matching height × width × three-channel arrays")
    error = np.abs(pixels.astype(np.float64) - target).max(axis=-1)
    if not error.size or not np.isfinite(error).all():
        raise ValueError("Expected finite colours on a nonempty image")
    over = int(np.count_nonzero(error > TOLERANCE))
    return {
        "mean_max_channel_error": float(error.mean()),
        "p95_max_channel_error": float(np.percentile(error, 95)),
        "max_channel_error": float(error.max()),
        "pixels": int(error.size),
        "pixels_over_tolerance": over,
        "fraction_over_tolerance": over / error.size,
    }


def verify(m, images):
    """Check the last timed images themselves. Do not replace failed pixels."""
    from common import Trace, RECT, npy, sha
    from validation import audit, integral, host, domains

    begin = perf_counter()
    rgb, alpha, meta = m.render()
    trace = Trace(m, RECT).run(meta)
    replay = trace.check(rgb, alpha)
    data = host(trace)
    domains(data)
    # Replaying all accepted hits separates early termination from error in the layer order.
    matched = npy(trace.replay)[:, 3:6].copy().reshape(m.height, m.width, 3)
    target, _ = integral(data)
    target = target.reshape(matched.shape)
    diagnostics = {}
    passed = True
    for name, pixels in {**images, "completed_stock_order": matched}.items():
        row = quality(pixels, target)
        if name in CORRECTED:
            bounds, _, upper, _ = audit(data, pixels)
            if not np.isfinite(upper).all():
                raise RuntimeError(f"Nonfinite audit for {name}")
            row.update(max_upper=bounds["upper"], unresolved=bounds["unresolved"])
            passed &= bounds["unresolved"] == 0 and bounds["upper"] < TOLERANCE
        diagnostics[name] = row
    return {
        "seconds": perf_counter() - begin,
        "tolerance": TOLERANCE,
        "reference_sha256": sha(target),
        "replay": replay,
        "rgb": diagnostics,
        "passed": bool(passed) if CORRECTED.intersection(images) else None,
    }, target


def benchmark_view(args, m, view):
    from common import pose, sha, npy
    from scene import display
    from PIL import Image

    pose(m, view)
    runners, draws = create_methods(m, args.methods)
    before = gpu_status()
    rows, images = measure(runners, args.methods, args.warmup, args.repeats)
    after = gpu_status()
    result = {
        "camera": m.info,
        "samples": rows,
        "methods": {},
        "gpu_before": before,
        "gpu_after": after,
    }
    if before.get("utilization_pct", 0) and before["utilization_pct"] >= 50:
        print(
            f"  GPU use before view {view} was {before['utilization_pct']:.0f}%. Concurrent work can affect timings."
        )
    print(f"\nView {view}         median       p10       p90   fallback rays (sum)")
    for name in args.methods:
        sample = [r for r in rows if r["method"] == name]
        wall = stats([r["wall_ms"] for r in sample])
        rescued = sum(r["fallback_rays"] for r in sample)
        image = images[name]
        if image.shape != (m.height, m.width, 3) or not np.isfinite(image).all():
            raise RuntimeError(f"Invalid {name} image")
        item = {
            "wall_ms": wall,
            "stream_ms": stats([r["stream_ms"] for r in sample]),
            "fallback_rays": rescued,
            "linear_rgb_sha256": sha(image),
        }
        print(
            f"  {name:<11} {wall['median']:8.3f}  {wall['p10']:8.3f}  {wall['p90']:8.3f}   {rescued if name in ('selective', 'hybrid') else '-'}"
        )
        if name in ("selective", "hybrid", "search"):
            item["last_frame_counts"] = describe_marks(
                npy(draws[name].mark), name == "hybrid"
            )
        if args.out:
            np.save(args.out / f"{view}-{name}.npy", image, allow_pickle=False)
            Image.fromarray(display(image)).save(args.out / f"{view}-{name}.png")
        result["methods"][name] = item
    if "stock" in args.methods:
        base = result["methods"]["stock"]["wall_ms"]["median"]
        for method in result["methods"].values():
            method["median_time_over_stock"] = method["wall_ms"]["median"] / base
    if args.verify:
        print("  Checking final frames outside the timer ...", flush=True)
        result["verification"], target = verify(m, images)
        if args.out:
            np.save(args.out / f"{view}-continuous.npy", target, allow_pickle=False)
            Image.fromarray(display(target)).save(args.out / f"{view}-continuous.png")
        for name, metric in result["verification"]["rgb"].items():
            label = (
                f"  {name}: mean {metric['mean_max_channel_error']:.6f}, "
                f"max {metric['max_channel_error']:.6f}, "
                f"over {TOLERANCE:g}: {metric['pixels_over_tolerance']}/{metric['pixels']} "
                f"({metric['fraction_over_tolerance']:.4%})"
            )
            if "max_upper" in metric:
                label += f", interval upper bound {metric['max_upper']:.8f}, unresolved {metric['unresolved']}"
            print(label)
    return result


def main(argv=None):
    args = parse_args(argv)
    if not __debug__:
        raise SystemExit(
            "Assertions must be enabled. Run without -O or PYTHONOPTIMIZE."
        )
    os.chdir(HERE)
    try:
        check(SCENE)
    except (OSError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc
    missing = sorted(x for x in LIBRARIES if not Path(f".work/{x}.so").is_file())
    if missing:
        raise SystemExit(
            "Run python build.py first. Missing libraries: " + ", ".join(missing)
        )
    import torch
    from common import pose, RealModel

    if not torch.cuda.is_available():
        raise SystemExit(
            "The timed benchmark requires an NVIDIA GPU and CUDA-enabled PyTorch."
        )
    with torch.inference_mode():
        m = pose(RealModel(), args.views[0])
        env = environment(m)
        report = {
            "environment": env,
            "views_requested": args.views,
            "warmup": args.warmup,
            "repeats": args.repeats,
            "method_order": args.methods,
            "verify": args.verify,
            "views": {},
        }
        print(
            f"{env['device']} | gsplat {env['gsplat']} | torch {env['torch']} | {m.width} x {m.height}"
        )
        print(
            f"Synchronised wall time (ms), {args.warmup} warm-ups and {args.repeats} samples per method."
        )
        if args.out:
            args.out.mkdir(parents=True, exist_ok=False)
        ok = True
        for view in args.views:
            result = benchmark_view(args, m, view)
            report["views"][view] = result
            if args.verify and result["verification"]["passed"] is False:
                ok = False
        if args.out:
            path = args.out / "benchmark.json"
            path.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
            print(f"\nWrote {path}")
        if not ok:
            raise SystemExit(
                "An audited output did not pass the 0.01 check. Inspect the unresolved counts."
            )


if __name__ == "__main__":
    main()
