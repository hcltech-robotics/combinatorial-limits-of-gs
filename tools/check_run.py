"""Check a benchmark export and compare linear frame hashes with a recorded run."""

import argparse
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np

ARCHIVE = Path(__file__).resolve().parents[1] / "docs" / "rays" / "captured-rays.zip"

RTX = ARCHIVE.with_name("rtx-pro-6000.json")
CHECKED = {"hybrid", "selective", "search", "direct"}


def checked_reference(directory, view, report, height, width):
    image = np.load(directory / f"{view}-continuous.npy", allow_pickle=False)
    if (
        image.shape != (height, width, 3)
        or image.dtype != np.float64
        or not np.isfinite(image).all()
        or report["tolerance"] != 0.01
        or hashlib.sha256(image.tobytes()).hexdigest() != report["reference_sha256"]
    ):
        raise ValueError(f"Invalid continuous reference for {view}.")
    return image


def check_quality(label, rgb, target, stats, audited):
    error = np.max(np.abs(target - rgb), axis=-1)
    over = int(np.count_nonzero(error > 0.01))
    fields = {
        "mean_max_channel_error": error.mean(),
        "max_channel_error": error.max(),
        "p95_max_channel_error": np.percentile(error, 95),
        "fraction_over_tolerance": over / error.size,
    }
    if (
        stats["pixels"] != error.size
        or stats["pixels_over_tolerance"] != over
        or not all(
            np.isclose(stats[k], value, rtol=1e-10, atol=1e-12)
            for k, value in fields.items()
        )
    ):
        raise ValueError(f"Inconsistent colour metrics for {label}.")
    if audited and (
        stats["unresolved"] or not (error.max() - 1e-10 <= stats["max_upper"] < 0.01)
    ):
        raise ValueError(f"Invalid interval audit for {label}.")


def recorded(archive, view):
    counts = json.loads(archive.read(f"reports/quality-{view}.json"))["hashes"]
    split = json.loads(archive.read(f"reports/piece-{view}.json"))
    return {
        "stock": counts["stock"],
        "selective": counts["img"],
        "hybrid": split["sha256"],
        "direct": counts["estimate"],
        "previous": counts["prev"],
    }


def validate(directory, strict=False):
    run = json.loads((directory / "benchmark.json").read_text())
    width, height = run["environment"]["resolution"]
    names = run["method_order"]
    repeats = run["repeats"]
    matched = compared = checked = 0
    if (width, height) != (768, 480) or not run["views"] or not names or repeats < 1:
        raise ValueError(
            "Invalid benchmark dimensions, views, methods or sample count."
        )
    if list(run["views"]) != run["views_requested"]:
        raise ValueError("Incomplete set of views.")
    use_rtx = (
        "RTX PRO 6000 Blackwell Workstation Edition" in run["environment"]["device"]
    )
    source = "RTX PRO 6000" if use_rtx else "GB10"
    reference = json.loads(RTX.read_text()) if use_rtx else None
    with nullcontext() if use_rtx else ZipFile(ARCHIVE) as archive:
        for view, result in run["views"].items():
            refs = (
                {
                    n: x["linear_rgb_sha256"]
                    for n, x in reference["views"][view]["methods"].items()
                }
                if use_rtx
                else recorded(archive, view)
            )
            target = None
            if run["verify"]:
                report = result["verification"]
                target = checked_reference(directory, view, report, height, width)
                if CHECKED.intersection(names) and report["passed"] is not True:
                    raise ValueError(f"View {view} did not pass the interval audit.")
            if set(result["methods"]) != set(names) or len(
                result["samples"]
            ) != repeats * len(names):
                raise ValueError(f"View {view} has missing methods or samples.")
            for name in names:
                label = f"{view}-{name}"
                method = result["methods"][name]
                rows = [r for r in result["samples"] if r["method"] == name]
                if sorted(r["iteration"] for r in rows) != list(range(repeats)):
                    raise ValueError(f"Missing or duplicate iteration for {label}.")
                for field in ("wall_ms", "stream_ms"):
                    samples = [r[field] for r in rows]
                    actual = np.percentile(samples, [10, 50, 90])
                    reported = [method[field][k] for k in ("p10", "median", "p90")]
                    if (
                        not np.isfinite(samples).all()
                        or min(samples) <= 0
                        or not np.allclose(actual, reported, atol=1e-9, rtol=1e-9)
                    ):
                        raise ValueError(f"Inconsistent {field} summary for {label}.")
                if sum(r["fallback_rays"] for r in rows) != method["fallback_rays"]:
                    raise ValueError(f"Inconsistent fallback count for {label}.")
                if (
                    "last_frame_counts" in method
                    and sum(method["last_frame_counts"].values()) != width * height
                ):
                    raise ValueError(f"Incomplete pixel counts for {label}.")
                rgb = np.load(directory / f"{label}.npy", allow_pickle=False)
                if (
                    rgb.shape != (height, width, 3)
                    or rgb.dtype != np.float32
                    or not np.isfinite(rgb).all()
                ):
                    raise ValueError(f"Invalid linear RGB array for {label}.")
                digest = hashlib.sha256(rgb.tobytes()).hexdigest()
                if digest != method["linear_rgb_sha256"]:
                    raise ValueError(f"RGB checksum mismatch for {label}.")
                if target is not None:
                    check_quality(
                        label, rgb, target, report["rgb"][name], name in CHECKED
                    )
                checked += 1
                if name in refs:
                    compared += 1
                    matched += digest == refs[name]
                    status = "identical" if digest == refs[name] else "different"
                else:
                    status = "no archived hash"
                print(f"{label:14s} {method['wall_ms']['median']:8.3f} ms   {status}")
    print(
        f"Checked {checked} outputs. {matched}/{compared} comparable arrays match the recorded {source} run."
    )
    if strict and matched != compared:
        raise ValueError(f"At least one array differs from the recorded {source} run.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory", type=Path, help="the --out directory of a completed benchmark"
    )
    parser.add_argument(
        "--require-match",
        action="store_true",
        help="fail on a different archived frame hash",
    )
    args = parser.parse_args()
    try:
        validate(args.directory, args.require_match)
    except (ValueError, KeyError, OSError) as exc:
        parser.exit(1, f"{exc}\n")
