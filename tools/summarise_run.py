"""Summarise a verified benchmark as Markdown, with equal weight per view for timing."""

import argparse
import json
from pathlib import Path
from statistics import mean, median

RECORDED = Path(__file__).resolve().parents[1] / "docs/rays/rtx-pro-6000.json"
LABELS = {
    "stock": "Stock gsplat",
    "previous": "Earlier comparator",
    "search": "Forced search",
    "selective": "Selective",
    "hybrid": "Hybrid",
    "direct": "Direct RGB",
}


def summarise(run):
    if not run["verify"] or not run["views"]:
        raise ValueError("Use a completed run with --verify to compare quality.")
    results = {}
    for method in run["method_order"]:
        times, errors = [], []
        for tag, view in run["views"].items():
            if view["verification"]["passed"] is False:
                raise ValueError(f"The independent check failed for view {tag}.")
            if view["verification"]["tolerance"] != 0.01:
                raise ValueError("Expected a linear RGB tolerance of 0.01.")
            samples = [s["wall_ms"] for s in view["samples"] if s["method"] == method]
            if len(samples) != run["repeats"] or min(samples) <= 0:
                raise ValueError(f"Invalid series for {tag}-{method}.")
            times.append(median(samples))
            errors.append(view["verification"]["rgb"][method])
        pixels = sum(r["pixels"] for r in errors)
        over = sum(r["pixels_over_tolerance"] for r in errors)
        results[method] = {
            "ms": mean(times),
            "view_medians": times,
            "mean": sum(r["pixels"] * r["mean_max_channel_error"] for r in errors)
            / pixels,
            "maximum": max(r["max_channel_error"] for r in errors),
            "over": over,
            "pixels": pixels,
            "fraction": over / pixels,
        }
    return results


def cells(row):
    return [
        f"{row['ms']:.2f}",
        f"{row['mean']:.6f}",
        f"{row['maximum']:.6f}",
        f"{row['over']:,}",
    ]


def markdown(run):
    summary = summarise(run)
    lines = [
        "| Output | Frame (ms) | Mean error | Worst error | Pixels above 0.01 |",
        "| --- | ---: | ---: | ---: | ---: |",
    ]
    for name, label in LABELS.items():
        if name in summary:
            lines.append("| " + " | ".join([label, *cells(summary[name])]) + " |")
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, nargs="?", default=RECORDED)
    args = parser.parse_args()
    try:
        run = json.loads(args.report.read_text())
        print(markdown(run))
        print(
            "\nTime is the mean of per-view medians. Error is the largest absolute linear RGB channel difference per pixel."
        )
    except (ValueError, KeyError, OSError) as exc:
        parser.exit(1, f"{exc}\n")
