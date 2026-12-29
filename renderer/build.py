"""The stock installation is read and hash-checked. All binaries stay in .work."""

from pathlib import Path
from importlib.metadata import distribution
import os
import subprocess
import sys
import torch
from tracegen import generate
from pin import provenance

HERE = Path(__file__).resolve().parent


def nvcc(name, source, flags=()):
    major, minor = torch.cuda.get_device_capability()
    compiler = Path(os.getenv("CUDA_HOME", "/usr/local/cuda")) / "bin/nvcc"
    subprocess.run(
        [
            str(compiler),
            "-std=c++20",
            f"-arch=sm_{major}{minor}",
            "-O3",
            "-Xcompiler",
            "-fPIC",
            "-shared",
            *flags,
            source,
            "-o",
            ".work/" + name + ".so",
        ],
        check=True,
    )


def build(names):
    if not __debug__:
        raise RuntimeError("Use ordinary Python with assertions enabled.")
    if not torch.cuda.is_available():
        raise RuntimeError(
            "This renderer needs a CUDA-enabled PyTorch build and an NVIDIA GPU."
        )
    if torch.cuda.get_device_capability()[0] < 8:
        raise RuntimeError(
            "The CUDA warp reductions need compute capability 8.0 or later."
        )
    print(provenance()["device"], flush=True)
    Path(".work").mkdir(exist_ok=True)
    root = Path(distribution("gsplat").locate_file("gsplat/cuda"))
    if not (root / "csrc/third_party/glm/glm/glm.hpp").is_file():
        raise RuntimeError(
            "Missing GLM submodule. Follow the source install in renderer/README.md."
        )
    flags = [
        "-diag-suppress=20012",
        "--expt-relaxed-constexpr",
        "-use_fast_math",
        "-I" + str(root / "include"),
        "-I" + str(root / "csrc/third_party/glm"),
    ]
    for name in names:
        print("Building", name, flush=True)
        if name == "piece":
            from build_piece import build as piece

            piece()
        elif name == "trace":
            Path(".work/trace.cu").write_text(generate(root))
            nvcc(name, ".work/trace.cu", flags)
        elif name == "fir_select":
            nvcc(name, "fir_select.cu")
        elif name in ["selective", "check"]:
            nvcc(
                name,
                "selective.cu",
                flags + (["-DCHECK_STACKS"] if name == "check" else []),
            )
        elif name in ["interval", "replay", "integral"]:
            strict = (
                ["-fno-fast-math", "-ffp-contract=off"] if name != "integral" else []
            )
            libs = ["-lmpfr", "-lgmp"] if strict else []
            subprocess.run(
                [
                    "g++",
                    "-O3",
                    "-std=c++20",
                    "-fPIC",
                    "-shared",
                    "-fopenmp",
                    "-fno-math-errno",
                    "-march=native",
                    *strict,
                    name + ".cpp",
                    "-o",
                    ".work/" + name + ".so",
                    *libs,
                ],
                check=True,
            )
        else:
            raise ValueError(name)


if __name__ == "__main__":
    os.chdir(HERE)
    build(
        sys.argv[1:]
        or [
            "selective",
            "piece",
            "trace",
            "integral",
            "interval",
            "fir_select",
            "replay",
            "check",
        ]
    )
