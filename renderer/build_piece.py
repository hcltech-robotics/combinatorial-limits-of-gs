"""Generate the small-ray insertion table and compile the one-extra-piece option."""

from pathlib import Path
from importlib.metadata import distribution
from pin import provenance
import hashlib


def table():
    codes = []
    offsets = []
    for n in range(9):
        offsets.append(len(codes))
        for rev in (0, 1):
            for s in range(n - 1):
                for f in range(s + 1):
                    for b in range(s + 1, n):
                        codes.append(512 * rev + 64 * s + 8 * f + b)
        assert len(codes) - offsets[-1] == n * (n - 1) * (n + 1) // 3
    offsets.append(len(codes))

    def array(name, values):
        return (
            "__device__ __constant__ unsigned short "
            + name
            + "[] = {"
            + ",".join(map(str, values))
            + "};\n"
        )

    return (
        "namespace one_piece {\n"
        + array("offsets", offsets)
        + array("recipes", codes)
        + "}\n"
    )


def build():
    from build import nvcc

    provenance()
    root = Path(distribution("gsplat").locate_file("gsplat/cuda"))
    source = Path("selective.cu").read_text()
    expected = Path("reports/frozen.sha256").read_text().split()[0]
    if hashlib.sha256(source.encode()).hexdigest() != expected:
        raise RuntimeError(
            "selective.cu differs from the source used to generate the split kernel."
        )
    patches = [
        (
            "template <int G, int U>\n__device__ __forceinline__ void blend",
            """#include "one_piece.cuh"
template <int G, int U>
__device__ __forceinline__ void blend""",
        ),
        (
            "float *journal, float gate, float stop, int limit) {",
            "float *journal, float gate, float stop, int limit, int whole, float guard) {",
        ),
        (
            "    if (!l) {\n        work.size = 1;",
            """    if (whole==n && n>=2 && n<=8 && guard<.00970f && limit>0) {
        if (one_piece::attempt(a,n,l,goal,guard,frame+p,mark+p,journal?journal+p*20:nullptr))
            return;
    }
    if (!l) {
        work.size = 1;""",
        ),
        (
            "                    limit);\n        __syncwarp();",
            "                    limit, n, Q);\n        __syncwarp();",
        ),
        ("mark[p] <= 4))", "mark[p] <= 5))"),
    ]
    for block, sub in patches:
        if source.count(block) != 1:
            raise ValueError("Expected a unique insertion site " + block)
        source = source.replace(block, sub)
    Path(".work").mkdir(exist_ok=True)
    Path(".work/recipes.cuh").write_text(table())
    Path(".work/piece.cu").write_text(source)
    flags = [
        "-diag-suppress=20012",
        "--expt-relaxed-constexpr",
        "-use_fast_math",
        "-I.",
        "-I.work",
        "-I" + str(root / "include"),
        "-I" + str(root / "csrc/third_party/glm"),
    ]
    nvcc("piece", ".work/piece.cu", flags)


if __name__ == "__main__":
    build()
