# Benchmark the selective Gaussian renderer

Render the same capture with stock gsplat, the selective renderer and its single-split variant. The benchmark times a frame from camera projection to a GPU-resident linear RGB image. With `--verify` it also checks the last timed images against the continuous volume, outside the timer.

This is an inference benchmark for three fixed views of one capture. Each view has 768 × 480 pixels. The renderer keeps a whole order when it can, tries a split on eligible rays in hybrid mode, and searches for a blend when necessary. The error budget is 0.01 per linear RGB channel.

## Frame time and colour error

The hybrid renderer took 4.62 ms per frame, 2.71 ms more than stock gsplat. Mean error fell by 91.5%. Stock exceeded the 0.01 tolerance at 373,777 of 1,105,920 pixels (33.8%). Independent interval checks placed every pixel of the hybrid and selective frames below 0.01.

| Output | Frame (ms) | Mean error | Worst error | Pixels above 0.01 |
| --- | ---: | ---: | ---: | ---: |
| Stock gsplat | 1.91 | 0.014358 | 0.679948 | 373,777 |
| Earlier comparator | 54.27 | 0.002243 | 0.011683 | 1 |
| Forced search | 5.94 | 0.000564 | 0.005171 | 0 |
| Selective | 4.76 | 0.001204 | 0.006256 | 0 |
| Hybrid | 4.62 | 0.001216 | 0.008866 | 0 |
| Direct RGB | 3.57 | 0.000188 | 0.004396 | 0 |

These results come from an NVIDIA RTX PRO 6000 Blackwell Workstation Edition with PyTorch 2.7.1 and CUDA 12.8. Each entry in the time column is the mean of three per-view medians, with 36 synchronised samples after six warm-ups per method and view. We cycled the method order and its reverse. The last timed frame of each method on each view supplied the colours for verification.

For each pixel, the error is the largest absolute difference in any linear RGB channel from independent numerical integration. The mean, maximum and count above 0.01 include every pixel, including the background. These quantities describe agreement with the chosen volume model. The capture supplies no photographic ground truth. The interval checks cover the selective, hybrid, forced-search and direct RGB outputs. The other two rows use numerical comparisons only.

The cost depends on what the caller needs.

- **Pixel colour alone.** Direct RGB gave the smallest errors and took 3.57 ms. The hybrid renderer spent another 1.04 ms to construct a stack or blend.
- **An ordered representation.** Selective rendering accepted a whole order or returned the background on 742,566 pixels (67.14%). This saved 1.18 ms per frame compared with forcing the search. The mean error rose from 0.000564 to 0.001204.
- **A single stack where possible.** Hybrid replaced 19,432 blends with single splits and saved 0.14 ms per frame relative to selective. Worst-case error on these frames rose from 0.006256 to 0.008866. Both values are within tolerance.

Completing the stock order beyond early termination still left 373,672 pixels above tolerance. Failure of that order says nothing by itself about other permutations. The [finite checks on two recorded crops](../docs/rays/captured-rays.zip) address the stronger all-order question.

The [recorded run](../docs/rays/rtx-pro-6000.json) contains the 648 timed samples and per-view error statistics. The [reproduction commands](#reproduce-the-six-method-comparison) below use the same settings.

## 1. Set up the environment

Use Linux, Git, Python 3.11, an NVIDIA GPU with compute capability 8.0 or later, a compatible driver and a complete CUDA toolkit. You need `nvcc`, a C++20 compiler with OpenMP, and the development headers for GMP and MPFR. On Debian or Ubuntu the system build dependencies are `build-essential git libgmp-dev libmpfr-dev`. PyTorch wheels provide the runtime but you also need the toolkit to compile the kernels.

Start at the repository root. Point `CUDA_HOME` at your toolkit and choose the corresponding PyTorch command below.

```sh
cd renderer
python3.11 -m venv .venv
source .venv/bin/activate
export CUDA_HOME=/usr/local/cuda
export PATH="$CUDA_HOME/bin:$PATH"
export TORCH_EXTENSIONS_DIR="$PWD/.work/torch"
export MAX_JOBS=2 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
nvcc --version
nvidia-smi
```

For CUDA 13.0 on the NVIDIA GB10, use

```sh
python -m pip install torch==2.12.1 --index-url https://download.pytorch.org/whl/cu130
```

For CUDA 12.8 on the RTX PRO 6000 Blackwell, use

```sh
python -m pip install torch==2.7.1 --index-url https://download.pytorch.org/whl/cu128
```

Install the Python dependencies and the pinned gsplat source, including its GLM submodule. The source install defers gsplat's own CUDA compilation to the first render.

```sh
python -m pip install -r requirements.txt
BUILD_NO_CUDA=1 python -m pip install --no-build-isolation \
  'gsplat @ git+https://github.com/nerfstudio-project/gsplat.git@937e29912570c372bed6747a5c9bf85fed877bae'
python -c 'import torch; print(torch.__version__, torch.version.cuda, torch.cuda.get_device_name())'
python -m unittest discover -s tests
```

Use ordinary Python with assertions enabled. On a multi-GPU host select a single device with `CUDA_VISIBLE_DEVICES` before starting. Repeat the activation and `export` commands when opening a new shell.

## 2. Fetch the input and build

```sh
python fetch_scene.py
python build.py
```

[fetch_scene.py](fetch_scene.py) downloads [Keijiro Takahashi’s Christmas Tree](https://huggingface.co/keijiro-tk/splat-data/tree/8eadd6b3319172ce3e1bc5f299e47f4ee9be3434), marked Unlicense at the source. It verifies all 56,798,144 bytes by SHA-256 before installing the scene as `inputs/ChristmasTree.splat`. For an offline run, put the same file there and run `python fetch_scene.py --check`.

The build checks the [stock source hashes](reference.py), generates the observer and hybrid kernel, then compiles the CUDA and CPU libraries into `.work/`. It leaves the installed gsplat package untouched. Rebuild after changing the GPU architecture, toolkit or native sources. The [frozen source list](reports/frozen.sha256) identifies the eight original inputs used in the selective run. The hybrid generator checks the selective kernel digest before applying its changes.

## 3. Render and measure

A short run on view A checks the setup. The first invocation can spend several minutes compiling gsplat. That happens during warm-up.

```sh
python benchmark.py --views A --warmup 1 --repeats 3 --out results/smoke
```

For the full comparison use

```sh
python benchmark.py --verify --out results/verified
python ../tools/check_run.py results/verified
```

The defaults are `--views A B C --methods stock selective hybrid --warmup 3 --repeats 15`. Views A and B differ by a small camera perturbation. C changes the position and viewing direction. The camera definitions are in [common.py](common.py). Every `--out` directory must be new. Omit `--out` for a console-only run.

The other comparisons can be run independently.

```sh
python benchmark.py --methods stock previous selective --out results/earlier
python benchmark.py --methods selective hybrid --out results/split
python benchmark.py --methods search selective direct --out results/search
```

| Method | Work included in the timed frame |
| --- | --- |
| `stock` | gsplat 1.5.3, `with_ut=True` and `with_eval3d=True`, with normal early termination. |
| `previous` | Earlier comparator with stock rendering, two-pass hit recording and correction. |
| `selective` | Projection, tile lists, shared colour estimate, whole-order tests and a search for a blend of up to four orders where needed. |
| `hybrid` | Selective rendering with a single-split attempt on eligible rays of two to eight hits before the blend search. |
| `search` | Selective rendering with the early order tests disabled on multi-hit rays. |
| `direct` | Return the colour estimate without constructing a stack or blend. |

### Reproduce the six-method comparison

```sh
python benchmark.py --methods stock previous selective hybrid search direct \
  --warmup 6 --repeats 36 --verify --out results/quality
python ../tools/check_run.py results/quality
python ../tools/summarise_run.py results/quality/benchmark.json
```

To recalculate the table directly from the supplied JSON, run `python ../tools/summarise_run.py`. That command needs only the Python standard library.

### Inspect the one miss in the earlier comparator

In the recorded run the earlier comparator exceeded 0.01 at pixel (311, 301) of view C. The ray contains 319 accepted hits. A separate enclosure with 4,096 depth cells placed its error above 0.01165. The selective and hybrid errors were both below 0.00111 there.

```sh
python check_pixel.py results/quality --view C --pixel 311 301
```

Coordinates are zero-based from the upper left. The checker reads each saved linear frame, checks its digest and recomputes the chosen ray on the current GPU. It prints lower and upper bounds alongside an independent numerical estimate. If the bounds straddle the threshold, it reports the result as unresolved.

## 4. Read the results

`benchmark.json` records the device, versions, scene and binary digests, camera parameters, raw samples, output hashes and summaries. Each method also writes its last frame as an unquantised linear RGB `.npy` array and an sRGB display PNG. With `--verify` it also saves the independent continuous reference as a float64 array and display PNG for each view. Use the arrays for numerical comparisons.

- **Wall time** is measured in milliseconds with CUDA synchronisation before and after each frame. The harness interleaves methods and varies their order. It reports the median and the 10th and 90th percentiles. `median_time_over_stock` divides each median by the stock median on that same view. Values above one mean a longer frame time.
- **CUDA time** is the elapsed time between stream events. It can include gaps between launches. Polling GPU load, scene loading, static preparation, warm-up, image export and independent verification are outside the wall timer. A CPU fallback during rendering is inside it.
- **Coverage** counts whole or empty rays, single splits and blends of two to four orders on the last frame. The fallback total covers all timed samples. A zero fallback count alone gives no bound on colour error.
- **Verification** reports the mean, 95th percentile, maximum and count above tolerance for the largest absolute channel error at each pixel against independent quadrature. It also reports an interval upper bound and the unresolved count for `selective`, `hybrid`, `search` and `direct`. A failed audit exits nonzero. The stock and earlier comparator receive numerical comparisons only. See [the reference model and audit](CERTIFICATE.md).
- **Reproduction** with [check_run.py](../tools/check_run.py) checks raw samples, pixel counts and linear image digests against the report. For verified runs it recomputes errors from the output and continuous arrays. It compares frame hashes with the recorded RTX PRO 6000 run on that GPU and the GB10 archive on other hardware. Cross-device floating-point differences can change hashes. Use `--require-match` for a strict comparison on a matching setup. A hash comparison cannot replace `--verify`.

Run on an idle GPU when comparing timings. The report includes a best-effort GPU load reading before and after each view. The speed comparison with `previous` measures the effect of optimising the correction algorithm. Stock gsplat solves a different rendering problem and can be faster.

## Optional diagnostics

```sh
python check_fallback.py
python -m pip install python-flint==0.8.0
python check_poly.py
```

The first command forces the fallback on selected pixels of view A, recomputes their colours and checks that all other pixels are unchanged. The second check uses Arb intervals to bound the normal CDF approximation. The CPU-only unit tests above need NumPy and no capture or GPU.

[selector.py](selector.py) is the Python entry point for the optimised renderers. `Selective.render_checked()` returns a borrowed frame buffer and a fallback count. Clone the frame before reusing the same renderer if you need to retain it. The implementation assumes a static scene, black background and a single camera with complete 16 × 16 tiles.

The stock implementation is [gsplat v1.5.3](https://github.com/nerfstudio-project/gsplat/tree/937e29912570c372bed6747a5c9bf85fed877bae), distributed under the [Apache 2.0 licence](gsplat-LICENSE.txt). [tracegen.py](tracegen.py) derives a separate observation kernel from that source. It continues recording accepted hits after the stock early exit to reconstruct each complete ray.
