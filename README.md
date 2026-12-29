# On the Combinatorial Limits of Ordered Layers as Representations of Gaussian Volumes

Chris von Csefalvay · HCLTech

Two overlapping Gaussian volumes can produce a colour that neither ordering of their layers reproduces. With more Gaussians the same obstruction can survive every permutation. On a single ray, allowing at most three extra pieces always suffices to recover the exact linear RGB colour.

This repository contains the proofs, a CUDA renderer that searches for a representation within a prescribed colour tolerance, and interactive examples.

| Start here | Contents |
| --- | --- |
| [Benchmark the renderer](renderer/README.md) | Install the pinned gsplat source, fetch the capture, render three views and check the results against the continuous volume. |
| [Build the Lean proofs](formal/README.md) | Lean 4.24.0, pinned Mathlib dependencies, executable examples and the axiom audit for 203 declarations. |
| [Explore the project website](docs/) | A butterfly example, a layer-splitting demonstration and 8,192 recorded rays with independently checkable witnesses. |

## Frame time and colour error

On three 768 × 480 views of the Christmas Tree capture, the hybrid renderer took 4.62 ms per frame on an NVIDIA RTX PRO 6000 Blackwell. Stock gsplat took 1.91 ms. The extra 2.71 ms reduced mean error by 91.5% and brought every pixel within 0.01 of the continuous volume in all three linear RGB channels.

Returning the colour estimate directly took 3.57 ms and gave the smallest errors. The hybrid renderer uses the additional time to express that colour, within tolerance, as a single stack or a blend of whole orders. These measurements concern agreement with a calibrated ray model for one capture. They do not establish fidelity to a photograph.

The [full comparison](renderer/README.md#frame-time-and-colour-error) includes six methods, the [individual timing samples](docs/rays/rtx-pro-6000.json) and the [verification procedure](renderer/CERTIFICATE.md). To recalculate the table without a GPU, run

```sh
python3 tools/summarise_run.py
```

### A small change of view

These 64 × 64 crops from the GB10 run show the same part of the Christmas tree from two nearby camera poses. At pixel (189, 238), one linear RGB channel changes by 0.231883 with stock compositing. The largest channel changes for the volume and hybrid renderer are 0.000070 and 0.000098 respectively.

| View | Stock gsplat | Continuous volume | Hybrid |
| :---: | :---: | :---: | :---: |
| A | <img src="docs/rays/A-stock.png" width="166" alt="Stock crop in view A"> | <img src="docs/rays/A-reference.png" width="166" alt="Volume crop in view A"> | <img src="docs/rays/A-hybrid.png" width="166" alt="Hybrid crop in view A"> |
| B | <img src="docs/rays/B-stock.png" width="166" alt="Stock crop in view B"> | <img src="docs/rays/B-reference.png" width="166" alt="Volume crop in view B"> | <img src="docs/rays/B-hybrid.png" width="166" alt="Hybrid crop in view B"> |

The website lets you inspect the ray through each pixel. These images use the sRGB display transfer. The errors and changes quoted here are in linear RGB.

## Run the website locally

From the repository root, start a static server and open [the local page](http://127.0.0.1:8000/).

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docs
```

The site also works by opening `docs/index.html` directly. To make a self-contained HTML file, run `python3 tools/offline.py Ordered-layers-offline.html`. The output must be a new file outside `docs/`.

## Check the examples

The first two checks require only Python 3.11 or later. The last one uses NumPy and Pillow, included in the renderer environment.

```sh
python3 docs/check_examples.py
python3 tools/check_site.py
python3 tools/check_render_data.py
```

[The recorded ray archive](docs/rays/captured-rays.zip) includes separate instructions for checking the finite certificates on two 64 × 64 crops. The checks distinguish an order that happens to miss the target from a proof that every whole order must miss it.

## Sources

The [Lean project](formal/LICENSE) carries its MIT licence. The [gsplat source](https://github.com/nerfstudio-project/gsplat/tree/937e29912570c372bed6747a5c9bf85fed877bae) is distributed under [Apache 2.0](renderer/gsplat-LICENSE.txt). The benchmark downloads [Keijiro Takahashi’s Christmas Tree](https://huggingface.co/keijiro-tk/splat-data/tree/8eadd6b3319172ce3e1bc5f299e47f4ee9be3434) separately. The website uses [Inter](docs/fonts/OFL.txt).
