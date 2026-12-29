# Lean proofs

The development concerns a single ray with positive optical depths and fixed linear colours. The same Gaussian may contribute at several depths. A whole layer gets one place in the order. A split layer may occur more than once, with its colour unchanged and its total optical depth preserved.

For `n` labels and `d` observed channels, an exact stack needs at most `min(n + d, 2n − 1)` pieces. This bound is sharp in the worst case. For RGB it gives at most three extra pieces. A different construction blends the outputs of at most four whole orders.

## Build and check

Install [elan](https://github.com/leanprover/elan) and Git. Run these commands from the repository root. The [toolchain](lean-toolchain) selects Lean 4.24.0. The [Lake manifest](lake-manifest.json) pins Mathlib v4.24.0 and its dependencies.

```sh
cd formal
lean --version
lake exe cache get \
  Mathlib.Analysis.Convex.Caratheodory \
  Mathlib.Analysis.Convex.Topology \
  Mathlib.Analysis.NormedSpace.HahnBanach.Separation \
  Mathlib.Analysis.SpecialFunctions.ExpDeriv \
  Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional \
  Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build OrderedLayers
lake env lean Examples.lean
lake env lean --trust=0 Audit.lean > Audit.local.txt
diff -u Axioms.txt Audit.local.txt
```

The cache step downloads prebuilt dependencies for the imports used here. The first build needs network access and several gigabytes of disk space. No GPU is required.

[Examples.lean](Examples.lean) first prints `true, false, true, false, true, false` on separate lines, then prints theorem signatures. The final `diff` should produce no output.

## Entry points

[OrderedLayers.lean](OrderedLayers.lean) imports the development, covering 80 local modules. These are useful starting points in the `OrderedLayers` namespace.

| Declaration | Result |
| --- | --- |
| [`Ray.all_fail_iff`](OrderedLayers/Disjunction.lean#L100) | Every order fails a given tolerance exactly when no feasible packed weights meet it. |
| [`Ray.share_refutation`](OrderedLayers/Share.lean#L84) | Under the stated colour and density hypotheses, a pair of labels can rule out all orders. |
| [`Ray.rgb_four`](OrderedLayers/Hull.lean#L61) | A convex combination of at most four order colours recovers the continuous RGB target. |
| [`Ray.optimal_twice`](OrderedLayers/Protected.lean#L47) | An exact stack meets the piece bound, uses each label at most twice and leaves any one prescribed label whole. |
| [`Sharp.sharp_for_all`](OrderedLayers/Sharp.lean#L235) | For each positive label count and each channel count, examples attain the piece bound. |

[Audit.lean](Audit.lean) asks Lean to report the axiom dependencies of 203 selected declarations. [Axioms.txt](Axioms.txt) records those reports. The only dependencies reported are `propext`, `Classical.choice` and `Quot.sound`. The audit covers mathematical statements. The [renderer](../renderer/) checks its floating-point outputs separately.

The [theorem index on Hugging Face](https://huggingface.co/datasets/chrisvoncsefalvay/combinatorial-limits-of-gs/tree/50dce89b5f1e2c497df62e4cce41f3564f8681bb) contains the corresponding source and a searchable catalogue. The files in this directory are distributed under the [MIT licence](LICENSE).
