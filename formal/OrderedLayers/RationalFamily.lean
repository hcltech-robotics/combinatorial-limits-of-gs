import OrderedLayers.BlackWhite

/-!
# Rational input and output data for the hard family

The illuminating colors are binary. The white opacities, black opacity,
true foreground target, and queried tolerance are casts of explicitly
specified rationals, even though the calibrated densities use logarithms.
-/

noncomputable section
namespace OrderedLayers.Balance.Data
open Gaussian
variable {I : Type} [DecidableEq I] (D : Data I) {a b : ℝ}

def stepQ : ℚ := 1 / (8 * (D.A:ℚ)^2)
def passQ : ℚ := ∏ i ∈ D.white, (1-D.stepQ*D.w i)
def opacityQ (i : I) : ℚ := if i ∈ D.white then D.stepQ * D.w i else 1-D.passQ
def targetQ : ℚ := (1-D.passQ^2)/2
def epsilonQ : ℚ := (1-D.passQ) * D.stepQ / 4

omit [DecidableEq I] in
theorem cast_step : (D.stepQ : ℝ) = D.s := by simp [stepQ,s]

omit [DecidableEq I] in
theorem cast_pass : (D.passQ : ℝ) = D.T := by
  simp [passQ,T,P,z,cast_step]

theorem cast_alpha (i : I) : (D.opacityQ i : ℝ) = D.alpha i := by
  by_cases h : i ∈ D.white <;> simp [opacityQ,alpha,h,cast_pass,cast_step,z]

omit [DecidableEq I] in
theorem cast_target : (D.targetQ : ℝ) = (1-D.T^2)/2 := by
  simp [targetQ,cast_pass]

omit [DecidableEq I] in
theorem cast_epsilon : (D.epsilonQ : ℝ) = D.scale/4 := by
  simp [epsilonQ,scale,cast_pass,cast_step]

theorem rational_instance (g : Shape) (hab : a < b) :
    let r := D.scene g hab
    (∀ i, (D.opacityQ i : ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
      r.density i = calibrated g a b (D.opacityQ i : ℝ)) ∧
    (∀ k, r.target D.labels a b k = D.targetQ) ∧
    0 < (D.epsilonQ : ℝ) ∧
    (Feasible (r.layers hab.le) D.labels (r.target D.labels a b) D.epsilonQ ↔ D.partition) ∧
    (D.partition → r.optimalError D.labels hab.le ≤ (D.epsilonQ:ℝ)/4) ∧
    (¬ D.partition → 7*(D.epsilonQ:ℝ)/4 ≤ r.optimalError D.labels hab.le) := by
  intro r
  rw [D.cast_epsilon]
  refine ⟨?_,?_,div_pos D.scale_pos (by norm_num),D.partition_iff g hab,?_,?_⟩
  · intro i
    rw [D.cast_alpha]
    exact ⟨D.alpha_unit i,rfl⟩
  · exact fun k => (D.forced_target g hab k).trans D.cast_target.symm
  · intro hy
    exact (D.yes g hab hy).trans (le_of_eq (by ring))
  · intro hn
    exact le_trans (le_of_eq (by ring)) (D.no g hab hn)

end OrderedLayers.Balance.Data

