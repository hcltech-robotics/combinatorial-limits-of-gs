import OrderedLayers.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous emission and absorption on a finite ray

All fields are continuous on the real line. The ray of interest is [a,b].
A normalized scalar source j satisfies 0 ≤ j ≤ σ. Splitting σ into j and
σ-j gives two effective densities for a single color channel.
-/

noncomputable section

open MeasureTheory
namespace OrderedLayers

def depth (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, f x

def tr (f : ℝ → ℝ) (a b : ℝ) := Real.exp (-depth f a b)

def radiance (f j : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, tr f a x * j x

variable {f j : ℝ → ℝ} {a b c : ℝ}

@[simp] theorem depth_self (f : ℝ → ℝ) (a : ℝ) : depth f a a = 0 := by simp [depth]
@[simp] theorem tr_self (f : ℝ → ℝ) (a : ℝ) : tr f a a = 1 := by simp [tr]
@[simp] theorem radiance_self (f j : ℝ → ℝ) (a : ℝ) : radiance f j a a = 0 := by
  simp [radiance]

theorem depth_append (hf : Continuous f) (a b c : ℝ) :
    depth f a c = depth f a b + depth f b c :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

theorem tr_append (hf : Continuous f) (a b c : ℝ) :
    tr f a c = tr f a b * tr f b c := by
  rw [tr, depth_append hf a b c, neg_add, Real.exp_add]
  rfl

theorem depth_nonneg (hf : ∀ x, 0 ≤ f x) (hab : a ≤ b) : 0 ≤ depth f a b :=
  intervalIntegral.integral_nonneg_of_forall hab hf

theorem tr_le_one (hf : ∀ x, 0 ≤ f x) (hab : a ≤ b) : tr f a b ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (depth_nonneg hf hab))

theorem tr_pos (f : ℝ → ℝ) (a b : ℝ) : 0 < tr f a b := Real.exp_pos _

theorem tr_deriv (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (tr f a) (-(tr f a b * f b)) b := by
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a b)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt
  simpa only [mul_neg] using h.neg.exp

theorem tr_cont (hf : Continuous f) (a : ℝ) : Continuous (tr f a) :=
  continuous_iff_continuousAt.mpr fun x => (tr_deriv hf a x).continuousAt

theorem radiance_append (hf : Continuous f) (hj : Continuous j) (a b c : ℝ) :
    radiance f j a c = radiance f j a b + tr f a b * radiance f j b c := by
  have h : Continuous (fun x => tr f a x * j x) := (tr_cont hf _).mul hj
  unfold radiance
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable a b) (h.intervalIntegrable b c),
    ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change tr f a x * j x = tr f a b * (tr f b x * j x)
  rw [tr_append hf a b x, mul_assoc]

theorem absorbed (hf : Continuous f) (a b : ℝ) :
    radiance f f a b = 1 - tr f a b := by
  have h : Continuous (fun x => -(tr f a x * f x)) := ((tr_cont hf a).mul hf).neg
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := tr f a) (a := a) (b := b) (fun x _ => tr_deriv hf a x)
    (h.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg, tr_self] at e
  unfold radiance
  linarith

theorem constant_mix (hf : Continuous f) (a b r : ℝ)
    (h : ∀ x, j x = f x * r) :
    radiance f j a b = (1 - tr f a b) * r := by
  rw [← absorbed hf]
  unfold radiance
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  change tr f a x * j x = tr f a x * f x * r
  rw [h, mul_assoc]

theorem radiance_complement (hf : Continuous f) (hj : Continuous j) (a b : ℝ) :
    radiance f (f - j) a b = 1 - tr f a b - radiance f j a b := by
  rw [← absorbed hf]
  unfold radiance
  rw [← intervalIntegral.integral_sub (((tr_cont hf a).mul hf).intervalIntegrable a b)
    (((tr_cont hf a).mul hj).intervalIntegrable a b)]
  apply intervalIntegral.integral_congr
  intro x _
  exact mul_sub _ _ _

theorem tr_complement (hf : Continuous f) (hj : Continuous j) (a b : ℝ) :
    tr j a b * tr (f - j) a b = tr f a b := by
  have h : depth (f - j) a b = depth f a b - depth j a b :=
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hj.intervalIntegrable _ _)
  unfold tr
  rw [h, ← Real.exp_add]
  congr 1
  ring

/-- Full extinction can only decrease the visibility of the emitting portion. -/
theorem radiance_upper (hf : Continuous f) (hj : Continuous j)
    (hp : ∀ x, 0 ≤ j x) (hl : ∀ x, j x ≤ f x) (hab : a ≤ b) :
    radiance f j a b ≤ 1 - tr j a b := by
  rw [← absorbed hj]
  apply intervalIntegral.integral_mono_on hab
    (((tr_cont hf _).mul hj).intervalIntegrable _ _)
    (((tr_cont hj _).mul hj).intervalIntegrable _ _)
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (hp x)
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (intervalIntegral.integral_mono_on hx.1 (hj.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (fun t _ => hl t))

theorem radiance_lower (hf : Continuous f) (hj : Continuous j)
    (hp : ∀ x, 0 ≤ j x) (hl : ∀ x, j x ≤ f x) (hab : a ≤ b) :
    tr (f - j) a b - tr f a b ≤ radiance f j a b := by
  have h := radiance_upper (j := f - j) hf (hf.sub hj) (fun x => sub_nonneg.mpr (hl x))
    (fun x => sub_le_self _ (hp x)) hab
  rw [radiance_complement hf hj] at h
  linarith

/-- Secant bound on the integral of the exponential. -/
theorem exp_trapezoid {x : ℝ} (hx : 0 ≤ x) :
    2 * (1 - Real.exp (-x)) ≤ x * (1 + Real.exp (-x)) := by
  let F : ℝ → ℝ := fun y => y * (1 + Real.exp (-y)) - 2 * (1 - Real.exp (-y))
  let d : ℝ → ℝ := fun y => 1 - (y + 1) * Real.exp (-y)
  have hd : ∀ y, HasDerivAt F (d y) y := by
    intro y
    have he := (hasDerivAt_id' y).neg.exp
    have h1 := hasDerivAt_const y (1 : ℝ)
    have h := ((hasDerivAt_id' y).mul (h1.add he)).sub ((h1.sub he).const_mul 2)
    convert h using 1
    simp only [d, Pi.add_apply, Pi.neg_apply]
    ring
  have hc : Continuous d := continuous_const.sub
    ((continuous_id'.add continuous_const).mul continuous_id'.neg.rexp)
  have hn : 0 ≤ ∫ t in (0:ℝ)..x, d t := by
    apply intervalIntegral.integral_nonneg hx
    intro t _
    apply sub_nonneg.mpr
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le).trans
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (fun t _ => hd t) (hc.intervalIntegrable 0 x)] at hn
  have h0 : F 0 = 0 := by simp [F]
  rw [h0, sub_zero] at hn
  exact sub_nonneg.mp hn

/-- One channel, no sorting. Only the two integrated masses are needed.
The total width is at most (1 - exp(-depth/2))². -/
theorem width_sharp (hf : Continuous f) (hj : Continuous j) (a b : ℝ) :
    (1 - tr j a b) - (tr (f - j) a b - tr f a b) ≤
       (1 - Real.exp (-(depth f a b / 2))) ^ 2 := by
  let x := tr j a b
  let y := tr (f - j) a b
  let q := Real.exp (-(depth f a b / 2))
  have he : q^2 = tr f a b := by
    rw [pow_two, ← Real.exp_add, tr]
    congr 1
    ring
  have hp : x * y = q^2 := by rw [he]; exact tr_complement hf hj a b
  have hh : 2*q ≤ x + y := by
    have hx : 0 < x := tr_pos _ _ _
    have hy : 0 < y := tr_pos _ _ _
    nlinarith [sq_nonneg (x-y)]
  change (1-x) - (y-tr f a b) ≤ (1-q)^2
  nlinarith

theorem width_linear (hf : Continuous f) (hj : Continuous j) (hp : ∀ x, 0 ≤ f x)
    (hab : a ≤ b) :
    (1 - tr j a b) - (tr (f - j) a b - tr f a b) ≤
       depth f a b / 4 * (1 - tr f a b) := by
  apply (width_sharp hf hj a b).trans
  let u := depth f a b / 2
  have hu : 0 ≤ u := div_nonneg (depth_nonneg hp hab) (by norm_num)
  have he : tr f a b = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add, tr]
    unfold u
    congr 1
    ring
  have ht := exp_trapezoid hu
  have hn := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  have eq : depth f a b = 2 * u := by unfold u; ring
  change (1 - Real.exp (-u)) ^ 2 ≤ depth f a b / 4 * (1 - tr f a b)
  rw [he, eq]
  nlinarith [mul_le_mul_of_nonneg_right ht hn]

end OrderedLayers

