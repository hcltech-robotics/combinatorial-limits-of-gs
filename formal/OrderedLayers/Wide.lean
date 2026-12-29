import OrderedLayers.Certificates
import OrderedLayers.Share

/-!
# Distinct Gaussian profiles with a uniform error floor

The two wide profiles can have different centres, widths, and amplitudes.
They need only approximate their designated colour channels. Neither
the continuous colour nor any special function is part of the test.
-/

namespace OrderedLayers.Gaussian
open Set Split
namespace Profile

def Wide (g : Profile) : Prop :=
  4 ≤ g.peak ∧ g.peak ≤ 5 ∧ 0 ≤ g.mu ∧ g.mu ≤ 1 ∧ 1 ≤ g.sigma

variable {g : Profile}

theorem upper (g : Profile) (x : ℝ) : g.field x ≤ (g.peak:ℝ) :=
  mul_le_of_le_one_right (by exact_mod_cast g.peak_pos.le)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

theorem Wide.range (h : g.Wide) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2 ≤ g.field x ∧ g.field x ≤ 5 := by
  obtain ⟨ha,hb,hm,hn,hs⟩ := h
  have h0 : 4 ≤ (g.peak:ℝ) := by exact_mod_cast ha
  have h1 : 0 ≤ g.shape.μ := by change 0 ≤ (g.mu:ℝ); exact_mod_cast hm
  have h2 : g.shape.μ ≤ 1 := by change (g.mu:ℝ) ≤ 1; exact_mod_cast hn
  have h3 : 1 ≤ g.shape.s := by change 1 ≤ (g.sigma:ℝ); exact_mod_cast hs
  refine ⟨?_,(g.upper x).trans (by exact_mod_cast hb)⟩
  have hd : |(x-g.shape.μ)/g.shape.s| ≤ 1 := by
    rw [abs_div,abs_of_pos g.shape.width,div_le_one g.shape.width,abs_le]
    constructor <;> linarith only [hx.1,hx.2,h1,h2,h3]
  have he : 1/2 ≤ bell g.shape x := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hh
    linarith only [hh]
  unfold field
  exact (show (2:ℝ) ≤ 4*(1/2) by norm_num).trans
    (mul_le_mul h0 he (by norm_num) (by linarith))

theorem Wide.transmission (h : g.Wide) : tr g.field 0 1 ≤ 9/56 := by
  have hm : 2 ≤ depth g.field 0 1 := by
    have hh := intervalIntegral.integral_mono_on (zero_le_one' ℝ) (f := fun _ => (2:ℝ))
      intervalIntegrable_const (g.cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) (fun _ hx => (h.range hx).1)
    simpa [depth] using hh
  have ht : Real.exp ((1:ℝ)/8) ≥ 9/8 := by
    linarith only [Real.add_one_le_exp ((1:ℝ)/8)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) ht 16
  rw [← Real.exp_nat_mul,show ((16:ℕ):ℝ)*(1/8)=2 by norm_num] at he
  rw [tr,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith only [he,Real.exp_le_exp.mpr hm]

theorem peak_mass (g : Profile) : depth g.field 0 1 ≤ (g.peak:ℝ) := by
  have hh := intervalIntegral.integral_mono_on (zero_le_one' ℝ) (g := fun _ => (g.peak:ℝ))
    (g.cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) intervalIntegrable_const (fun x _ => g.upper x)
  simpa [depth] using hh

end Profile

namespace Input
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (p : Input I K)
  {i j : I} {u v : K}

omit [Fintype K] [DecidableEq I] [Fintype I] in
theorem density_share (hi : (p.profile i).Wide) (hj : (p.profile j).Wide)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (2/7)*(p.ray.density i x + p.ray.density j x) ≤ p.ray.density j x := by
  simp only [ray]
  linarith only [(hi.range hx).2,(hj.range hx).1]

omit [Fintype K] [DecidableEq I] [Fintype I] in
theorem wide_gap (hi : (p.profile i).Wide) (j : I) :
    1/8 ≤ gapValue (p.ray.transAt 0 1 i) (p.ray.transAt 0 1 j) (2/7) := by
  have ht : p.ray.transAt 0 1 i ≤ 9/56 := hi.transmission
  have h0 := mul_nonneg (p.ray.trans_unit zero_le_one i).1 (p.ray.trans_unit zero_le_one j).1
  unfold gapValue
  linarith only [ht,h0]

omit [Fintype K] [DecidableEq I] [Fintype I] in
theorem other_pass (S : Finset I) (hh : (∑ k ∈ S, (p.profile k).peak) ≤ 1/2) :
    1/2 ≤ T (p.ray.transAt 0 1) S := by
  have hm : depth (p.ray.total S) 0 1 ≤ 1/2 := by
    rw [p.ray.total_depth]
    refine (Finset.sum_le_sum (fun k (_ : k ∈ S) => (p.profile k).peak_mass)).trans ?_
    have hh' := (Rat.cast_le (K := ℝ)).mpr hh
    simpa using hh'
  have he : T (p.ray.transAt 0 1) S = tr (p.ray.total S) 0 1 := by
    rw [tr,p.ray.total_depth,← Finset.sum_neg_distrib,Real.exp_sum]
    rfl
  rw [he,tr]
  exact le_trans (by linarith only [hm]) (Real.add_one_le_exp _)

theorem wide_two_leaves (hne : i ≠ j)
    (hi : (p.profile i).Wide) (hj : (p.profile j).Wide)
    (hrest : (∑ k ∈ Finset.univ \ {i,j}, (p.profile k).peak) ≤ 1/2)
    (hu : NearRead p.ray.color u i (1/100)) (hv : NearRead p.ray.color v j (1/100))
    {ε : ℝ} (he : ε < 83/1600) :
    ∃ q z, (p.ray.query 0 1 ε).checks ∅ (.fork i j (.leaf q) (.leaf z)) := by
  have hp (k : I) : 0 < depth (p.ray.density k) 0 1 := (p.profile k).mass
  apply p.ray.share_refutation zero_le_one hp hne (by norm_num : (1:ℝ)/100 ≤ 1)
    hu hv (p.density_share hi hj) (p.density_share hj hi)
    (by norm_num : (0:ℝ) ≤ 1/8) (p.wide_gap hi j) (p.wide_gap hj i)
  dsimp only
  have h := of_ray p.ray Finset.univ (zero_le_one' ℝ) (fun k _ => hp k)
  linarith only [he,p.other_pass _ hrest,h.tpos (Finset.Subset.refl _)]

theorem wide_floor [Nonempty K] (hne : i ≠ j)
    (hi : (p.profile i).Wide) (hj : (p.profile j).Wide)
    (hrest : (∑ k ∈ Finset.univ \ {i,j}, (p.profile k).peak) ≤ 1/2)
    (hu : NearRead p.ray.color u i (1/100)) (hv : NearRead p.ray.color v j (1/100)) :
    83/1600 ≤ p.optimum := by
  by_contra! he
  obtain ⟨q,z,h⟩ := p.wide_two_leaves hne hi hj hrest hu hv he
  have hn := (p.ray.refutation_iff zero_le_one (fun k => (p.profile k).mass) _).mp ⟨_,h⟩
  obtain ⟨l,hl,hc⟩ := (p.optimum_iff _).mp le_rfl
  exact hn _ hl hc

end Input
end OrderedLayers.Gaussian

