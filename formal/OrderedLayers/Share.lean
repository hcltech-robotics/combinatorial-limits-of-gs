import OrderedLayers.Spill

/-!
# A pairwise test without the continuous target colour

A lower bound on each density's fraction of a pair also lower-bounds
its fraction of the pair's true contribution. The other labels can
attenuate this pair by at most their combined transmission loss.
-/

noncomputable section
namespace OrderedLayers
open Split

variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
  {i j : I} {u v : K} {γ a b ε : ℝ}

/-- Margin for excluding i before j if label j has share at least s. -/
def gapValue (ti tj s : ℝ) := (1-ti*tj)*s - ti*(1-tj)

namespace Ray
variable (r : Ray I K)

omit [Fintype K] in
theorem pair_mass (h : Base Finset.univ (r.transAt a b) (r.weight Finset.univ a b))
    (hne : i ≠ j) :
    let t := r.transAt a b
    let w := r.weight Finset.univ a b
    T t (Finset.univ \ {i,j}) * (1-t i*t j) ≤ w i + w j := by
  have hu : ({i,j}:Finset I) ⊆ Finset.univ := Finset.subset_univ _
  have hw := wdiff (r.weight Finset.univ a b) hu
  have ht := tdiff (r.transAt a b) hu
  have he : T (r.transAt a b) {i,j} = r.transAt a b i * r.transAt a b j := by
    simp [T,hne]
  have hh : W (r.weight Finset.univ a b) {i,j} =
      r.weight Finset.univ a b i + r.weight Finset.univ a b j := by simp [W,hne]
  rw [he] at ht
  rw [hh,h.full,← ht] at hw
  dsimp only
  linarith only [hw,h.cap _ (show Finset.univ \ {i,j} ⊆ (Finset.univ:Finset I)
    from Finset.sdiff_subset)]

omit [DecidableEq I] [Fintype K] in
theorem share_weight (hab : a ≤ b) {s : ℝ}
    (hs : ∀ x ∈ Set.Icc a b, s * (r.density i x + r.density j x) ≤ r.density j x) :
    let w := r.weight Finset.univ a b
    s * (w i + w j) ≤ w j := by
  dsimp only [weight,radiance]
  have hcont := tr_cont (r.total_cont Finset.univ) a
  have hi := (hcont.mul (r.cont i)).intervalIntegrable (μ := MeasureTheory.volume) a b
  have hj := (hcont.mul (r.cont j)).intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [← intervalIntegral.integral_add hi hj,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((hi.add hj).const_mul _) hj
  intro x hx
  simp only [← mul_add]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hs x hx) (tr_pos _ _ _).le

omit [Fintype K] in
theorem share_margin (hab : a ≤ b)
    (h : Base Finset.univ (r.transAt a b) (r.weight Finset.univ a b))
    (hne : i ≠ j) (hg : γ ≤ 1) {s : ℝ}
    (hs : ∀ x ∈ Set.Icc a b, s * (r.density i x + r.density j x) ≤ r.density j x)
    (hn : 0 ≤ gapValue (r.transAt a b i) (r.transAt a b j) s)
    (hl : let t := r.transAt a b
          ε + γ*(1-T t Finset.univ) <
            (1-γ)*T t (Finset.univ \ {i,j})*gapValue (t i) (t j) s) :
    let t := r.transAt a b
    let w := r.weight Finset.univ a b
    (1-t i*t j)*(ε+γ*(1-T t Finset.univ)) <
      (1-γ)*((1-t i)*w j - t i*(1-t j)*w i) := by
  have hi := h.unit i (Finset.mem_univ _)
  have hj := h.unit j (Finset.mem_univ _)
  have hp : 0 < 1-r.transAt a b i*r.transAt a b j :=
    sub_pos.mpr ((mul_le_of_le_one_right hi.1.le hj.2.le).trans_lt hi.2)
  have hm := mul_le_mul_of_nonneg_left (r.pair_mass h hne) hn
  have hw := mul_le_mul_of_nonneg_left (r.share_weight hab hs) hp.le
  dsimp only [gapValue] at hn hl hm hw ⊢
  refine (mul_lt_mul_of_pos_left hl hp).trans_le ?_
  have h₀ := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hg)
  have h₁ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hg)
  linarith only [h₀,h₁]

theorem share_refutation (hab : a ≤ b) (hp : ∀ k, 0 < depth (r.density k) a b)
    (hne : i ≠ j) (hg : γ ≤ 1) (hu : NearRead r.color u i γ) (hv : NearRead r.color v j γ)
    {s d : ℝ} (hs : ∀ x ∈ Set.Icc a b, s * (r.density i x + r.density j x) ≤ r.density j x)
    (hd : ∀ x ∈ Set.Icc a b, d * (r.density j x + r.density i x) ≤ r.density i x)
    {β : ℝ} (hβ : 0 ≤ β)
    (h1 : β ≤ gapValue (r.transAt a b i) (r.transAt a b j) s)
    (h2 : β ≤ gapValue (r.transAt a b j) (r.transAt a b i) d)
    (hl : let t := r.transAt a b
          ε + γ*(1-T t Finset.univ) < (1-γ)*T t (Finset.univ \ {i,j})*β) :
    ∃ q z, (r.query a b ε).checks ∅ (.fork i j (.leaf q) (.leaf z)) := by
  have h := of_ray r Finset.univ hab (fun k _ => hp k)
  have h0 := mul_nonneg (sub_nonneg.mpr hg) (h.tpos (show Finset.univ \ {i,j} ⊆
    (Finset.univ : Finset I) from Finset.sdiff_subset)).le
  apply r.spill_refutation hab hp hne hg hu hv
  · exact r.share_margin hab h hne hg hs (hβ.trans h1)
      (hl.trans_le (mul_le_mul_of_nonneg_left h1 h0))
  · apply r.share_margin hab h hne.symm hg hd (hβ.trans h2)
    dsimp only
    rw [Finset.pair_comm j i]
    exact hl.trans_le (mul_le_mul_of_nonneg_left h2 h0)

end Ray
end OrderedLayers

