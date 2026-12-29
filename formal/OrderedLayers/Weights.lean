import OrderedLayers.Support

/-!
# A two-cell obstruction for individual label weights

These results concern individual contributions, not color after cancellation.
The two-cell expression uses only isolated and total transmittances.
-/
noncomputable section
namespace OrderedLayers.Ray
open Tones
variable {I K : Type} (r : Ray I K) {a b x : ℝ} {S : Finset I}

def twoCell (S : Finset I) (a x b : ℝ) (i : I) :=
  (tr (r.density i) a x - tr (r.total S) a x) * (1 - tr (r.density i) x b)

theorem isolated_upper (hab : a ≤ b) {i : I} (hi : i ∈ S) :
    r.weight S a b i ≤ 1 - tr (r.density i) a b := by
  apply radiance_upper (r.total_cont S) (r.cont i) (r.pos i) _ hab
  intro y
  exact Finset.single_le_sum (f := fun j => r.density j y) (fun j _ => r.pos j y) hi

theorem twoCell_le (hax : a ≤ x) (hxb : x ≤ b) {i : I} (hi : i ∈ S) :
    r.twoCell S a x b i ≤ (1 - r.transAt a b i) - r.weight S a b i := by
  have h1 := r.isolated_upper hax hi
  have h2 := mul_le_mul_of_nonneg_left (r.isolated_upper hxb hi) (tr_pos (r.total S) a x).le
  unfold weight at *
  unfold twoCell transAt
  rw [tr_append (r.cont i) a x b, radiance_append (r.total_cont S) (r.cont i) a x b]
  linarith

variable [DecidableEq I]

def layerWeight (a b : ℝ) (l : List I) (i : I) :=
  bias (r.transAt a b) (fun j => if i = j then 1 else 0) l

theorem weight_absent {i : I} {l : List I} (hi : i ∉ l) (a b : ℝ) :
    r.layerWeight a b l i = 0 := by
  have h : ∀ j ∈ l, (if i = j then (1:ℝ) else 0) = 0 := by
    intro j hj
    exact if_neg (by intro he; exact hi (he.symm ▸ hj))
  rw [layerWeight, flat_bias _ _ h, mul_zero]

theorem weight_first {i : I} {l : List I} (h : (i :: l).Nodup) (a b : ℝ) :
    r.layerWeight a b (i :: l) i = 1 - r.transAt a b i := by
  change (1-r.transAt a b i) * (if i = i then 1 else 0) +
    r.transAt a b i * r.layerWeight a b l i = _
  rw [r.weight_absent (List.nodup_cons.mp h).1]
  simp

theorem weight_mass (S : Finset I) (a b : ℝ) (l : List I) (h : ∀ j ∈ l, j ∈ S) :
    ∑ i ∈ S, r.layerWeight a b l i = 1 - prod (r.transAt a b) l := by
  induction l with
  | nil => simp [layerWeight, bias]
  | cons j l ih =>
    have hj := h j (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    unfold layerWeight at *
    simp only [bias, Finset.sum_add_distrib, ← Finset.mul_sum, ht, prod_cons]
    simp [hj]
    ring

/-- The first label alone supplies a maximum-coordinate lower bound, and
mass conservation doubles it in the sum of absolute weight errors. -/
theorem weight_obstruction {l : List I} (hl : IsOrder S l) (he : S.Nonempty)
    (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ i ∈ S,
      r.twoCell S a x b i ≤ |r.layerWeight a b l i - r.weight S a b i| ∧
      2 * r.twoCell S a x b i ≤
        ∑ j ∈ S, |r.layerWeight a b l j - r.weight S a b j| := by
  cases l with
  | nil =>
    have hem : S = ∅ := hl.2.symm
    exact (he.ne_empty hem).elim
  | cons i l =>
    have hi := (cons_iff.mp hl).1
    let d := fun j => r.layerWeight a b (i::l) j - r.weight S a b j
    have hd : r.twoCell S a x b i ≤ d i := by
      unfold d
      rw [r.weight_first hl.1]
      exact r.twoCell_le hax hxb hi
    have hsum : ∑ j ∈ S, d j = 0 := by
      unfold d
      rw [Finset.sum_sub_distrib, r.weight_sum, r.weight_mass, r.trans_product hl, sub_self]
      rw [← hl.2]
      simp
    have h1 := S.sum_erase_add d hi
    have h2 := (Finset.abs_sum_le_sum_abs d (S.erase i))
    have h3 := neg_le_abs (∑ j ∈ S.erase i, d j)
    refine ⟨i, hi, hd.trans (le_abs_self _), ?_⟩
    change 2 * r.twoCell S a x b i ≤ ∑ j ∈ S, |d j|
    rw [← Finset.sum_erase_add _ _ hi]
    linarith [le_abs_self (d i)]

theorem twoCell_pos (hax : a < x) (hxb : x < b) (hc : 1 < S.card)
    (hp : ∀ i ∈ S, ∀ y, 0 < r.density i y) {i : I} (hi : i ∈ S) :
    0 < r.twoCell S a x b i := by
  have hs : 0 < depth (r.total (S.erase i)) a x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos
      ((r.total_cont _).intervalIntegrable _ _) _ hax
    intro y
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_ne hc i
    exact (hp j hj y).trans_le (Finset.single_le_sum
      (f := fun k => r.density k y) (fun k _ => r.pos k y) (Finset.mem_erase.mpr ⟨he,hj⟩))
  have hf : 0 < depth (r.density i) x b :=
    intervalIntegral.intervalIntegral_pos_of_pos ((r.cont i).intervalIntegrable _ _) (hp i hi) hxb
  apply mul_pos _ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hf)))
  apply sub_pos.mpr
  apply Real.exp_lt_exp.mpr
  rw [r.total_depth, ← Finset.sum_erase_add _ _ hi, ← r.total_depth]
  linarith

theorem positive_impossible (hab : a < b) (hc : 1 < S.card)
    (hp : ∀ i ∈ S, ∀ y, 0 < r.density i y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l, IsOrder S l →
      (∃ i ∈ S, δ ≤ |r.layerWeight a b l i - r.weight S a b i|) ∧
        2*δ ≤ ∑ j ∈ S, |r.layerWeight a b l j - r.weight S a b j| := by
  have he : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hax,hxb⟩ := exists_between hab
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (r.twoCell S a x b) he
  refine ⟨_, r.twoCell_pos hax hxb hc hp hi, fun l hl => ?_⟩
  obtain ⟨j,hj,h1,h2⟩ := r.weight_obstruction hl he hax.le hxb.le
  exact ⟨⟨j,hj,(hmin j hj).trans h1⟩, by linarith [hmin j hj]⟩

end OrderedLayers.Ray

