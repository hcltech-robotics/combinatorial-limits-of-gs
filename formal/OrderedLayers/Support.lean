import OrderedLayers.Contrast

/-!
# Support in each linear direction

The weight of a fixed label decreases when further extinction is added.
The least score can therefore be moved to the back without decreasing
the projected answer. This proof permits negative linear scores.
-/

noncomputable section
namespace OrderedLayers.Ray
open Tones
variable {I K : Type} (r : Ray I K) {a b : ℝ}

def weight (S : Finset I) (a b : ℝ) (i : I) :=
  radiance (r.total S) (r.density i) a b

theorem weighted (S : Finset I) (a b : ℝ) (s : I → ℝ) :
    r.signedTarget s S a b = ∑ i ∈ S, r.weight S a b i * s i := by
  unfold signedTarget radiance signedSource weight
  have eq : ∀ x, tr (r.total S) a x * (∑ i ∈ S, r.density i x * s i) =
      ∑ i ∈ S, tr (r.total S) a x * r.density i x * s i := by
    intro x
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [eq]
  rw [intervalIntegral.integral_finset_sum
    (f := fun i x => tr (r.total S) a x * r.density i x * s i)
    (fun i _ => (((tr_cont (r.total_cont S) a).mul (r.cont i)).mul continuous_const).intervalIntegrable a b)]
  simp only [intervalIntegral.integral_mul_const, radiance]

theorem weight_sum (S : Finset I) (a b : ℝ) :
    ∑ i ∈ S, r.weight S a b i = 1 - tr (r.total S) a b := by
  have he := r.weighted S a b (fun _ => 1)
  have hj : r.signedSource (fun _ => 1) S = r.total S := by
    funext x
    simp [signedSource, total]
  rw [signedTarget, hj, absorbed (r.total_cont S)] at he
  simpa only [mul_one] using he.symm

theorem weight_antitone {U S : Finset I} (h : U ⊆ S) (hab : a ≤ b) (i : I) :
    r.weight S a b i ≤ r.weight U a b i := by
  apply intervalIntegral.integral_mono_on hab
    (((tr_cont (r.total_cont S) a).mul (r.cont i)).intervalIntegrable a b)
    (((tr_cont (r.total_cont U) a).mul (r.cont i)).intervalIntegrable a b)
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (r.pos i x)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply intervalIntegral.integral_mono_on hx.1
    ((r.total_cont U).intervalIntegrable a x) ((r.total_cont S).intervalIntegrable a x)
  intro y _
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ => r.pos j y)

theorem weighted_shift (S : Finset I) (s : I → ℝ) (c a b : ℝ) :
    r.signedTarget s S a b - (1-tr (r.total S) a b)*c =
      ∑ i ∈ S, r.weight S a b i * (s i - c) := by
  rw [r.weighted, ← r.weight_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem target_vector (S : Finset I) (a b : ℝ) :
    r.target S a b = ∑ i ∈ S, r.weight S a b i • r.color i := by
  funext k
  rw [Finset.sum_apply]
  exact r.weighted S a b (fun i => r.color i k)

theorem layers_projection [Fintype K] (hab : a ≤ b) (l : List I) (φ : (K → ℝ) →L[ℝ] ℝ) :
    φ ((r.layers hab).render l) = bias (r.transAt a b) (fun i => φ (r.color i)) l := by
  induction l with
  | nil => simp [bias]
  | cons i l ih =>
    have he : (r.layers hab).render (i::l) = (1-r.transAt a b i) • r.color i +
        r.transAt a b i • (r.layers hab).render l := by
      funext k
      simp [Model.over, layers, transAt]
    rw [he, map_add, map_smul, map_smul, ih, bias]
    rfl

variable [DecidableEq I]

theorem delete_min (S : Finset I) (s : I → ℝ) (hab : a ≤ b)
    {i : I} (hi : i ∈ S) (h : ∀ j ∈ S, s i ≤ s j) :
    r.signedTarget s S a b - (1-tr (r.total S) a b)*s i ≤
      r.signedTarget s (S.erase i) a b - (1-tr (r.total (S.erase i)) a b)*s i := by
  rw [r.weighted_shift, r.weighted_shift]
  conv_lhs => rw [← Finset.sum_erase_add _ _ hi, sub_self, mul_zero, add_zero]
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (r.weight_antitone (Finset.erase_subset i S) hab j)
    (sub_nonneg.mpr (h j (Finset.mem_of_mem_erase hj)))

/-- For every score there is an order whose score is at least the volume's. -/
theorem upper_order (S : Finset I) (s : I → ℝ) (hab : a ≤ b) :
    ∃ l, IsOrder S l ∧ r.signedTarget s S a b ≤ bias (r.transAt a b) s l := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | ne
    · subst S
      exact ⟨[], ⟨by simp, by simp⟩, by simp [weighted, bias]⟩
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image s ne
    obtain ⟨l, hl, hle⟩ := ih _ (Finset.erase_ssubset hi)
    have hcons : IsOrder S (i :: l) := cons_iff.mpr ⟨hi, hl⟩
    have he : tr (r.total S) a b = r.transAt a b i * tr (r.total (S.erase i)) a b := by
      rw [← r.trans_product hcons, prod_cons, r.trans_product hl]
    refine ⟨l ++ [i], (order_perm hcons).mpr List.perm_append_comm, ?_⟩
    have h := r.delete_min S s hab hi hmin
    rw [he] at h
    rw [bias_append, r.trans_product hl, bias, bias]
    linarith

theorem lower_order (S : Finset I) (s : I → ℝ) (hab : a ≤ b) :
    ∃ l, IsOrder S l ∧ bias (r.transAt a b) s l ≤ r.signedTarget s S a b := by
  obtain ⟨l, hl, he⟩ := r.upper_order S (-s) hab
  refine ⟨l, hl, ?_⟩
  rw [flip_bias, r.weighted] at he
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at he
  rw [r.weighted]
  exact he

end OrderedLayers.Ray

