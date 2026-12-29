import OrderedLayers.Singletons

/-!
# Merging two compatible labels

The interval of label i is the one it would occupy on the transmission
axis if it appeared just once. Its length is the required contribution.
Two such intervals must meet because the lengths sum to the full span.
Merging the labels in a meeting pair preserves the capacity inequalities.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S U : Finset I} {t w : I → ℝ} {i j : I}

def top (t w : I → ℝ) (i : I) := w i / (1-t i)
def Meet (t w : I → ℝ) (i j : I) :=
  t i * top t w i ≤ top t w j ∧ t j * top t w j ≤ top t w i

omit [DecidableEq I] in
theorem Base.top_length (h : Base S t w) (hi : i ∈ S) :
    top t w i - t i * top t w i = w i := by
  have he := div_mul_cancel₀ (w i) (sub_pos.mpr (h.unit i hi).2).ne'
  unfold top
  linarith

omit [DecidableEq I] in
theorem Base.top_le (h : Base S t w) (hi : i ∈ S) : top t w i ≤ 1 := by
  rw [top,div_le_one (sub_pos.mpr (h.unit i hi).2)]
  simpa using h.cap _ (Finset.singleton_subset_iff.mpr hi)

theorem Base.bottom_le (h : Base S t w) (hi : i ∈ S) :
    T t S ≤ t i * top t w i := by
  have hs : {i} ⊆ S := Finset.singleton_subset_iff.mpr hi
  have ha := h.cap _ (show S \ {i} ⊆ S from Finset.sdiff_subset)
  have hw := wdiff w hs
  have ht := tdiff t hs
  rw [W_one,h.full] at hw
  rw [T_one] at ht
  have he : T t (S \ {i}) ≤ top t w i := by
    rw [top,le_div_iff₀ (sub_pos.mpr (h.unit i hi).2)]
    linarith
  rw [← ht,mul_comm]
  exact mul_le_mul_of_nonneg_left he (h.unit i hi).1.le

theorem Base.top_pos (h : Base S t w) (hi : i ∈ S) : 0 < top t w i :=
  pos_of_mul_pos_right ((h.tpos (Finset.Subset.refl _)).trans_le (h.bottom_le hi))
    (h.unit i hi).1.le

theorem Base.must_meet (h : Base S t w) (hc : 1 < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Meet t w i j := by
  by_contra bad
  have gap : ∀ {U : Finset I}, U ⊆ S → ∀ {i}, i ∈ U → (∀ j ∈ U, top t w j ≤ top t w i) →
      ∀ j ∈ U.erase i, top t w j < t i * top t w i := by
    intro U hu i hi high j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    have ht := (mul_le_of_le_one_left (h.top_pos (hu hj')).le (h.unit j (hu hj')).2.le).trans
      (high j hj')
    exact lt_of_not_ge fun he => bad ⟨i,hu hi,j,hu hj',hne.symm,he,ht⟩
  have pack : ∀ U : Finset I, U ⊆ S → U.Nonempty → ∀ z : ℝ,
      (∀ j ∈ U, top t w j < z) → W w U < z - T t S := by
    intro U
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro hu ne z hz
      obtain ⟨i,hi,high⟩ := U.exists_max_image (top t w) ne
      have sum : w i + W w (U.erase i) = W w U := U.add_sum_erase w hi
      have hv := h.top_length (hu hi)
      rcases (U.erase i).eq_empty_or_nonempty with he|he
      · rw [he,W_empty] at sum
        linarith [h.bottom_le (hu hi),hz i hi]
      · have ht := ih _ (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans hu) he _
          (gap hu hi high)
        linarith [hz i hi]
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi,high⟩ := S.exists_max_image (top t w) ne
  have ne' : (S.erase i).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi]; omega)
  have ht := pack _ (Finset.erase_subset i S) ne' _ (gap (Finset.Subset.refl _) hi high)
  have sum : w i + W w (S.erase i) = W w S := S.add_sum_erase w hi
  linarith only [ht,sum,h.full,h.top_length hi,h.top_le hi]

theorem Base.meet_away (h : Base S t w) (hc : 1 < S.card) (r : I) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ i ≠ r ∧ Meet t w i j := by
  obtain ⟨i,hi,j,hj,hne,hm⟩ := h.must_meet hc
  by_cases he : i = r
  · subst r
    exact ⟨j,hj,i,hi,hne.symm,hne.symm,hm.2,hm.1⟩
  exact ⟨i,hi,j,hj,hne,he,hm⟩

def groupT (t : I → ℝ) (i j : I) := Function.update t i (t i * t j)
def groupW (w : I → ℝ) (i j : I) := Function.update w i (w i + w j)

theorem group_values (t w : I → ℝ) (hi : i ∈ U) (hj : j ∉ U) :
    T (groupT t i j) U = T t (insert j U) ∧ W (groupW w i j) U = W w (insert j U) := by
  unfold T W groupT groupW
  rw [Finset.prod_update_of_mem hi, Finset.sum_update_of_mem hi,
    Finset.prod_insert hj, Finset.sum_insert hj, Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase U t hi,← Finset.add_sum_erase U w hi]
  constructor <;> ring

theorem Base.merge (h : Base S t w) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    Base (S.erase j) (groupT t i j) (groupW w i j) := by
  have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hne,hi⟩
  refine ⟨?_,?_,?_⟩
  · intro u hu
    by_cases he : u = i
    · subst u
      rw [groupT, Function.update_self]
      exact ⟨mul_pos (h.unit i hi).1 (h.unit j hj).1,
        (mul_le_of_le_one_right (h.unit i hi).1.le (h.unit j hj).2.le).trans_lt (h.unit i hi).2⟩
    · rw [groupT,Function.update_of_ne he]
      exact h.unit u (Finset.mem_of_mem_erase hu)
  · intro U hu
    have sub := hu.trans (Finset.erase_subset j S)
    by_cases e : i ∈ U
    · obtain ⟨ht,hw⟩ := group_values t w e (fun h => Finset.notMem_erase _ _ (hu h))
      rw [ht,hw]
      exact h.cap _ (Finset.insert_subset hj sub)
    · rw [T,W,groupT,groupW,Finset.prod_update_of_notMem e,Finset.sum_update_of_notMem e]
      exact h.cap _ sub
  · obtain ⟨ht,hw⟩ := group_values t w hi' (Finset.notMem_erase _ _)
    rw [ht,hw,Finset.insert_erase hj,h.full]

/-- Compatibility in the transmission coordinates used when taking a
merged label apart. X is the whole merged gain, Y the requested i gain. -/
def Share (a b X Y : ℝ) :=
  b*(1-a)*X ≤ (1-a*b)*Y ∧ (1-a*b)*Y ≤ (1-a)*X

omit [DecidableEq I] in
theorem Base.share (h : Base S t w) (hi : i ∈ S) (hj : j ∈ S) (hm : Meet t w i j) :
    Share (t i) (t j) (w i+w j) (w i) := by
  have hp := mul_pos (sub_pos.mpr (h.unit i hi).2) (sub_pos.mpr (h.unit j hj).2)
  unfold Share
  rw [← h.top_length hi,← h.top_length hj]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hm.2 hp.le]
  · linarith only [mul_le_mul_of_nonneg_left hm.1 hp.le]

end OrderedLayers.Split

