import OrderedLayers.Merge

/-!
# Interval packing on the transmission axis

With a specified gain w i, a singleton i has a forced interval. A
maximum violation of the capacity inequalities must be a strict prefix
when sorted by upper endpoint. Thus the exponential family is equivalent
to the sorted-prefix test. If all intervals are disjoint in their
interiors and lie below one, even the prefix tests are redundant.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S U P : Finset I} {t w : I → ℝ} {i j : I}

def Apart (S P : Finset I) (t w : I → ℝ) :=
  ∀ i ∈ S, i ∈ P → ∀ j ∈ S, j ∈ P → i ≠ j → before t w i j ∨ before t w j i

def Packed (S : Finset I) (t w : I → ℝ) :=
  (∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1-t i) ∧ W w S = 1-T t S ∧ Apart S S t w

def Prefix (S U : Finset I) (t w : I → ℝ) :=
  U ⊆ S ∧ ∀ i ∈ U, ∀ j ∈ S, j ∉ U → top t w j < top t w i

omit [DecidableEq I] in
theorem top_id (h : t i < 1) : top t w i * (1-t i) = w i :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'

omit [DecidableEq I] in
theorem before_top (hi : t i < 1) (hj : t j < 1) :
    before t w i j ↔ top t w j ≤ t i * top t w i := by
  rw [before,top,top,← mul_div_assoc,div_le_div_iff₀ (sub_pos.mpr hj) (sub_pos.mpr hi)]

omit [DecidableEq I] in
theorem Apart.pack (hu : ∀ k ∈ S, 0 < t k ∧ t k < 1) (ha : Apart S P t w)
    (hs : U ⊆ S) (hp : U ⊆ P) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ i ∈ U, 0 < top t w i)
    (lo : ∀ i ∈ U, a ≤ t i * top t w i) (hi : ∀ i ∈ U, top t w i ≤ b) :
    W w U ≤ b-a := by
  classical
  induction U using Finset.strongInductionOn generalizing b with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · simpa using sub_nonneg.mpr hab
    obtain ⟨i,hi',hmax⟩ := U.exists_max_image (top t w) ne
    have e : w i + W w (U.erase i) = W w U := U.add_sum_erase w hi'
    have he := top_id (w := w) (hu i (hs hi')).2
    have sub := Finset.erase_subset i U
    have hh : ∀ j ∈ U.erase i, top t w j ≤ t i * top t w i := by
      intro j hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      have ti := (hu i (hs hi')).2
      have tj := (hu j (hs hj')).2
      rcases ha i (hs hi') (hp hi') j (hs hj') (hp hj') hne.symm with x|x
      · exact (before_top ti tj).mp x
      have lt := mul_lt_of_lt_one_left (h0 j hj') tj
      exact ((lt.trans_le (hmax j hj')).not_ge ((before_top tj ti).mp x)).elim
    have he' := ih _ (Finset.erase_ssubset hi') (sub.trans hs) (sub.trans hp) (lo i hi')
      (fun j hj => h0 j (sub hj)) (fun j hj => lo j (sub hj)) hh
    linarith only [e,he,he',hi i hi']

theorem violation (hu : ∀ k ∈ S, 0 < t k ∧ t k < 1)
    (hbad : ¬ ∀ U ⊆ S, W w U ≤ 1-T t U) :
    ∃ U, Prefix S U t w ∧ 1-T t U < W w U ∧ ∀ i ∈ U, T t U ≤ t i * top t w i := by
  push Not at hbad
  obtain ⟨V,hv,he⟩ := hbad
  obtain ⟨U,hs,mx⟩ := S.powerset.exists_max_image (fun A => W w A + T t A)
    ⟨V,Finset.mem_powerset.mpr hv⟩
  simp only [Finset.mem_powerset] at hs mx
  have ht (A : Finset I) (hA : A ⊆ S) : 0 < T t A :=
    Finset.prod_pos fun k hk => (hu k (hA hk)).1
  have lo : ∀ i ∈ U, T t U ≤ t i * top t w i := by
    intro i hi
    have hm := mx (U.erase i) ((Finset.erase_subset i U).trans hs)
    have hw : w i + W w (U.erase i) = W w U := U.add_sum_erase w hi
    have hx : t i * T t (U.erase i) = T t U := U.mul_prod_erase t hi
    rw [← hx]
    refine mul_le_mul_of_nonneg_left ?_ (hu i (hs hi)).1.le
    rw [top,le_div_iff₀ (sub_pos.mpr (hu i (hs hi)).2)]
    linarith
  refine ⟨U,⟨hs,?_⟩,by linarith only [he,mx V hv],lo⟩
  intro i hi j hj hn
  have hm := mx (insert j U) (Finset.insert_subset hj hs)
  have hw : W w (insert j U) = w j + W w U := Finset.sum_insert hn
  have hx : T t (insert j U) = t j * T t U := Finset.prod_insert hn
  have hi' := hu i (hs hi)
  have pos := pos_of_mul_pos_right ((ht U hs).trans_le (lo i hi)) hi'.1.le
  have hh : top t w j ≤ T t U := by
    rw [top,div_le_iff₀ (sub_pos.mpr (hu j hj).2)]
    linarith
  exact (hh.trans (lo i hi)).trans_lt (mul_lt_of_lt_one_left pos hi'.2)

theorem prefix_iff (hu : ∀ k ∈ S, 0 < t k ∧ t k < 1) :
    (∀ U ⊆ S, W w U ≤ 1-T t U) ↔ (∀ U, Prefix S U t w → W w U ≤ 1-T t U) := by
  refine ⟨fun h U hU => h U hU.1,?_⟩
  intro h
  by_contra bad
  obtain ⟨U,hs,he,_⟩ := violation hu bad
  exact he.not_ge (h U hs)

theorem Packed.base (h : Packed S t w) (hu : ∀ k ∈ S, 0 < t k ∧ t k < 1) : Base S t w := by
  refine ⟨hu,?_,h.2.1⟩
  by_contra bad
  obtain ⟨U,hs,he,lo⟩ := violation hu bad
  have hpos : 0 < T t U := Finset.prod_pos fun k hk => (hu k (hs.1 hk)).1
  have le : T t U ≤ 1 :=
    Finset.prod_le_one (fun i hi => (hu i (hs.1 hi)).1.le) (fun i hi => (hu i (hs.1 hi)).2.le)
  apply he.not_ge
  apply h.2.2.pack hu hs.1 hs.1 le _ lo
  · intro i hi
    rw [top,div_le_one (sub_pos.mpr (hu i (hs.1 hi)).2)]
    exact (h.1 i (hs.1 hi)).2
  · intro i hi
    exact pos_of_mul_pos_right (hpos.trans_le (lo i hi)) (hu i (hs.1 hi)).1.le

end OrderedLayers.Split
