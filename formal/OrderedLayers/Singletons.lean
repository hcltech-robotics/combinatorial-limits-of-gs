import OrderedLayers.StackRay

/-!
# Obstructions from labels that occur only once

A label of transmission t appearing once receives gain (1-t)P, where P
is transmission to its front face. If a second singleton comes later,
its front transmission cannot exceed tP. This is an order-independent
disjunction. A set of labels that violate it pairwise needs all but one
of its members split.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S : Finset I} {L : Stack I} {i j : I}

def UnitPieces (L : Stack I) := ∀ p ∈ L, 0 < p.2 ∧ p.2 < 1

def freq (i : I) (L : Stack I) : ℕ := (L.map Prod.fst).count i
def singles (S : Finset I) (L : Stack I) := S.filter fun i => freq i L = 1

@[simp] theorem freq_nil (i : I) : freq i [] = 0 := rfl
@[simp] theorem freq_cons (i j : I) (q : ℝ) (L : Stack I) :
    freq i ((j,q)::L) = freq i L + (if i = j then 1 else 0) := by
  by_cases he : i = j <;> simp [freq,he,Ne.symm]

theorem freq_zero (hi : freq i L = 0) : remain i L = 1 ∧ gain i L = 0 := by
  apply absent
  intro p hp he
  have hm : i ∈ L.map Prod.fst := List.mem_map.mpr ⟨p,hp,he.symm⟩
  exact (List.count_pos_iff.mpr hm).ne' hi

theorem freq_pos (hi : remain i L < 1) : 0 < freq i L :=
  Nat.pos_of_ne_zero fun e => hi.ne (freq_zero e).1

theorem sum_freq (h : ∀ p ∈ L, p.1 ∈ S) : ∑ i ∈ S, freq i L = L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    have hj : j ∈ S := h (j,q) (by simp)
    simp [Finset.sum_add_distrib, hj, ih (fun p hp => h p (by simp [hp]))]

theorem count_singles (h : ∀ p ∈ L, p.1 ∈ S) (hp : ∀ i ∈ S, remain i L < 1) :
    2 * S.card ≤ L.length + (singles S L).card := by
  have e := S.card_nsmul_le_sum (fun i => freq i L + if freq i L = 1 then 1 else 0) 2
    (fun i hi => by
      have hn := freq_pos (hp i hi)
      dsimp only
      split <;> omega)
  rw [Finset.sum_add_distrib, sum_freq h, Finset.sum_boole] at e
  simpa [singles, Nat.mul_comm] using e

theorem sum_gain (h : ∀ p ∈ L, p.1 ∈ S) : ∑ i ∈ S, gain i L = 1 - through L := by
  induction L with
  | nil => simp [gain]
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    have hj : j ∈ S := h (j,q) (by simp)
    simp only [gain, through_cons, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos hj, ← Finset.mul_sum, ih (fun p hp => h p (by simp [hp]))]
    ring

omit [DecidableEq I] in
theorem tail_unit {p : I × ℝ} (h : UnitPieces (p::L)) : UnitPieces L :=
  fun p hp => h _ (by simp [hp])

theorem gain_bounds (h : UnitPieces L) (i : I) :
    0 ≤ gain i L ∧ gain i L ≤ 1 - remain i L := by
  induction L with
  | nil => simp [gain]
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    have hq : 0 < q ∧ q < 1 := h (j,q) (by simp)
    obtain ⟨h0,h1⟩ := ih (tail_unit h)
    have h2 := mul_le_mul_of_nonneg_left h1 hq.1.le
    have h3 := mul_nonneg hq.1.le h0
    rw [gain,remain_cons]
    by_cases he : i = j
    · rw [if_pos he, if_pos he]
      constructor <;> linarith [hq.2]
    · rw [if_neg he, if_neg he, one_mul, zero_add]
      exact ⟨h3, (mul_le_of_le_one_left h0 hq.2.le).trans h1⟩

def before (t w : I → ℝ) (i j : I) :=
  w j * (1-t i) ≤ t i * w i * (1-t j)

theorem separated (h : UnitPieces L) (hne : i ≠ j) (hi : freq i L = 1) (hj : freq j L = 1) :
    before (fun x => remain x L) (fun x => gain x L) i j ∨
    before (fun x => remain x L) (fun x => gain x L) j i := by
  unfold before
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨a,q⟩ := p
    have hq : 0 < q ∧ q < 1 := h (a,q) (by simp)
    rw [freq_cons] at hi hj
    by_cases ei : i = a
    · subst a
      have hz := freq_zero (show freq i L = 0 by simp at hi; exact hi)
      left
      simp only [remain_cons,gain,if_true,if_neg hne.symm,hz.1,hz.2,mul_one,one_mul,
        mul_zero,add_zero,zero_add]
      have hp := mul_le_mul_of_nonneg_left (gain_bounds (tail_unit h) j).2
        (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le))
      linarith
    by_cases ej : j = a
    · subst a
      have hz := freq_zero (show freq j L = 0 by simp at hj; exact hj)
      right
      simp only [remain_cons,gain,if_true,if_neg hne,hz.1,hz.2,mul_one,one_mul,
        mul_zero,add_zero,zero_add]
      have hp := mul_le_mul_of_nonneg_left (gain_bounds (tail_unit h) i).2
        (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le))
      linarith
    rw [if_neg ei,add_zero] at hi
    rw [if_neg ej,add_zero] at hj
    simp only [remain_cons,gain,if_neg ei,if_neg ej,one_mul,zero_add]
    rcases ih (tail_unit h) hi hj with h'|h'
    · left
      linarith [mul_le_mul_of_nonneg_left h' hq.1.le]
    · right
      linarith [mul_le_mul_of_nonneg_left h' hq.1.le]

theorem equal_separated {q : ℝ} (hq : q < 1) (h : UnitPieces L) (hne : i ≠ j)
    (hi : freq i L = 1) (hj : freq j L = 1) (ei : remain i L = q) (ej : remain j L = q) :
    gain j L ≤ q * gain i L ∨ gain i L ≤ q * gain j L := by
  have he := separated h hne hi hj
  simp only [before, ei,ej,mul_le_mul_iff_left₀ (sub_pos.mpr hq)] at he
  exact he


/-- At least |U|-1 labels in any pairwise incompatible set U must be split. -/
theorem clique (h : UnitPieces L) (hS : ∀ p ∈ L, p.1 ∈ S)
    (hp : ∀ i ∈ S, remain i L < 1) {U : Finset I} (hu : U ⊆ S)
    (bad : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ¬ before (fun a => remain a L) (fun a => gain a L) i j) :
    S.card + U.card ≤ L.length + 1 := by
  have hc : (U ∩ singles S L).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨ui,si⟩ := Finset.mem_inter.mp hi
    obtain ⟨uj,sj⟩ := Finset.mem_inter.mp hj
    by_contra he
    rcases separated h he (Finset.mem_filter.mp si).2 (Finset.mem_filter.mp sj).2 with a|a
    · exact bad i ui j uj he a
    · exact bad j uj i ui (Ne.symm he) a
  have hu' := Finset.card_le_card (Finset.union_subset hu
    (show singles S L ⊆ S from Finset.filter_subset _ _))
  have hs := count_singles hS hp
  have ha := Finset.card_union_add_card_inter U (singles S L)
  omega

/-- Interval bounds on the desired gains give a check independent of L. -/
theorem bounded_clique (h : UnitPieces L) (hS : ∀ p ∈ L, p.1 ∈ S)
    (hp : ∀ i ∈ S, remain i L < 1) {U : Finset I} (hu : U ⊆ S)
    {lo hi : I → ℝ} (ok : ∀ i ∈ U, lo i ≤ gain i L ∧ gain i L ≤ hi i)
    (bad : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      remain i L * hi i * (1-remain j L) < lo j * (1-remain i L)) :
    S.card + U.card ≤ L.length + 1 := by
  apply clique h hS hp hu
  intro i ui j uj he
  have hpos := remain_pos i L (fun p h' => (h _ h').1)
  have h1 := mul_le_mul_of_nonneg_left (ok i ui).2 hpos.le
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hp j (hu uj)).le)
  have h3 := mul_le_mul_of_nonneg_right (ok j uj).1 (sub_nonneg.mpr (hp i (hu ui)).le)
  exact (h2.trans_lt ((bad i ui j uj he).trans_le h3)).not_ge

end OrderedLayers.Split

