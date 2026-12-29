import OrderedLayers.Singletons

/-!
# Equivalence at the unsplit budget

When every input has positive optical depth, a valid stack with at most
one piece per input on average is exactly one whole-layer ordering.
-/

noncomputable section
namespace OrderedLayers
open Split

variable {I K : Type} [DecidableEq I]
variable {L : Stack I} {S : Finset I} {a b : ℝ} {r : Ray I K}

namespace Split

theorem order_of_short (hS : ∀ p ∈ L, p.1 ∈ S)
    (hp : ∀ i ∈ S, remain i L < 1) (hn : L.length ≤ S.card) :
    IsOrder S (L.map Prod.fst) := by
  have h := count_singles hS hp
  have he : singles S L = S := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by omega)
  have hmem : ∀ i, i ∈ L.map Prod.fst ↔ i ∈ S := by
    intro i
    constructor
    · intro hi
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
      exact hS p hp
    · intro hi
      exact List.count_pos_iff.mp (freq_pos (hp i hi))
  constructor
  · apply List.nodup_iff_count_le_one.mpr
    intro i
    by_cases hi : i ∈ S
    · have hs : i ∈ singles S L := he.symm ▸ hi
      exact (Finset.mem_filter.mp hs).2.le
    · exact (le_of_not_gt fun e => hi ((hmem i).mp (List.count_pos_iff.mp
        (lt_trans Nat.zero_lt_one e))))
  · ext i
    exact List.mem_toFinset.trans (hmem i)

theorem single_trans (h : (L.map Prod.fst).Nodup) (p : I × ℝ) (hp : p ∈ L) :
    p.2 = remain p.1 L := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    obtain ⟨i,q⟩ := a
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl | hmem
    · have hz : freq i L = 0 := Nat.eq_zero_of_not_pos fun e => h.1 (List.count_pos_iff.mp e)
      simp [(freq_zero hz).1]
    · have he : p.1 ≠ i := fun e => h.1 (List.mem_map.mpr ⟨p,hmem,e⟩)
      rw [remain_cons, if_neg he, one_mul, ← ih h.2 hmem]

end Split
namespace Ray

omit [DecidableEq I] in
theorem as_render (r : Ray I K) (hab : a ≤ b)
    (h : ∀ p ∈ L, p.2 = r.transAt a b p.1) :
    paint r.color L = (r.layers hab).render (L.map Prod.fst) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨i,q⟩ := p
    have he : q = r.transAt a b i := h (i,q) (by simp)
    rw [paint, ih (fun p hp => h _ (by simp [hp])), List.map_cons, Model.render_cons]
    ext k
    simp [he, Model.over, layers, transAt]

theorem StackAt.unsplit (h : r.StackAt S a b L) (hab : a ≤ b)
    (hp : ∀ i ∈ S, r.transAt a b i < 1) (hn : L.length ≤ S.card) :
    IsOrder S (L.map Prod.fst) ∧ paint r.color L = (r.layers hab).render (L.map Prod.fst) := by
  have ho := order_of_short (S := S) (L := L) (fun p h' => (h.valid p h').1)
    (fun i hi => by rw [h.labels i hi]; exact hp i hi) hn
  refine ⟨ho, r.as_render hab ?_⟩
  exact fun p hp => (single_trans ho.1 p hp).trans (h.labels p.1 (h.valid p hp).1)

def within (r : Ray I K) (S : Finset I) (a b : ℝ) (n : ℕ) (ε : ℝ) :=
  ∃ L, r.StackAt S a b L ∧ L.length ≤ n ∧ Close (paint r.color L) (r.target S a b) ε

theorem order_stack (r : Ray I K) (hab : a ≤ b)
    (hp : ∀ i ∈ S, r.transAt a b i < 1) {l : List I} (ho : IsOrder S l) :
    ∃ L, r.StackAt S a b L ∧ L.length = S.card ∧ paint r.color L = (r.layers hab).render l := by
  let L := l.map fun i => (i,r.transAt a b i)
  have he : L.map Prod.fst = l := by simp [L,Function.comp_def]
  have mem : ∀ p ∈ L, p.1 ∈ S ∧ p.2 = r.transAt a b p.1 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨ho.2 ▸ List.mem_toFinset.mpr hi,rfl⟩
  have eq : through L = ∏ i ∈ S, r.transAt a b i := by
    unfold through
    rw [← ho.2, List.prod_toFinset _ ho.1]
    simp [L, Function.comp_def]
  refine ⟨L, ⟨?_, ?_, ?_⟩, by simp [L,ho.length_eq], ?_⟩
  · intro p h
    obtain ⟨hi,ht⟩ := mem p h
    exact ⟨hi, ht.symm ▸ show 0 < r.transAt a b p.1 from tr_pos _ _ _, ht.symm ▸ hp _ hi⟩
  · rw [eq, tr, r.total_depth, ← Finset.sum_neg_distrib, Real.exp_sum]
    rfl
  · intro i hi
    have hm : i ∈ L.map Prod.fst := by rw [he, ← List.mem_toFinset, ho.2]; exact hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact (single_trans (by rw [he]; exact ho.1) p hp).symm.trans (mem p hp).2
  · rw [r.as_render hab (fun p h => (mem p h).2), he]

theorem within_unsplit (r : Ray I K) (hab : a ≤ b)
    (hp : ∀ i ∈ S, r.transAt a b i < 1) (ε : ℝ) :
    r.within S a b S.card ε ↔ Feasible (r.layers hab) S (r.target S a b) ε := by
  constructor
  · rintro ⟨L,h,hn,hc⟩
    obtain ⟨ho,he⟩ := h.unsplit hab hp hn
    rw [he] at hc
    exact ⟨_,ho,hc⟩
  · rintro ⟨l,ho,hc⟩
    obtain ⟨L,h,hn,he⟩ := r.order_stack hab hp ho
    exact ⟨L,h,hn.le,he.symm ▸ hc⟩

end Ray
end OrderedLayers

