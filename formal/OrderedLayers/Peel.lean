import OrderedLayers.Capacity

/-!
# Creating a tight cut by consuming part of one layer

In an unsaturated block choose any label i. The smallest feasible
transmission of an initial piece of i is the largest utilization ratio
W(U)/(1-T(U)) over nonempty U avoiding i. At that value a new cut is tight.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S U : Finset I} {t w : I → ℝ}

def restT (t : I → ℝ) (i : I) (q : ℝ) (j : I) := t j / (if i = j then q else 1)
def restW (w : I → ℝ) (i : I) (q : ℝ) (j : I) := (w j - (if i = j then 1-q else 0)) / q

theorem rest_prod (t : I → ℝ) (i : I) (q : ℝ) (U : Finset I) :
    T (restT t i q) U = T t U / (if i ∈ U then q else 1) := by
  unfold T restT
  rw [Finset.prod_div_distrib, Finset.prod_ite_eq]

theorem rest_sum (w : I → ℝ) (i : I) (q : ℝ) (U : Finset I) :
    W (restW w i q) U = (W w U - (if i ∈ U then 1-q else 0)) / q := by
  unfold W restW
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq]

def HasCut (S : Finset I) (t w : I → ℝ) := ∃ U ∈ tight S t w, U ⊂ S

omit [DecidableEq I] in
theorem Base.slack (h : Base S t w) (hc : ¬ HasCut S t w)
    (hu : U ⊂ S) (hn : U.Nonempty) : W w U < 1 - T t U := by
  exact lt_of_le_of_ne (h.cap _ hu.1) fun e => hc ⟨U, mem_tight.mpr ⟨hu.1,hn,e⟩,hu⟩

theorem Base.peel (h : Base S t w) (hc : ¬ HasCut S t w)
    (hs : 1 < S.card) {i : I} (hi : i ∈ S) :
    ∃ q, t i < q ∧ q < 1 ∧ Base S (restT t i q) (restW w i q) ∧
      HasCut S (restT t i q) (restW w i q) := by
  let A := (S.erase i).powerset.filter Finset.Nonempty
  have mem : ∀ V : Finset I, V ∈ A ↔ (V ⊆ S ∧ i ∉ V) ∧ V.Nonempty := by
    intro V
    simp only [A, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  have ne : (S.erase i).Nonempty := (Finset.erase_nonempty hi).mpr
    (Finset.one_lt_card_iff_nontrivial.mp hs)
  have ha : S.erase i ∈ A :=
    (mem _).mpr ⟨⟨Finset.erase_subset _ _, Finset.notMem_erase _ _⟩, ne⟩
  obtain ⟨B,hb,hmax⟩ := A.exists_max_image (fun V => W w V / (1-T t V)) ⟨_,ha⟩
  obtain ⟨⟨hB,hiB⟩,hne⟩ := (mem B).mp hb
  let q := W w B / (1-T t B)
  have proper : B ⊂ S := ⟨hB, fun h' => hiB (h' hi)⟩
  have hBpos := sub_pos.mpr (h.tlt hB hne)
  have h1 : q < 1 := (div_lt_one hBpos).mpr (h.slack hc proper hne)
  have h0 : t i < q := by
    apply lt_of_lt_of_le _ (hmax _ ha)
    rw [lt_div_iff₀ (sub_pos.mpr (h.tlt (Finset.erase_subset _ _) ne))]
    have ht : t i * T t (S.erase i) = T t S := Finset.mul_prod_erase S _ hi
    have hw : W w (S.erase i) = W w S - w i := Finset.sum_erase_eq_sub hi
    have hs' : ({i} : Finset I) ⊂ S := by
      refine ⟨Finset.singleton_subset_iff.mpr hi, ?_⟩
      intro hh
      have := Finset.card_le_card hh
      simp only [Finset.card_singleton] at this
      omega
    have hw' := h.slack hc hs' (Finset.singleton_nonempty i)
    rw [W_one, T_one] at hw'
    linarith [h.full]
  have hq := (h.unit i hi).1.trans h0
  refine ⟨q, h0, h1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    unfold restT
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      exact ⟨div_pos (h.unit i hi).1 hq, (div_lt_one hq).mpr h0⟩
    · rw [if_neg he, div_one]
      exact h.unit j hj
  · intro V hv
    rw [rest_prod, rest_sum]
    by_cases hm : i ∈ V
    · rw [if_pos hm, if_pos hm, div_le_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne']
      linarith [h.cap V hv]
    · rw [if_neg hm, if_neg hm, sub_zero, div_one, div_le_iff₀ hq]
      rcases V.eq_empty_or_nonempty with rfl | hn
      · simp
      have h2 := (div_le_iff₀ (sub_pos.mpr (h.tlt hv hn))).mp
        (show W w V / (1 - T t V) ≤ q from hmax V ((mem V).mpr ⟨⟨hv,hm⟩, hn⟩))
      simpa only [mul_comm q] using h2
  · rw [rest_prod, rest_sum, if_pos hi, if_pos hi, div_eq_iff hq.ne', sub_mul,
      div_mul_cancel₀ _ hq.ne']
    linarith [h.full]
  · refine ⟨B, mem_tight.mpr ⟨hB, hne, ?_⟩, proper⟩
    rw [rest_prod, rest_sum, if_neg hiB, if_neg hiB, sub_zero, div_one, div_eq_iff hq.ne']
    exact (mul_div_cancel₀ (W w B) hBpos.ne').symm

end OrderedLayers.Split

