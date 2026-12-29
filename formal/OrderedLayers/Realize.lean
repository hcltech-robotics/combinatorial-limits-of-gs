import OrderedLayers.Stack

/-!
# A piece count for a prescribed set of contribution weights

Each existing tight cut saves one piece. This strengthens the bound 2n−1
and is the step that permits a dimension-dependent bound later.
-/

noncomputable section
namespace OrderedLayers.Split

variable {I : Type} [DecidableEq I] {S : Finset I} {t w : I → ℝ}

def Short (S : Finset I) (t w : I → ℝ) :=
  ∃ L : Stack I, Realizes S t w L ∧ L.length + (tight S t w).card ≤ 2 * S.card

omit [DecidableEq I] in
theorem no_cut_card (hc : ¬ HasCut S t w) : (tight S t w).card ≤ 1 := by
  have h : ∀ U ∈ tight S t w, U = S := by
    intro U hu
    have sub := (mem_tight.mp hu).1
    by_contra hne
    exact hc ⟨U,hu,sub,fun hs => hne (Finset.Subset.antisymm sub hs)⟩
  exact Finset.card_le_one.mpr fun U hu V hv => (h U hu).trans (h V hv).symm

omit [DecidableEq I] in
theorem Base.cut_card (h : Base S t w) (hc : HasCut S t w) : 1 < (tight S t w).card := by
  obtain ⟨U, hu, hs⟩ := hc
  have hn := (mem_tight.mp hu).2.1.mono hs.1
  exact Finset.one_lt_card.mpr ⟨U,hu,S,h.self hn,fun e => hs.2 (e ▸ Finset.Subset.refl _)⟩

theorem Base.realize (h : Base S t w) : Short S t w := by
  induction S using Finset.strongInductionOn generalizing t w with
  | _ S ih =>
    have split : ∀ {u v : I → ℝ}, Base S u v → HasCut S u v → Short S u v := by
      intro u v hb hc
      obtain ⟨U, hu, hs⟩ := hc
      have ne := (mem_tight.mp hu).2.1
      obtain ⟨L,hl,nl⟩ := ih U hs (hb.left hu)
      obtain ⟨R,hr,nr⟩ := ih (S \ U) (Finset.sdiff_ssubset hs.1 ne) (hb.right hu)
      refine ⟨L++R, Realizes.combine hb hs.1 hl hr, ?_⟩
      rw [List.length_append]
      have he := Finset.card_sdiff_add_card_eq_card hs.1
      have ht := hb.tight_count hu
      omega
    by_cases hc : HasCut S t w
    · exact split h hc
    have hk := no_cut_card hc
    rcases S.eq_empty_or_nonempty with rfl | ne
    · refine ⟨[], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
      simp [tight]
    by_cases hs : 1 < S.card
    · obtain ⟨i,hi⟩ := ne
      obtain ⟨q,hq,hq',hb,hcut⟩ := h.peel hc hs hi
      obtain ⟨L,hr,nr⟩ := split hb hcut
      refine ⟨(i,q) :: L, Realizes.prepend hi ((h.unit i hi).1.trans hq) hq' hr, ?_⟩
      have h2 := hb.cut_card hcut
      rw [List.length_cons]
      omega
    · have hn := ne.card_pos
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
      refine ⟨[(i, t i)], ?_, ?_⟩
      · have he : w i = 1 - t i := by simpa using h.full
        have ht := h.unit i (by simp)
        constructor <;> simp [gain, he, ht.1, ht.2]
      · rw [Finset.card_singleton, List.length_singleton]
        omega

theorem Base.all_weights (h : Base S t w) (ne : S.Nonempty) :
    ∃ L : Stack I, Realizes S t w L ∧ L.length ≤ 2 * S.card - 1 := by
  obtain ⟨L, hr, hn⟩ := h.realize
  have ht := Finset.card_pos.mpr (show (tight S t w).Nonempty from ⟨S,h.self ne⟩)
  exact ⟨L,hr,by omega⟩

end OrderedLayers.Split

