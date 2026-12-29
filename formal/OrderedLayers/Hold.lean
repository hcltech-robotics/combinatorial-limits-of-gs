import OrderedLayers.Packing
import OrderedLayers.Window

/-!
# Which Gaussian labels may be kept whole?

For prescribed gains satisfying the capacity inequalities, pairwise
disjoint interiors are necessary and sufficient on precisely the subset
one wants to keep whole. The complementary labels may be split freely.
The constructive bound on total pieces survives this constraint.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S U P : Finset I} {t w : I → ℝ}
  {i j : I} {L R : Stack I}

def Held (P : Finset I) (L : Stack I) := ∀ i ∈ P, freq i L ≤ 1

def Plan (S P : Finset I) (t w : I → ℝ) :=
  ∃ L, Realizes S t w L ∧ Held P L ∧ L.length + (tight S t w).card ≤ 2*S.card

omit [DecidableEq I] in
theorem Apart.restrict (h : Apart S P t w) (hs : U ⊆ S) : Apart U P t w :=
  fun i hi pi j hj pj ne => h i (hs hi) pi j (hs hj) pj ne

omit [DecidableEq I] in
theorem before_scale {q : ℝ} (hq : 0 < q) :
    before t (fun k => w k / q) i j ↔ before t w i j := by
  simp only [before,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right hq]

theorem Apart.after (h : Apart S P t w) (hq : 0 < T t U) :
    Apart (S \ U) P t (Split.after t w U) := by
  intro i hi pi j hj pj ne
  have hh := h i (Finset.mem_sdiff.mp hi).1 pi j (Finset.mem_sdiff.mp hj).1 pj ne
  unfold Split.after
  rwa [before_scale hq,before_scale hq]

theorem Apart.rest {q : ℝ} (h : Apart S P t w) (hq : 0 < q) (hn : i ∉ P) :
    Apart S P (restT t i q) (restW w i q) := by
  intro k hk pk j hj pj ne
  have hh := h k hk pk j hj pj ne
  have a : i ≠ k := fun e => hn (e.symm ▸ pk)
  have b : i ≠ j := fun e => hn (e.symm ▸ pj)
  rw [← before_scale hq,← before_scale (i := j) hq] at hh
  simpa only [before,restT,restW,if_neg a,if_neg b,div_one,sub_zero] using hh

theorem Held.append (hl : Realizes U t w L) (hr : Realizes (S \ U) t (after t w U) R)
    (hL : Held P L) (hR : Held P R) : Held P (L++R) := by
  intro k hk
  rw [freq_append]
  by_cases he : k ∈ U
  · rw [hr.no_freq (by simp [he]),add_zero]
    exact hL k hk
  rw [hl.no_freq he,zero_add]
  exact hR k hk

theorem Base.free_label (h : Base S t w) (ha : Apart S P t w) (hc : ¬ HasCut S t w)
    (hs : 1 < S.card) : ∃ i ∈ S, i ∉ P := by
  by_contra! all
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi,mx⟩ := S.exists_max_image (top t w) ne
  have proper : ({i} : Finset I) ⊂ S := by
    refine ⟨Finset.singleton_subset_iff.mpr hi,?_⟩
    intro he
    have he' := Finset.card_le_card he
    rw [Finset.card_singleton] at he'
    omega
  have lt : top t w i < 1 := by
    rw [top,div_lt_one (sub_pos.mpr (h.unit i hi).2)]
    simpa using h.slack hc proper (Finset.singleton_nonempty _)
  have e := (h.bottom_le hi).trans (mul_le_of_le_one_left (h.top_pos hi).le (h.unit i hi).2.le)
  have he := ha.pack h.unit (Finset.Subset.refl _) (show S ⊆ P from fun _ hk => all _ hk)
    e (fun _ hk => h.top_pos hk) (fun _ hk => h.bottom_le hk) mx
  linarith only [he,h.full,lt]

theorem Base.protect (h : Base S t w) (ha : Apart S P t w) : Plan S P t w := by
  induction S using Finset.strongInductionOn generalizing t w with
  | _ S ih =>
    have split : ∀ {u v : I → ℝ}, Base S u v → HasCut S u v → Apart S P u v → Plan S P u v := by
      intro u v hb hc he
      obtain ⟨U, hu, hs⟩ := hc
      have ne := (mem_tight.mp hu).2.1
      obtain ⟨L,hl,cl,nl⟩ := ih U hs (hb.left hu) (he.restrict hs.1)
      obtain ⟨R,hr,cr,nr⟩ := ih (S \ U) (Finset.sdiff_ssubset hs.1 ne) (hb.right hu)
        (he.after (hb.tpos hs.1))
      refine ⟨L++R,Realizes.combine hb hs.1 hl hr,Held.append hl hr cl cr,?_⟩
      rw [List.length_append]
      have he' := Finset.card_sdiff_add_card_eq_card hs.1
      have ht := hb.tight_count hu
      omega
    by_cases hc : HasCut S t w
    · exact split h hc ha
    have hk := no_cut_card hc
    by_cases hs : 1 < S.card
    · obtain ⟨i,hi,hn⟩ := h.free_label ha hc hs
      obtain ⟨q,hq,hq',hb,hcut⟩ := h.peel hc hs hi
      have hq0 := (h.unit i hi).1.trans hq
      obtain ⟨L,hr,cr,nr⟩ := split hb hcut (ha.rest hq0 hn)
      refine ⟨(i,q) :: L, Realizes.prepend hi hq0 hq' hr, ?_, ?_⟩
      · intro k kP
        have he : k ≠ i := fun e => hn (e ▸ kP)
        simpa only [freq_cons,if_neg he,add_zero] using cr k kP
      · have h2 := hb.cut_card hcut
        rw [List.length_cons]
        omega
    obtain ⟨L,hr,nr⟩ := h.realize
    refine ⟨L,hr,?_,nr⟩
    intro k _
    have e : freq k L ≤ L.length := by
      simpa [freq] using List.count_le_length (a := k) (l := L.map Prod.fst)
    rcases S.eq_empty_or_nonempty with rfl|ne
    · rw [Finset.card_empty] at nr
      omega
    have he := Finset.card_pos.mpr (show (tight S t w).Nonempty from ⟨S,h.self ne⟩)
    omega

theorem Base.apart (h : Base S t w) (hr : Realizes S t w L) (hc : Held P L) :
    Apart S P t w := by
  have hp : UnitPieces L := fun p h => (hr.valid p h).2
  have he : ∀ i ∈ S, i ∈ P → freq i L = 1 := by
    intro k hk kP
    have h1 := freq_pos (show remain k L < 1 by rw [hr.labels k hk]; exact (h.unit k hk).2)
    exact le_antisymm (hc k kP) h1
  intro i hi ip j hj jp ne
  have hh := separated hp ne (he i hi ip) (he j hj jp)
  simpa only [before,hr.weights i hi,hr.weights j hj,hr.labels i hi,hr.labels j hj] using hh

theorem Base.protect_iff (h : Base S t w) :
    (∃ L, Realizes S t w L ∧ Held P L) ↔ Apart S P t w :=
  ⟨fun ⟨_,hr,hc⟩ => h.apart hr hc, fun ha => by
    obtain ⟨L,hr,hc,_⟩ := h.protect ha
    exact ⟨L,hr,hc⟩⟩

end OrderedLayers.Split
