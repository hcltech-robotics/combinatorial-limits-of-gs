import OrderedLayers.Restore

/-!
# The two-piece cap with a specified unsplit label

The induction either leaves the distinguished label outside the merge or
puts it in the second position and protects the merged label recursively.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S U : Finset I} {t w : I → ℝ}
  {i j r : I} {L R : Stack I}

theorem Base.expand (h : Base S t w) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hr : i ≠ r) (hm : Meet t w i j)
    (hl : Realizes (S.erase j) (groupT t i j) (groupW w i j) L)
    (hc : Capped (if j = r then i else r) L) :
    ∃ D, Realizes S t w D ∧ Capped r D := by
  have hunit : UnitPieces L := fun y hy => (hl.valid y hy).2
  have hp := freq_pos (show remain i L < 1 by
    have hi' := Finset.mem_erase.mpr ⟨hne,hi⟩
    rw [hl.labels i hi']
    exact ((h.merge hi hj hne).unit i hi').2)
  obtain ⟨A,G,C,p,q,rfl,hp',hq,ha,hg,hc',h1⟩ := locate hunit hp (hc.1 i)
  obtain ⟨F,R,hf,hj'⟩ := h.fill hi hj hne hm hl hp' hq ha hg hc'
  refine ⟨_,h.restore hi hj hne hl ha hg hc' hf,?_⟩
  have hz := hl.no_freq (Finset.notMem_erase j S)
  simp only [splice,freq_append] at hz
  have other : ∀ k, k ≠ i → k ≠ j → freq k (splice A F G R C) ≤
      freq k (splice A (slot i p) G (slot i q) C) := by
    intro k ki kj
    obtain ⟨f,g⟩ := hf.others ki kj
    simp only [splice,freq_append,f,g]
    omega
  constructor
  · intro k
    refine (clean_freq k _).trans ?_
    by_cases ki : k = i
    · subst k
      have h' := hf.cnt_i
      simp only [splice,freq_append,ha,hg,hc',zero_add,add_zero]
      exact h'
    by_cases kj : k = j
    · subst k
      have h' := hf.cnt_j
      simp only [splice,freq_append]
      omega
    exact (other k ki kj).trans (hc.1 k)
  · refine (clean_freq r _).trans ?_
    have h' := hc.2
    by_cases he : j = r
    · subst r
      rw [if_pos rfl] at h'
      have e := hj' (h1 h')
      simp only [splice,freq_append]
      omega
    rw [if_neg he] at h'
    exact (other r hr.symm (Ne.symm he)).trans h'

theorem Base.twice (h : Base S t w) (r : I) : ∃ L, Realizes S t w L ∧ Capped r L := by
  induction S using Finset.strongInductionOn generalizing t w r with
  | _ S ih =>
    by_cases hc : 1 < S.card
    · obtain ⟨i,hi,j,hj,hne,hr,hm⟩ := h.meet_away hc r
      obtain ⟨L,hl,hcap⟩ := ih _ (Finset.erase_ssubset hj) (h.merge hi hj hne)
        (if j = r then i else r)
      exact h.expand hi hj hne hr hm hl hcap
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨[],⟨by simp,by simp,by simp,by simp⟩,by simp [Capped]⟩
    obtain ⟨L,hl,hn⟩ := h.all_weights ne
    have e (k : I) : freq k L ≤ L.length := by
      simpa [freq] using List.count_le_length (a := k) (l := L.map Prod.fst)
    exact ⟨L,hl,fun k => by have := e k; omega,by have := e r; omega⟩

theorem Capped.combine (hl : Realizes U t w L)
    (hr : Realizes (S \ U) t (after t w U) R)
    (hL : Capped r L) (hR : Capped r R) : Capped r (L++R) := by
  have hz (k : I) : freq k L = 0 ∨ freq k R = 0 := by
    by_cases hk : k ∈ U
    · exact Or.inr (hr.no_freq (by simp [hk]))
    exact Or.inl (hl.no_freq hk)
  constructor
  · intro k
    rw [freq_append]
    rcases hz k with e|e
    · rw [e,zero_add]; exact hR.1 k
    · rw [e,add_zero]; exact hL.1 k
  · rw [freq_append]
    rcases hz r with e|e
    · rw [e,zero_add]; exact hR.2
    · rw [e,add_zero]; exact hL.2

theorem Capped.short (hl : Realizes S t w L) (hr : r ∈ S) (h : Capped r L) :
    L.length + 1 ≤ 2*S.card := by
  have he := sum_freq (S := S) (L := L) (fun p hp => (hl.valid p hp).1)
  rw [← Finset.add_sum_erase S _ hr] at he
  have hs := Finset.sum_le_sum (s := S.erase r) (fun k _ => h.1 k)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hr] at hs
  have hz := Finset.card_pos.mpr (show S.Nonempty from ⟨r,hr⟩)
  have hone := h.2
  omega

theorem Base.capped_tight (h : Base S t w) (r : I) :
    ∃ L, Realizes S t w L ∧ Capped r L ∧ L.length + (tight S t w).card ≤ 2*S.card := by
  induction S using Finset.strongInductionOn generalizing t w with
  | _ S ih =>
    by_cases hc : HasCut S t w
    · obtain ⟨U,hu,hs⟩ := hc
      have ne := (mem_tight.mp hu).2.1
      obtain ⟨L,hl,cl,nl⟩ := ih U hs (h.left hu)
      obtain ⟨R,hr,cr,nr⟩ := ih (S \ U) (Finset.sdiff_ssubset hs.1 ne) (h.right hu)
      refine ⟨L++R,Realizes.combine h hs.1 hl hr,Capped.combine hl hr cl cr,?_⟩
      rw [List.length_append]
      have he := Finset.card_sdiff_add_card_eq_card hs.1
      have ht := h.tight_count hu
      omega
    have hk := no_cut_card hc
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨[],⟨by simp,by simp,by simp,by simp⟩,by simp [Capped],by simp [tight]⟩
    by_cases hr : r ∈ S
    · obtain ⟨L,hl,cl⟩ := h.twice r
      have hn := cl.short hl hr
      exact ⟨L,hl,cl,by omega⟩
    obtain ⟨L,hl,cl⟩ := h.twice i
    have hn := cl.short hl hi
    exact ⟨L,hl,⟨cl.1,by rw [hl.no_freq hr]; omega⟩,by omega⟩

end OrderedLayers.Split
