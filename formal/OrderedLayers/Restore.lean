import OrderedLayers.Window

/-!
# Undo a merge without splitting an unrelated label

Both replaced slots retain their original transmissions. Hence even the
labels in the intervening stack retain their gains, not just their masses.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S : Finset I} {t w : I → ℝ}
  {i j r : I} {L A G C F R : Stack I} {p q : ℝ}

def Capped (r : I) (L : Stack I) := (∀ k, freq k L ≤ 2) ∧ freq r L ≤ 1

theorem Form.others {a b B x : ℝ} (h : Form i j a b p q B x F R)
    {k : I} (hi : k ≠ i) (hj : k ≠ j) : freq k F = 0 ∧ freq k R = 0 := by
  have hv : ∀ y ∈ F++R, k ≠ y.1 := by
    intro y hy e
    exact (h.valid y hy).1.elim (fun h => hi (e.trans h)) (fun h => hj (e.trans h))
  have he := no_freq hv
  rw [freq_append] at he
  omega

theorem Base.fill (h : Base S t w) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hm : Meet t w i j)
    (hl : Realizes (S.erase j) (groupT t i j) (groupW w i j)
      (splice A (slot i p) G (slot i q) C))
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (ha : freq i A = 0) (hg : freq i G = 0) (hc : freq i C = 0) :
    ∃ F R, Form i j (t i) (t j) p q (through G) (w i / through A) F R ∧
      (q = 1 → freq j F + freq j R ≤ 1) := by
  have hi' := Finset.mem_erase.mpr ⟨hne,hi⟩
  have hA : UnitPieces A := fun y hy => (hl.valid y (by simp [splice,hy])).2
  have hG : UnitPieces G := fun y hy => (hl.valid y (by simp [splice,hy])).2
  have ht := hA.pass.1
  obtain ⟨ra,ga⟩ := freq_zero ha
  obtain ⟨rg,gg⟩ := freq_zero hg
  obtain ⟨rc,gc⟩ := freq_zero hc
  have e := hl.labels i hi'
  simp only [splice,remain_append,ra,rg,rc,slot_rem,if_true,one_mul,mul_one,
    groupT,Function.update_self] at e
  have eq := hl.weights i hi'
  simp only [splice,gain_append,ga,gg,gc,slot_gain,slot_through,if_true,zero_add,mul_zero,
    add_zero,groupW,Function.update_self] at eq
  have hs := (h.share hi hj hm).divide ht
  have eq' : (w i + w j) / through A = joint (t i) (t j) p (through G) := by
    rw [← eq, mul_div_cancel_left₀ _ ht.ne',joint,← e]
    ring
  rw [eq'] at hs
  by_cases he : q = 1
  · subst q
    rw [mul_one] at e
    subst p
    simp only [joint,sub_self,mul_zero,add_zero] at hs
    obtain ⟨F,R,hf,hn⟩ := single_form (B := through G) hne (h.unit i hi) (h.unit j hj) hs
    exact ⟨F,R,hf,fun _ => hn⟩
  obtain ⟨F,R,hf⟩ := pair_form hne (h.unit i hi) (h.unit j hj) hp hq
    ⟨hG.pass.1.le,hG.pass.2⟩ e hs
  exact ⟨F,R,hf,fun e => (he e).elim⟩

theorem Base.restore (h : Base S t w) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hl : Realizes (S.erase j) (groupT t i j) (groupW w i j)
      (splice A (slot i p) G (slot i q) C))
    (ha : freq i A = 0) (hg : freq i G = 0) (hc : freq i C = 0)
    (hf : Form i j (t i) (t j) p q (through G) (w i / through A) F R) :
    Realizes S t w (clean (splice A F G R C)) := by
  have hA : UnitPieces A := fun y hy => (hl.valid y (by simp [splice,hy])).2
  have hv : ∀ y ∈ splice A F G R C, y.1 ∈ S ∧ y.2 ∈ Set.Ioc (0:ℝ) 1 := by
    intro y hy
    have old : y ∈ splice A (slot i p) G (slot i q) C → y.1 ∈ S ∧ y.2 ∈ Set.Ioc (0:ℝ) 1 :=
      fun hy => ⟨Finset.mem_of_mem_erase (hl.valid y hy).1,(hl.valid y hy).2.1,
        (hl.valid y hy).2.2.le⟩
    have new : y ∈ F ++ R → y.1 ∈ S ∧ y.2 ∈ Set.Ioc (0:ℝ) 1 := by
      intro hy
      obtain ⟨hy',hval⟩ := hf.valid y hy
      exact ⟨hy'.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj),hval⟩
    simp only [splice,List.mem_append] at hy old new
    rcases hy with h1|h1|h1|h1|h1
    · exact old (.inl h1)
    · exact new (.inl h1)
    · exact old (.inr (.inr (.inl h1)))
    · exact new (.inr h1)
    · exact old (.inr (.inr (.inr (.inr h1))))
  have hi' := Finset.mem_erase.mpr ⟨hne,hi⟩
  have ht : through (splice A F G R C) = T t S := by
    have he := (group_values t w hi' (Finset.notMem_erase j S)).1
    rw [Finset.insert_erase hj] at he
    rw [← he, ← hl.pass]
    simp only [splice,through_append,slot_through,hf.front,hf.back]
  have hz := hl.no_freq (Finset.notMem_erase j S)
  simp only [splice,freq_append] at hz
  obtain ⟨ra,ga⟩ := freq_zero ha
  obtain ⟨rg,gg⟩ := freq_zero hg
  obtain ⟨rc,gc⟩ := freq_zero hc
  have rwk : ∀ k ∈ S, k ≠ i → k ≠ j →
      remain k (splice A F G R C) = t k ∧ gain k (splice A F G R C) = w k := by
    intro k hk ki kj
    obtain ⟨z1,z2⟩ := hf.others ki kj
    obtain ⟨r1,g1⟩ := freq_zero z1
    obtain ⟨r2,g2⟩ := freq_zero z2
    have h' := Finset.mem_erase.mpr ⟨kj,hk⟩
    have r' := hl.labels k h'
    have g' := hl.weights k h'
    simp only [groupT,groupW,Function.update_of_ne ki,splice,remain_append,gain_append,
      slot_rem,slot_gain,slot_through,if_neg ki] at r' g'
    simp only [splice,remain_append,gain_append,r1,r2,g1,g2,hf.front,hf.back,r',g',and_self]
  have gains : ∀ k ∈ S.erase j, gain k (splice A F G R C) = w k := by
    intro k hk
    obtain ⟨kj,hk'⟩ := Finset.mem_erase.mp hk
    by_cases he : k = i
    · subst k
      simp only [splice,gain_append,hf.front,ga,gg,gc,mul_zero,add_zero,zero_add,
        ← mul_assoc p (through G),hf.gain_i,mul_div_cancel₀ _ hA.pass.1.ne']
    · exact (rwk k hk' he kj).2
  refine ⟨clean_valid hv, (clean_pass _).trans ht, ?_, ?_⟩
  · intro k hk
    rw [clean_rem]
    by_cases he : k = i
    · subst k
      simp only [splice,remain_append,ra,rg,rc,one_mul,mul_one,hf.rem_i]
    by_cases he' : k = j
    · subst k
      have h1 := (freq_zero (show freq j A = 0 by omega)).1
      have h2 := (freq_zero (show freq j G = 0 by omega)).1
      have h3 := (freq_zero (show freq j C = 0 by omega)).1
      simp only [splice,remain_append,h1,h2,h3,one_mul,mul_one,hf.rem_j]
    exact (rwk k hk he he').1
  · intro k hk
    rw [clean_gain]
    by_cases he : k = j
    · subst k
      have heq := sum_gain (L := splice A F G R C) (S := S) (fun y hy => (hv y hy).1)
      rw [ht,← h.full,W,← Finset.add_sum_erase S _ hj,← Finset.add_sum_erase S w hj,
        Finset.sum_congr rfl gains] at heq
      exact add_right_cancel heq
    exact gains k (Finset.mem_erase.mpr ⟨he,hk⟩)

end OrderedLayers.Split
