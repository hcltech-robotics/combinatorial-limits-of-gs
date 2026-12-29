import OrderedLayers.CellProof

/-!
# A two-leaf certificate for arbitrarily many labels

Two measured channels isolate two labels. The remaining labels can be
arbitrarily numerous and have arbitrary profiles. One comparison suffices
whenever the two possible front transmissions are both excluded.
-/

noncomputable section
namespace OrderedLayers
open Split
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
  {i j : I} {u v : K}

def Reads (c : I → K → ℝ) (u : K) (i : I) := ∀ k, c k u = if k = i then 1 else 0

omit [Fintype K] in
theorem Reads.exact {c : I → K → ℝ} (h : Reads c u i) (w : I → ℝ) :
    observe c Finset.univ w u = w i := by
  unfold Reads at h
  simp [observe,Finset.sum_apply,h,mul_ite]

namespace Problem
variable (p : Problem I K)

omit [Fintype K] in
theorem one_side (hu : ∀ k, p.t k ∈ Set.Icc (0:ℝ) 1) (h1 : Reads p.c u i) (h2 : Reads p.c v j)
    (hg : p.t i * p.high u * (1-p.t j) < p.low v * (1-p.t i)) :
    ¬(p.system {(i,j)}).feasible := by
  intro hf
  obtain ⟨w,hw,hd⟩ := (p.feasible_iff _).mp hf
  have a := (hw.2.2 u).2
  have b := (hw.2.2 v).1
  rw [h1.exact] at a
  rw [h2.exact] at b
  have hs : w j * (1-p.t i) ≤ p.t i * w i * (1-p.t j) :=
    hd (i,j) (by simp)
  have hs' := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (hu i).2)
  have hleft := hs'.trans hs
  exact hg.not_ge (hleft.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left a (hu i).1) (sub_nonneg.mpr (hu j).2)))

theorem two_leaves (hu : ∀ k, p.t k ∈ Set.Icc (0:ℝ) 1) (hne : i ≠ j)
    (h1 : Reads p.c u i) (h2 : Reads p.c v j)
    (hg : p.t i * p.high u * (1-p.t j) < p.low v * (1-p.t i))
    (hh : p.t j * p.high v * (1-p.t i) < p.low u * (1-p.t j)) :
    ∃ q r, p.checks ∅ (.fork i j (.leaf q) (.leaf r)) := by
  obtain ⟨q,hq⟩ := (p.system {(i,j)}).complete (fun k => sub_nonneg.mpr (hu k).2)
    (p.one_side hu h1 h2 hg)
  obtain ⟨r,hr⟩ := (p.system {(j,i)}).complete (fun k => sub_nonneg.mpr (hu k).2)
    (p.one_side hu h2 h1 hh)
  exact ⟨q,r,hne,hq,hr⟩

end Problem
namespace Ray

variable (r : Ray I K) {a b ε : ℝ}

omit [Fintype K] in
theorem sensor (h : Reads r.color u i) :
    r.target Finset.univ a b u = r.weight Finset.univ a b i := by
  rw [r.target_vector]
  exact h.exact _

omit [Fintype K] in
/-- The following lower bound uses only isolated transmissions. -/
theorem matching_pair_mass (hab : a ≤ b) (hne : i ≠ j) (he : r.density i = r.density j)
    (hp : ∀ k, 0 < depth (r.density k) a b) :
    let q := r.transAt a b i
    let z := T (r.transAt a b) (Finset.univ \ {i,j})
    z * (1-q^2) ≤ 2 * r.weight Finset.univ a b i := by
  have h := of_ray r Finset.univ hab (fun k _ => hp k)
  have hu : ({i,j}: Finset I) ⊆ Finset.univ := Finset.subset_univ _
  have hw := wdiff (r.weight Finset.univ a b) hu
  have ht := tdiff (r.transAt a b) hu
  have e : T (r.transAt a b) {i,j} = (r.transAt a b i)^2 := by
    simp [T,transAt,hne,he,pow_two]
  have f : W (r.weight Finset.univ a b) {i,j} = 2 * r.weight Finset.univ a b i := by
    simp [W,weight,hne,he,two_mul]
  rw [e] at ht
  rw [f,h.full,← ht] at hw
  dsimp only
  linarith only [hw,h.cap _ (show Finset.univ \ {i,j} ⊆ (Finset.univ:Finset I)
    from Finset.sdiff_subset)]

theorem two_leaf_bound (hab : a ≤ b) (hp : ∀ k, 0 < depth (r.density k) a b)
    (hne : i ≠ j) (he : r.density i = r.density j)
    (h1 : Reads r.color u i) (h2 : Reads r.color v j)
    (gap : ε < (1-r.transAt a b i)^2 * T (r.transAt a b) (Finset.univ \ {i,j}) / 2) :
    ∃ q s, (r.query a b ε).checks ∅ (.fork i j (.leaf q) (.leaf s)) := by
  have hi := (of_ray r Finset.univ hab (fun k _ => hp k)).unit i (Finset.mem_univ _)
  have hw := r.matching_pair_mass hab hne he hp
  dsimp only at hw
  have hgap : r.transAt a b i * (r.weight Finset.univ a b i + ε) <
      r.weight Finset.univ a b i - ε := by
    linarith only [mul_lt_mul_of_pos_left gap (by linarith [hi.1] : 0 < 1+r.transAt a b i),
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hi.2.le)]
  have et : r.transAt a b j = r.transAt a b i := by rw [transAt,transAt,he]
  have ew : r.weight Finset.univ a b j = r.weight Finset.univ a b i := by rw [weight,weight,he]
  apply Problem.two_leaves _ (r.trans_unit hab) hne h1 h2
  · simp only [query,r.sensor h1,r.sensor h2,ew,et]
    exact mul_lt_mul_of_pos_right hgap (sub_pos.mpr hi.2)
  · simp only [query,r.sensor h1,r.sensor h2,ew,et]
    exact mul_lt_mul_of_pos_right hgap (sub_pos.mpr hi.2)

end Ray
end OrderedLayers
