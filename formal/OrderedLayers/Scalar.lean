import OrderedLayers.Support

/-!
# One projected channel has a cheap upper bound on its best order error

Neighbours in the permutation graph differ by at most the unattenuated
swap gap. A path from below the target to above it crosses the target.
The two endpoints of the crossing cannot both be farther than half a gap.
-/

noncomputable section
namespace OrderedLayers
open Tones
variable {I K : Type}

theorem adjacent_change (t s : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (p l : List I) (i j : I) :
    |bias t s (p ++ i::j::l) - bias t s (p ++ j::i::l)| =
    prod t p * ((1 - t i)*(1 - t j)*|s i - s j|) := by
  rw [bias_append, bias_append, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg (prod_unit t ht p).1]
  have hx : bias t s (i::j::l) - bias t s (j::i::l) =
      (1 - t i)*(1 - t j)*(s i-s j) := by simp only [bias]; ring
  rw [hx, abs_mul, abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (ht i).2) (sub_nonneg.mpr (ht j).2))]

theorem path_crossing {l u : List I} (h : l.Perm u)
    (F : List I → ℝ) {x gap : ℝ} (hg : 0 ≤ gap)
    (start : F l ≤ x) (stop : x ≤ F u)
    (step : ∀ p t i j, (p ++ i::j::t).Perm l →
      |F (p ++ i::j::t) - F (p ++ j::i::t)| ≤ gap) :
    ∃ w, w.Perm l ∧ |F w - x| ≤ gap / 2 := by
  by_contra! no
  have path : ∀ {a b : List I}, a.Perm b →
      ∀ p, (p ++ a).Perm l → F (p ++ a) ≤ x → F (p ++ b) ≤ x := by
    intro a b perm
    induction perm with
    | nil => exact fun _ _ h => h
    | cons i _ ih =>
      intro p hp he
      simpa only [List.append_assoc, List.singleton_append] using
        ih (p ++ [i]) (by simpa using hp) (by simpa using he)
    | swap i j t =>
      intro p hp he
      have hp' : (p ++ i::j::t).Perm l :=
        ((List.Perm.swap i j t).symm.append_left p).trans hp
      have a1 := no _ hp
      have a2 := no _ hp'
      have st := (abs_le.mp (step p t j i hp)).1
      by_contra! hgt
      rw [abs_of_nonpos (sub_nonpos.mpr he)] at a1
      rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at a2
      linarith
    | trans ht _ ih1 ih2 =>
      intro p hp he
      exact ih2 p ((ht.symm.append_left p).trans hp) (ih1 p hp he)
  have hu : F u ≤ x := path h [] (List.Perm.refl _) start
  have hn := no u h.symm
  rw [hu.antisymm stop, sub_self, abs_zero] at hn
  linarith

/-- One score at a time. Different directions may need different orders. -/
theorem Ray.scalar_half_gap [DecidableEq I] (r : Ray I K) (S : Finset I) (s : I → ℝ)
    {a b gap : ℝ} (hab : a ≤ b) (hg : 0 ≤ gap)
    (hp : ∀ i ∈ S, ∀ j ∈ S,
      (1-r.transAt a b i)*(1-r.transAt a b j)*|s i - s j| ≤ gap) :
    ∃ w, IsOrder S w ∧
      |bias (r.transAt a b) s w - r.signedTarget s S a b| ≤ gap / 2 := by
  obtain ⟨l, hl, start⟩ := r.lower_order S s hab
  obtain ⟨u, hu, stop⟩ := r.upper_order S s hab
  have step : ∀ (p t : List I) (i j : I), (p ++ i::j::t).Perm l →
      |bias (r.transAt a b) s (p ++ i::j::t) - bias (r.transAt a b) s (p ++ j::i::t)| ≤ gap := by
    intro p t i j h
    have hi : i ∈ S := by rw [← hl.2]; exact List.mem_toFinset.mpr (h.subset (by simp))
    have hj : j ∈ S := by rw [← hl.2]; exact List.mem_toFinset.mpr (h.subset (by simp))
    rw [adjacent_change _ _ (r.trans_unit hab)]
    apply le_trans _ (hp i hi j hj)
    apply mul_le_of_le_one_left _ (prod_unit _ (r.trans_unit hab) p).2
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (r.trans_unit hab i).2)
      (sub_nonneg.mpr (r.trans_unit hab j).2)) (abs_nonneg _)
  obtain ⟨w, hw, h⟩ := path_crossing ((order_perm hu).mp hl)
    (bias (r.transAt a b) s) hg start stop step
  exact ⟨w, (order_perm hl).mpr hw, h⟩

end OrderedLayers

