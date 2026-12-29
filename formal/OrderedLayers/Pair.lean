import OrderedLayers.Contrast

/-!
# A pair of equal profiles behind an arbitrary neutral prefix

The two extreme tones share their extinction profile. Every other label has
the midpoint color and an arbitrary profile. This exhibits an arbitrarily deep
failure of convexifying suffix colors after examining only a fixed prefix.
-/

noncomputable section
namespace OrderedLayers
open Tones

variable {I K : Type} [DecidableEq I]
variable {a b : ℝ}

theorem Ray.pair_zero (r : Ray I K) (s : I → ℝ) (z : List I) (i j : I) {S : Finset I}
    (hl : IsOrder S (z ++ [i,j])) (hz : ∀ x ∈ z, s x = 0) (hi : s i = 1) (hj : s j = -1)
    (he : r.density j = r.density i) (a b : ℝ) : r.signedTarget s S a b = 0 := by
  apply r.zero_target
  intro x
  have hz' : (z.map (fun k => r.density k x * s k)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    rw [hz k hk, mul_zero]
  unfold signedSource
  rw [← hl.2, List.sum_toFinset _ hl.1, List.map_append, List.sum_append, hz']
  simp [hi, hj, he]

theorem Ray.pair_and_neutrals [Fintype K] [Nonempty K] (r : Ray I K) (s : I → ℝ)
    (z : List I) (i j : I) {S : Finset I} (hl : IsOrder S (z ++ [i,j]))
    (hab : a ≤ b) (u v : K → ℝ) (hc : ∀ x k, r.color x k = u k + v k * s x)
    {D : ℝ} (hd : ∀ k, |v k| ≤ D) (hd' : ∃ k, |v k| = D)
    (hs : ∀ x, s x = 1 ∨ s x = -1 ∨ s x = 0)
    (hz : ∀ x ∈ z, s x = 0) (hi : s i = 1) (hj : s j = -1)
    (he : r.density j = r.density i) :
    r.optimalError S hab =
      D * prod (r.transAt a b) z * (1 - r.transAt a b i)^2 := by
  let t := r.transAt a b
  have hji : t j = t i := by simp [t, transAt, he]
  have hp : Peak t s (z ++ [i,j]) 1 (t i) := by
    refine ⟨⟨i, by simp, hi, rfl⟩, ?_⟩
    intro x hx hx'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · linarith [hz x hx]
    · exact le_rfl
    · linarith
  have hn : Peak t s (z ++ [i,j]) (-1) (t i) := by
    refine ⟨⟨j, by simp, hj, hji⟩, ?_⟩
    intro x hx hx'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · linarith [hz x hx]
    · linarith
    · exact hji.le
  have hQ : part t s 1 (z ++ [i,j]) = t i := by
    norm_num [part_append, flat_part t s hz, hi, hj]
  have hQ' : part t s (-1) (z ++ [i,j]) = t i := by
    norm_num [part_append, flat_part t s hz, hi, hj, hji]
  have hZ : part t s 0 (z ++ [i,j]) = prod t z := by
    norm_num [part_append, flat_part t s hz, hi, hj]
  have hy := r.pair_zero s z i j hl hz hi hj he a b
  have cond : 0 ≤ 1 - 2*t i + t i*t i := by nlinarith [sq_nonneg (1-t i)]
  rw [r.balanced s hl hab u v hc hd hd' hs hp hn hQ hQ' hy cond]
  change D * (part t s 0 (z ++ [i,j]) * (1-t i) * (1-2*t i+t i)) = D * prod t z * (1-t i)^2
  rw [hZ]
  ring

/-- The two particular orders placing all midpoint labels first average to
the volume color, coordinate by coordinate. This does not imply that any
single order achieves that color. -/
theorem Ray.prefix_midpoint (r : Ray I K) (s : I → ℝ)
    (z : List I) (i j : I) {S : Finset I} (hl : IsOrder S (z ++ [i,j]))
    (hab : a ≤ b) (u v : K → ℝ) (hc : ∀ x k, r.color x k = u k + v k * s x)
    (hz : ∀ x ∈ z, s x = 0) (hi : s i = 1) (hj : s j = -1)
    (he : r.density j = r.density i) (k : K) :
    ((r.layers hab).render (z ++ [i,j]) k + (r.layers hab).render (z ++ [j,i]) k) / 2 =
      r.target S a b k := by
  let t := r.transAt a b
  have hji : t j = t i := by simp [t, transAt, he]
  have hp : (z ++ [j,i]).Perm (z ++ [i,j]) := (List.Perm.swap i j []).append_left z
  have hy := r.pair_zero s z i j hl hz hi hj he a b
  rw [r.affine_layers s hab u v hc, r.affine_layers s hab u v hc, r.affine_volume s S a b u v hc,
    hy, r.trans_product hl, r.trans_product ((order_perm hl).mpr hp),
    bias_append, bias_append, flat_bias _ _ hz]
  have e : r.transAt a b j = r.transAt a b i := hji
  simp only [bias, hi, hj, e]
  ring

end OrderedLayers

