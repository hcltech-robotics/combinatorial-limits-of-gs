import OrderedLayers.StackRay

/-!
# Optimal uniform count and lower-dimensional color descriptions

Any complete stack needs one or more pieces per nontransparent label.
The upper bound depends only on the number of coordinates needed to
describe the colors by an affine map. This also applies to observations
of a constrained family of palettes.
-/

noncomputable section
namespace OrderedLayers.Ray
open Split

variable {I K J : Type} [DecidableEq I] (r : Ray I K) {S : Finset I} {a b : ℝ}

/-- The universal upper bound. The empty set is handled by the n+d bound
separately. The matching examples for every n>0 and d appear in Sharp. -/
theorem optimal_count [Fintype K] (ne : S.Nonempty) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) :
    ∃ L, r.StackAt S a b L ∧ paint r.color L = r.target S a b ∧
      L.length ≤ min (S.card + Fintype.card K) (2 * S.card - 1) := by
  rcases le_total (S.card + Fintype.card K) (2 * S.card - 1) with he|he
  · rw [min_eq_left he]
    exact r.split_channels S hab hp
  · rw [min_eq_right he]
    obtain ⟨L,h,_,hc,hn⟩ := r.split_weights ne hab hp
    exact ⟨L,h,hc,hn⟩

omit [DecidableEq I] in
theorem observe_affine (S : Finset I) (c : I → K → ℝ) (w : I → ℝ)
    (z : I → J → ℝ) (M : (J → ℝ) →ₗ[ℝ] (K → ℝ)) (u : K → ℝ)
    (hc : ∀ i ∈ S, c i = u + M (z i)) :
    observe c S w = W w S • u + M (observe z S w) := by
  unfold observe W
  rw [Finset.sum_smul,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hc i hi,smul_add,map_smul]

theorem feature_stack [Fintype J] (z : I → J → ℝ) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) :
    ∃ L, r.StackAt S a b L ∧ L.length ≤ S.card + Fintype.card J ∧
      ∀ (c : I → K → ℝ) (M : (J → ℝ) →ₗ[ℝ] (K → ℝ)) (u : K → ℝ),
      (∀ i ∈ S, c i = u + M (z i)) →
      paint c L = observe c S (r.weight S a b) := by
  have base := of_ray r S hab hp
  obtain ⟨v,L,hv,hr,he,hn⟩ := base.color_pieces z
  refine ⟨L,of_realizes hr,hn,?_⟩
  intro c M u hc
  have eq : observe z S v = observe z S (r.weight S a b) := (hr.painted z).symm.trans he
  have h : paint c L = observe c S v := hr.painted c
  rw [h,observe_affine _ _ _ z M u hc,observe_affine _ _ _ z M u hc,hv.full,base.full,eq]

theorem affine_split [Fintype J] (z : I → J → ℝ) (M : (J → ℝ) →ₗ[ℝ] (K → ℝ)) (u : K → ℝ)
    (hc : ∀ i ∈ S, r.color i = u + M (z i)) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) :
    ∃ L, r.StackAt S a b L ∧ paint r.color L = r.target S a b ∧
      L.length ≤ S.card + Fintype.card J := by
  obtain ⟨L,h,hn,he⟩ := r.feature_stack z hab hp
  exact ⟨L,h,(he _ M u hc).trans (r.target_vector S a b).symm,hn⟩

end OrderedLayers.Ray

