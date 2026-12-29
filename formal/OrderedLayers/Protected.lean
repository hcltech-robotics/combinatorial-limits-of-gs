import OrderedLayers.Twice
import OrderedLayers.Features

/-!
# Sharp channel count with an arbitrary protected label

For each chosen r, the construction realizes the uniform count, keeps r
unsplit, and uses at most two pieces of any other label. Choice of a new r
can change the entire stack. The corresponding quantifier order matters.
-/

noncomputable section
namespace OrderedLayers
open Split
variable {I K J : Type} [DecidableEq I] {S : Finset I} {a b : ℝ}

namespace Split

theorem Base.capped_color [Fintype K] {t w : I → ℝ} (h : Base S t w) (c : I → K → ℝ)
    (i : I) (ne : S.Nonempty) :
    ∃ v L, Base S t v ∧ Realizes S t v L ∧ Capped i L ∧ paint c L = observe c S w ∧
      L.length ≤ min (S.card + Fintype.card K) (2*S.card - 1) := by
  obtain ⟨v,hv,hcol,hm⟩ := h.maximal c
  obtain ⟨L,hr,hc,hn⟩ := hv.capped_tight i
  have he := hv.dimension hm
  have ht := Finset.card_pos.mpr (show (tight S t v).Nonempty from ⟨S,hv.self ne⟩)
  exact ⟨v,L,hv,hr,hc,(hr.painted c).trans hcol,by omega⟩

end Split

namespace Ray
variable (r : Ray I K)

theorem capped_weights (i : I) (hi : i ∈ S) (hab : a ≤ b)
    (hp : ∀ j ∈ S, 0 < depth (r.density j) a b) :
    ∃ L, r.StackAt S a b L ∧ (∀ j ∈ S, gain j L = r.weight S a b j) ∧
      paint r.color L = r.target S a b ∧ L.length ≤ 2*S.card - 1 ∧
      (∀ j, freq j L ≤ 2) ∧ freq i L = 1 := by
  have h := of_ray r S hab hp
  obtain ⟨L,hr,hc⟩ := h.twice i
  have h1 := hc.short hr hi
  have h2 := freq_pos (show remain i L < 1 by rw [hr.labels i hi]; exact (h.unit i hi).2)
  have h3 := hc.2
  exact ⟨L,of_realizes hr,hr.weights,(hr.painted r.color).trans (r.target_vector S a b).symm,
    by omega,hc.1,by omega⟩

theorem optimal_twice [Fintype K] (i : I) (hi : i ∈ S) (hab : a ≤ b)
    (hp : ∀ j ∈ S, 0 < depth (r.density j) a b) :
    ∃ L, r.StackAt S a b L ∧ paint r.color L = r.target S a b ∧
      L.length ≤ min (S.card + Fintype.card K) (2*S.card - 1) ∧
      (∀ j, freq j L ≤ 2) ∧ freq i L = 1 := by
  have h := of_ray r S hab hp
  obtain ⟨_,L,_,hr,hc,he,hn⟩ := h.capped_color r.color i ⟨i,hi⟩
  have h2 := freq_pos (show remain i L < 1 by rw [hr.labels i hi]; exact (h.unit i hi).2)
  have h3 := hc.2
  exact ⟨L,of_realizes hr,he.trans (r.target_vector S a b).symm,hn,hc.1,by omega⟩

theorem features_twice [Fintype J] (z : I → J → ℝ) (i : I) (hi : i ∈ S)
    (hab : a ≤ b) (hp : ∀ j ∈ S, 0 < depth (r.density j) a b) :
    ∃ L, r.StackAt S a b L ∧ (∀ j, freq j L ≤ 2) ∧ freq i L = 1 ∧
      L.length ≤ min (S.card + Fintype.card J) (2*S.card - 1) ∧
      ∀ (c : I → K → ℝ) (M : (J → ℝ) →ₗ[ℝ] (K → ℝ)) (u : K → ℝ),
      (∀ j ∈ S, c j = u + M (z j)) →
      paint c L = observe c S (r.weight S a b) := by
  have h := of_ray r S hab hp
  obtain ⟨v,L,hv,hr,hc,he,hn⟩ := h.capped_color z i ⟨i,hi⟩
  have h2 := freq_pos (show remain i L < 1 by rw [hr.labels i hi]; exact (h.unit i hi).2)
  have h3 := hc.2
  refine ⟨L,of_realizes hr,hc.1,by omega,hn,?_⟩
  intro c M u hcol
  have eq : observe z S v = observe z S (r.weight S a b) := (hr.painted z).symm.trans he
  have hw : paint c L = observe c S v := hr.painted c
  rw [hw,observe_affine _ _ _ z M u hcol,observe_affine _ _ _ z M u hcol,hv.full,h.full,eq]

end Ray
end OrderedLayers
