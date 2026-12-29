import OrderedLayers.Fiber

/-!
# Exact ordered representation on a finite ray

Fix a source color for each label and its isolated optical depth. The
split stack is allowed to rearrange those depths along this one ray.
Neither depths on other rays nor the depth locations here are prescribed.
-/

noncomputable section
namespace OrderedLayers
open Split
variable {I K : Type} [DecidableEq I]

namespace Split

def massOf (i : I) (L : Stack I) : ℝ :=
  (L.map fun p => if i = p.1 then -Real.log p.2 else 0).sum

theorem remain_pos (i : I) (L : Stack I) (hp : ∀ p ∈ L, 0 < p.2) :
    0 < remain i L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    rw [remain_cons]
    refine mul_pos ?_ (ih (fun p h => hp p (by simp [h])))
    split
    · exact hp (j,q) (by simp)
    · exact one_pos

theorem mass_log (i : I) (L : Stack I) (hp : ∀ p ∈ L, 0 < p.2) :
    massOf i L = -Real.log (remain i L) := by
  induction L with
  | nil => simp [massOf]
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    have hp' : ∀ p ∈ L, 0 < p.2 := fun p h => hp _ (by simp [h])
    have hq : 0 < q := hp (j,q) (by simp)
    have hr := remain_pos i L hp'
    change (if i = j then -Real.log q else 0) + massOf i L = _
    rw [remain_cons, ih hp']
    by_cases he : i = j
    · rw [if_pos he, if_pos he, Real.log_mul hq.ne' hr.ne', neg_add]
    · rw [if_neg he, if_neg he, one_mul, zero_add]

end Split

namespace Ray

structure StackAt (r : Ray I K) (S : Finset I) (a b : ℝ) (L : Stack I) : Prop where
  valid : ∀ p ∈ L, p.1 ∈ S ∧ 0 < p.2 ∧ p.2 < 1
  pass : through L = tr (r.total S) a b
  labels : ∀ i ∈ S, remain i L = r.transAt a b i

variable {S : Finset I} {a b : ℝ} {L : Stack I} {r : Ray I K}

theorem StackAt.preserves (h : r.StackAt S a b L) (i : I) (hi : i ∈ S) :
    massOf i L = depth (r.density i) a b := by
  rw [mass_log i L (fun p hp => (h.valid p hp).2.1), h.labels i hi,
    transAt, tr, Real.log_exp, neg_neg]

theorem of_realizes {w : I → ℝ} (h : Realizes S (r.transAt a b) w L) :
    r.StackAt S a b L := by
  refine ⟨h.valid, ?_, h.labels⟩
  rw [h.pass, tr, r.total_depth, ← Finset.sum_neg_distrib, Real.exp_sum]
  rfl

/-- Preserve all individual contributions using at most 2n-1 pieces. -/
theorem split_weights (r : Ray I K) (ne : S.Nonempty) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) :
    ∃ L, r.StackAt S a b L ∧ (∀ i ∈ S, gain i L = r.weight S a b i) ∧
      paint r.color L = r.target S a b ∧ L.length ≤ 2 * S.card - 1 := by
  obtain ⟨L,hr,hn⟩ := (of_ray r S hab hp).all_weights ne
  exact ⟨L,of_realizes hr,hr.weights,(hr.painted r.color).trans (r.target_vector S a b).symm,hn⟩

/-- Preserve the observed channels with at most n+d ordered pieces. -/
theorem split_channels [Fintype K] (r : Ray I K) (S : Finset I) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) :
    ∃ L, r.StackAt S a b L ∧ paint r.color L = r.target S a b ∧
      L.length ≤ S.card + Fintype.card K := by
  obtain ⟨_,L,_,hr,hc,hn⟩ := (of_ray r S hab hp).color_pieces r.color
  exact ⟨L,of_realizes hr,hc.trans (r.target_vector S a b).symm,hn⟩

theorem split_rgb (r : Ray I (Fin 3)) (S : Finset I) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) :
    ∃ L, r.StackAt S a b L ∧ paint r.color L = r.target S a b ∧
      L.length ≤ S.card + 3 := by
  simpa only [Fintype.card_fin] using r.split_channels S hab hp

end Ray
end OrderedLayers

