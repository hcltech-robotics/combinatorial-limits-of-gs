import OrderedLayers.Hold
import OrderedLayers.Unsplit

/-!
# A quadratic-size disjunctive linear test for every ordering

There is one gain variable per label. The total and color constraints
are linear. Each pair must place its two transmission intervals in one
of the two possible orders. This criterion is exact for fixed real inputs,
with simultaneous channel constraints and closed tolerances. The number
of constraints is not a running-time bound.
-/

noncomputable section
namespace OrderedLayers
open Split
variable {I K : Type} [DecidableEq I] {S U P : Finset I}
  {t w : I → ℝ} {L : Stack I} {r : Ray I K} {a b ε : ℝ}

namespace Split

theorem subset_gain (hu : UnitPieces L) (U : Finset I) :
    W (fun k => gain k L) U ≤ 1-T (fun k => remain k L) U := by
  induction L with
  | nil => simp [gain,W,T]
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    have hq : 0 < q ∧ q < 1 := hu (j,q) (by simp)
    have he := ih (tail_unit hu)
    have ht := mul_le_mul_of_nonneg_left he hq.1.le
    have hn : 0 ≤ W (fun k => gain k L) U :=
      Finset.sum_nonneg fun k _ => (gain_bounds (tail_unit hu) k).1
    simp only [W,T,gain,remain_cons,Finset.sum_add_distrib,Finset.prod_mul_distrib,
      Finset.sum_ite_eq',Finset.prod_ite_eq',← Finset.mul_sum]
    by_cases hj : j ∈ U
    · rw [if_pos hj,if_pos hj]
      unfold W T at ht
      linarith
    rw [if_neg hj,if_neg hj,zero_add,one_mul]
    exact (mul_le_of_le_one_left hn hq.2.le).trans he

theorem Realizes.base (hl : Realizes S t w L) (hu : ∀ i ∈ S, 0 < t i ∧ t i < 1) :
    Base S t w := by
  refine ⟨hu,?_,?_⟩
  · intro U hs
    have he := subset_gain (L := L) (fun y hy => (hl.valid y hy).2) U
    unfold W T at he
    rw [Finset.sum_congr rfl (fun i hi => hl.weights i (hs hi)),
      Finset.prod_congr rfl (fun i hi => hl.labels i (hs hi))] at he
    exact he
  · unfold W
    rw [← Finset.sum_congr rfl hl.weights,sum_gain (fun y hy => (hl.valid y hy).1),hl.pass]

theorem Realizes.packed (hl : Realizes S t w L) (hu : ∀ i ∈ S, 0 < t i ∧ t i < 1)
    (hc : Held S L) : Packed S t w := by
  have hb := hl.base hu
  refine ⟨?_,hb.full,hb.apart hl hc⟩
  intro i hi
  have h := gain_bounds (L := L) (fun y hy => (hl.valid y hy).2) i
  rwa [hl.weights i hi,hl.labels i hi] at h

theorem Held.short (hl : ∀ y ∈ L, y.1 ∈ S) (h : Held S L) : L.length ≤ S.card := by
  rw [← sum_freq hl]
  simpa using Finset.sum_le_sum h

theorem Packed.realize (h : Packed S t w) (hu : ∀ i ∈ S, 0 < t i ∧ t i < 1) :
    ∃ L, Realizes S t w L ∧ L.length ≤ S.card := by
  obtain ⟨L,hl,hc,_⟩ := (h.base hu).protect h.2.2
  exact ⟨L,hl,hc.short (fun y hy => (hl.valid y hy).1)⟩

end Split
namespace Ray

theorem StackAt.as_realization (h : r.StackAt S a b L) :
    Realizes S (r.transAt a b) (fun i => gain i L) L := by
  refine ⟨h.valid,?_,h.labels,fun _ _ => rfl⟩
  rw [h.pass,tr,r.total_depth,← Finset.sum_neg_distrib,Real.exp_sum]
  rfl

/-- Complete simultaneous-channel criterion with no layer-order variable.
The alpha of each label is one minus its isolated transmission.
The display background cancels because every candidate has the same pass. -/
theorem feasible_iff_packed (r : Ray I K) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) (ε : ℝ) :
    Feasible (r.layers hab) S (r.target S a b) ε ↔
      ∃ w, Packed S (r.transAt a b) w ∧ Close (observe r.color S w) (r.target S a b) ε := by
  have hu := (of_ray r S hab hp).unit
  have ht := fun i hi => (hu i hi).2
  rw [← r.within_unsplit hab ht]
  constructor
  · rintro ⟨L,hl,hn,hc⟩
    have h := hl.as_realization
    have hd := (hl.unsplit hab ht hn).1.1
    refine ⟨_,h.packed hu (fun i _ => List.nodup_iff_count_le_one.mp hd i),?_⟩
    rwa [← show paint r.color L = observe r.color S (fun i => gain i L) from h.painted _]
  · rintro ⟨w,hw,hc⟩
    obtain ⟨L,hl,hn⟩ := hw.realize hu
    exact ⟨L,of_realizes hl,hn,by rw [hl.painted]; exact hc⟩

theorem all_fail_iff (r : Ray I K) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) (ε : ℝ) :
    (∀ l, IsOrder S l → ¬ Close ((r.layers hab).render l) (r.target S a b) ε) ↔
      ¬ ∃ w, Packed S (r.transAt a b) w ∧ Close (observe r.color S w) (r.target S a b) ε := by
  rw [← r.feasible_iff_packed hab hp]
  simp [Feasible]

/-- Exact prescribed-gain test for a specified subset of protected labels. -/
theorem whole_subset_iff (r : Ray I K) (P : Finset I) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) :
    (∃ L, r.StackAt S a b L ∧ (∀ i ∈ S, gain i L = r.weight S a b i) ∧ Held P L) ↔
      Apart S P (r.transAt a b) (r.weight S a b) := by
  rw [← (of_ray r S hab hp).protect_iff]
  constructor
  · rintro ⟨L,hl,hw,hc⟩
    exact ⟨L,⟨hl.valid,hl.as_realization.pass,hl.labels,hw⟩,hc⟩
  · rintro ⟨L,hl,hc⟩
    exact ⟨L,of_realizes hl,hl.weights,hc⟩

/-- At a specified output tolerance, the weights can move. All capacity
inequalities must be retained for a proper subset of protected labels. -/
theorem whole_color_iff (r : Ray I K) (P : Finset I) (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) (ε : ℝ) :
    (∃ L, r.StackAt S a b L ∧ Held P L ∧ Close (paint r.color L) (r.target S a b) ε) ↔
      ∃ w, Base S (r.transAt a b) w ∧ Apart S P (r.transAt a b) w ∧
        Close (observe r.color S w) (r.target S a b) ε := by
  constructor
  · rintro ⟨L,hl,hc,he⟩
    have h := hl.as_realization
    have hb := h.base (of_ray r S hab hp).unit
    exact ⟨_,hb,hb.apart h hc,by rw [h.painted] at he; exact he⟩
  · rintro ⟨w,hb,ha,he⟩
    obtain ⟨L,hl,hc,_⟩ := hb.protect ha
    exact ⟨L,of_realizes hl,hc,by rw [hl.painted]; exact he⟩

end Ray
end OrderedLayers
