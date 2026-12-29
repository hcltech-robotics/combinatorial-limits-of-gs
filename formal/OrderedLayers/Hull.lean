import OrderedLayers.Support
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# Global convexification loses every single-order obstruction

A physically integrated foreground lies in the convex hull of the exact
calibrated order colors. Carathéodory reduces the blend to d+1 colors.
This is an existence result on one ray.
-/

noncomputable section
namespace OrderedLayers.Ray
variable {I K : Type} [DecidableEq I] [Fintype K] {a b : ℝ}

def outputs (r : Ray I K) (S : Finset I) (hab : a ≤ b) : Finset (K → ℝ) :=
  row (r.layers hab).over 0 S

theorem output_iff (r : Ray I K) (S : Finset I) (hab : a ≤ b) (x : K → ℝ) :
    x ∈ r.outputs S hab ↔ ∃ l, IsOrder S l ∧ (r.layers hab).render l = x :=
  row_iff _ _ _ _

theorem in_hull (r : Ray I K) (S : Finset I) (hab : a ≤ b) :
    r.target S a b ∈ convexHull ℝ (r.outputs S hab : Set (K → ℝ)) := by
  by_contra he
  obtain ⟨φ, u, hφ, ht⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (r.outputs S hab).finite_toSet.isClosed_convexHull he
  obtain ⟨l, hl, h⟩ := r.upper_order S (fun i => φ (r.color i)) hab
  have ho : (r.layers hab).render l ∈ r.outputs S hab :=
    (r.output_iff S hab _).mpr ⟨l, hl, rfl⟩
  have hm := hφ ((r.layers hab).render l) (subset_convexHull ℝ _ ho)
  rw [r.layers_projection] at hm
  rw [r.target_vector, map_sum] at ht
  simp only [map_smul, smul_eq_mul] at ht
  rw [r.weighted] at h
  exact (lt_irrefl u) (ht.trans_le (h.trans hm.le))

theorem small_blend (r : Ray I K) (S : Finset I) (hab : a ≤ b) :
    ∃ T : Finset (K → ℝ), T.card ≤ Fintype.card K + 1 ∧
      (∀ x ∈ T, ∃ l, IsOrder S l ∧ (r.layers hab).render l = x) ∧
      ∃ w : (K → ℝ) → ℝ, (∀ x ∈ T, 0 ≤ w x) ∧
        (∑ x ∈ T, w x) = 1 ∧ (∑ x ∈ T, w x • x) = r.target S a b := by
  have ht := r.in_hull S hab
  let T := Caratheodory.minCardFinsetOfMemConvexHull ht
  have hi := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull ht
  have hc := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Fintype.card_coe, Module.finrank_pi] at hc
  refine ⟨T, hc, ?_, ?_⟩
  · intro x hx
    exact (r.output_iff S hab x).mp (Caratheodory.minCardFinsetOfMemConvexHull_subseteq ht hx)
  · have h : r.target S a b ∈ convexHull ℝ (T : Set (K → ℝ)) :=
      Caratheodory.mem_minCardFinsetOfMemConvexHull ht
    rw [Finset.convexHull_eq] at h
    obtain ⟨w, hw, hw1, hw2⟩ := h
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hw2
    exact ⟨w, hw, hw1, hw2⟩

theorem rgb_four (r : Ray I (Fin 3)) (S : Finset I) (hab : a ≤ b) :
    ∃ T : Finset (Fin 3 → ℝ), T.card ≤ 4 ∧
      (∀ x ∈ T, ∃ l, IsOrder S l ∧ (r.layers hab).render l = x) ∧
      ∃ w : (Fin 3 → ℝ) → ℝ, (∀ x ∈ T, 0 ≤ w x) ∧
        (∑ x ∈ T, w x) = 1 ∧ (∑ x ∈ T, w x • x) = r.target S a b := by
  simpa using r.small_blend S hab

end OrderedLayers.Ray

