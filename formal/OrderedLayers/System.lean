import OrderedLayers.Box
import OrderedLayers.Disjunction

/-!
# The linear system at a node of a rejection proof

D contains pairs already ordered. Each output has an arbitrary closed
interval, so target uncertainty can be included directly. All labels of
the finite type I participate. Use a subtype for a smaller active set.
-/

noncomputable section
namespace OrderedLayers
open Split

structure Problem (I K : Type) where
  t : I → ℝ
  c : I → K → ℝ
  low : K → ℝ
  high : K → ℝ

namespace Problem
variable {I K : Type} [DecidableEq I] [Fintype I]
variable (p : Problem I K)

abbrev Row (I K : Type) := ((Option K) × Bool) ⊕ (I × I)

def lo : Option K → ℝ
  | none => 1 - T p.t Finset.univ
  | some k => p.low k

def hi : Option K → ℝ
  | none => 1 - T p.t Finset.univ
  | some k => p.high k

def attr (i : I) : Option K → ℝ
  | none => 1
  | some k => p.c i k

def system (D : Finset (I × I)) : Box.System I (Row I K) where
  upper i := 1-p.t i
  bias
    | .inl (k,true) => -p.hi k
    | .inl (k,false) => p.lo k
    | .inr _ => 0
  column i
    | .inl (k,true) => p.attr i k
    | .inl (k,false) => -p.attr i k
    | .inr (u,v) => if (u,v) ∈ D then
        (if i = v then 1-p.t u else 0) - (if i = u then p.t u * (1-p.t v) else 0)
        else 0

def Fits (w : I → ℝ) :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1-p.t i) ∧ W w Finset.univ = 1-T p.t Finset.univ ∧
  (∀ k, p.low k ≤ observe p.c Finset.univ w k ∧ observe p.c Finset.univ w k ≤ p.high k)

def Direct (D : Finset (I × I)) (w : I → ℝ) := ∀ e ∈ D, before p.t w e.1 e.2

def accepts : Prop := ∃ w, Packed Finset.univ p.t w ∧
  (∀ k, p.low k ≤ observe p.c Finset.univ w k ∧ observe p.c Finset.univ w k ≤ p.high k)

variable (D : Finset (I × I)) (w : I → ℝ)

theorem eval_hi (k : Option K) :
    (p.system D).eval w (.inl (k,true)) = -p.hi k + ∑ i, w i * p.attr i k := by
  simp only [Box.System.eval,system,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem eval_lo (k : Option K) :
    (p.system D).eval w (.inl (k,false)) = p.lo k - ∑ i, w i * p.attr i k := by
  simp only [Box.System.eval,system,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem eval_pair (u v : I) :
    (p.system D).eval w (.inr (u,v)) ≤ 0 ↔ ((u,v) ∈ D → before p.t w u v) := by
  by_cases h : (u,v) ∈ D
  · simp only [Box.System.eval,system,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,zero_add,sub_nonpos,before,h,true_implies]
    ring_nf
  · simp [Box.System.eval,system,Finset.sum_apply,h]

theorem system_iff :
    w ∈ Set.Icc 0 (p.system D).upper ∧ (p.system D).eval w ≤ 0 ↔ p.Fits w ∧ p.Direct D w := by
  have ht (k : K) : ∑ i, w i * p.attr i (some k) = observe p.c Finset.univ w k := by
    simp [observe,attr,Finset.sum_apply]
  have he : ∑ i, w i * p.attr i none = W w Finset.univ := by simp [W,attr]
  constructor
  · rintro ⟨⟨h0,h1⟩,h⟩
    have hl (k : Option K) : p.lo k ≤ ∑ i, w i * p.attr i k := by
      have h' := h (.inl (k,false))
      rwa [Pi.zero_apply,eval_lo,sub_nonpos] at h'
    have hh (k : Option K) : ∑ i, w i * p.attr i k ≤ p.hi k := by
      have h' := h (.inl (k,true))
      rw [Pi.zero_apply,eval_hi] at h'
      linarith
    refine ⟨⟨fun i => ⟨h0 i,h1 i⟩,?_,?_⟩,?_⟩
    · rw [← he]
      exact le_antisymm (hh none) (hl none)
    · intro k
      rw [← ht]
      exact ⟨hl (some k),hh (some k)⟩
    · rintro ⟨u,v⟩ huv
      exact (p.eval_pair D w u v).mp (h _) huv
  · rintro ⟨⟨hb,hm,hk⟩,hd⟩
    have pair (k : Option K) : p.lo k ≤ ∑ i, w i * p.attr i k ∧
        ∑ i, w i * p.attr i k ≤ p.hi k := by
      cases k with
      | none => rw [he,hm]; exact ⟨le_rfl,le_rfl⟩
      | some k => rw [ht]; exact hk k
    refine ⟨⟨fun i => (hb i).1,fun i => (hb i).2⟩,?_⟩
    rintro (⟨k,_|_⟩|⟨u,v⟩)
    · rw [Pi.zero_apply,eval_lo,sub_nonpos]
      exact (pair k).1
    · rw [Pi.zero_apply,eval_hi]
      linarith only [(pair k).2]
    · exact (p.eval_pair D w u v).mpr (hd (u,v))

theorem feasible_iff : (p.system D).feasible ↔ ∃ v, p.Fits v ∧ p.Direct D v := by
  unfold Box.System.feasible
  exact exists_congr fun v => p.system_iff D v

end Problem
end OrderedLayers
