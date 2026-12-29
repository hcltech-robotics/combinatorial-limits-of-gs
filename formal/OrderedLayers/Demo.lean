import OrderedLayers.Checker

/-!
# Two equal half-opacity profiles, red and blue

The foreground target is (3/8, 3/8) on the two active color channels.
At maximum error 1/10, the admissible range is [11/40, 19/40] for each.
The green channel is identically zero. Each leaf uses three nonzero
dual multipliers. Its strictly positive lower bound is 3/40.
-/

namespace OrderedLayers.Demo
open Problem

def instanceRB : RationalProblem (Fin 2) (Fin 2) where
  t _ := 1/2
  c i k := if k = i then 1 else 0
  low _ := 11/40
  high _ := 19/40

def row (i j : Fin 2) : Row (Fin 2) (Fin 2) → ℚ
  | .inl (some k,true) => if k = i then 1 else 0
  | .inl (some k,false) => if k = j then 2 else 0
  | .inl (none,_) => 0
  | .inr p => if p = (i,j) then 4 else 0

def proofRB : Tree (Fin 2) (Fin 2) :=
  .fork 0 1 (.leaf (row 0 1)) (.leaf (row 1 0))

set_option maxHeartbeats 1000000 in
theorem verified : instanceRB.verify ∅ proofRB = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem margin_left : instanceRB.margin {(0,1)} (row 0 1) = 3/40 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem margin_right : instanceRB.margin {(1,0)} (row 1 0) = 3/40 := by decide +kernel

def boundary : RationalProblem (Fin 2) (Fin 2) :=
  { instanceRB with low := fun _ => 1/4, high := fun _ => 1/2 }

set_option maxHeartbeats 1000000 in
theorem zero_margin : boundary.verify ∅ proofRB = false := by decide +kernel

theorem excluded : ¬instanceRB.real.accepts :=
  (instanceRB.rejection_iff (by intro i; norm_num [instanceRB])).mp ⟨proofRB,verified⟩

end OrderedLayers.Demo
