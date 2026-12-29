import OrderedLayers.Refutation

/-!
# A rational proof checker

Checking a supplied tree only requires arithmetic and comparisons on
rationals. This file implements no search and performs no ray tracing.
The correctness proof relates its Boolean answer to real feasibility.
-/

namespace OrderedLayers
open Problem

structure RationalProblem (I K : Type) where
  t : I → ℚ
  c : I → K → ℚ
  low : K → ℚ
  high : K → ℚ

namespace RationalProblem
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
  (p : RationalProblem I K)

noncomputable def real : Problem I K where
  t i := p.t i
  c i k := p.c i k
  low k := p.low k
  high k := p.high k

def total : ℚ := 1 - ∏ i, p.t i

def bias : Row I K → ℚ
  | .inl (none,true) => -p.total
  | .inl (none,false) => p.total
  | .inl (some k,true) => -p.high k
  | .inl (some k,false) => p.low k
  | .inr _ => 0

def column (D : Finset (I × I)) (i : I) : Row I K → ℚ
  | .inl (none,true) => 1
  | .inl (none,false) => -1
  | .inl (some k,true) => p.c i k
  | .inl (some k,false) => -p.c i k
  | .inr (u,v) => if (u,v) ∈ D then
        (if i = v then 1-p.t u else 0) - (if i = u then p.t u * (1-p.t v) else 0)
        else 0

def margin (D : Finset (I × I)) (q : Row I K → ℚ) : ℚ :=
  (∑ r, |q r| * p.bias r) +
    ∑ i, min 0 ((1-p.t i) * ∑ r, |q r| * p.column D i r)

def verify (D : Finset (I × I)) : Tree I K → Bool
  | .leaf q => decide (0 < p.margin D q)
  | .fork i j l r => decide (i ≠ j) && verify (insert (i,j) D) l && verify (insert (j,i) D) r

omit [Fintype K] in
theorem real_bias (D : Finset (I × I)) (r : Row I K) :
    (p.bias r : ℝ) = (p.real.system D).bias r := by
  rcases r with ⟨_|k,_|_⟩ | ⟨u,v⟩ <;>
    simp [bias,total,real,Problem.system,Problem.hi,Problem.lo,Split.T]

omit [Fintype K] in
theorem real_column (D : Finset (I × I)) (i : I) (r : Row I K) :
    (p.column D i r : ℝ) = (p.real.system D).column i r := by
  rcases r with ⟨_|k,_|_⟩ | ⟨u,v⟩ <;>
    simp [column,real,Problem.system,Problem.attr,apply_ite Rat.cast]

theorem real_margin (D : Finset (I × I)) (q : Row I K → ℚ) :
    (p.margin D q : ℝ) = (p.real.system D).margin (fun j => |(q j : ℝ)|) := by
  unfold margin Box.System.margin Box.dot
  push_cast
  simp only [p.real_bias D,p.real_column]
  rfl

theorem verify_iff (D : Finset (I × I)) (tree : Tree I K) :
    p.verify D tree = true ↔ p.real.checks D tree := by
  induction tree generalizing D with
  | leaf q =>
    rw [verify,decide_eq_true_eq,checks,Box.System.cert,← p.real_margin]
    exact_mod_cast Iff.rfl
  | fork i j l r il ir =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,il,ir,checks,and_assoc]

theorem rejection_iff (hu : ∀ i, p.t i ≤ 1) :
    (∃ tree, p.verify ∅ tree = true) ↔ ¬p.real.accepts := by
  have h : ∀ i, p.real.t i ≤ 1 := by
    intro i
    simp only [real]
    exact_mod_cast hu i
  simp only [p.verify_iff,p.real.reject_iff h]

end RationalProblem
end OrderedLayers
