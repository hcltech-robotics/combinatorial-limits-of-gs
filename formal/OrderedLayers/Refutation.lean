import OrderedLayers.System

/-!
# Finite rejection proofs

A branch fixes only the relative order of two labels. A rational linear
certificate can prune the whole branch. Soundness and completeness do
not assert that a short proof is always available.
-/

noncomputable section
namespace OrderedLayers
open Split
namespace Problem

inductive Tree (I K : Type) where
  | leaf (multipliers : Row I K → ℚ)
  | fork (i j : I) (left right : Tree I K)

variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
variable (p : Problem I K) {D : Finset (I × I)}

def checks (D : Finset (I × I)) : Tree I K → Prop
  | .leaf q => (p.system D).cert q
  | .fork i j l r => i ≠ j ∧ checks (insert (i,j) D) l ∧ checks (insert (j,i) D) r

omit [Fintype I] [Fintype K] in
theorem direct_insert (D : Finset (I × I)) (i j : I) (w : I → ℝ) :
    p.Direct (insert (i,j) D) w ↔ before p.t w i j ∧ p.Direct D w := by
  simp [Direct]

omit [Fintype K] [DecidableEq I] in
theorem accepts_iff : p.accepts ↔ ∃ w, p.Fits w ∧ Apart Finset.univ Finset.univ p.t w := by
  unfold accepts Fits Packed
  simp only [Finset.mem_univ,forall_true_left]
  exact exists_congr fun _ => by tauto

theorem sound (proof : Tree I K) (h : p.checks D proof) :
    ∀ w, p.Fits w → p.Direct D w → Apart Finset.univ Finset.univ p.t w → False := by
  induction proof generalizing D with
  | leaf q =>
    intro w hf hd _
    exact (p.system D).sound (q := q) h ((p.feasible_iff D).mpr ⟨w,hf,hd⟩)
  | fork i j l r il ir =>
    rw [checks] at h
    intro w hf hd ha
    rcases ha i (Finset.mem_univ _) (Finset.mem_univ _) j (Finset.mem_univ _)
      (Finset.mem_univ _) h.1 with he|he
    · exact il h.2.1 w hf ((p.direct_insert D i j w).mpr ⟨he,hd⟩) ha
    · exact ir h.2.2 w hf ((p.direct_insert D j i w).mpr ⟨he,hd⟩) ha

theorem finish (hu : ∀ i, p.t i ≤ 1) (R : Finset (I × I))
    (hne : ∀ e ∈ R, e.1 ≠ e.2)
    (h : ∀ w, p.Fits w → p.Direct D w →
      (∀ e ∈ R, before p.t w e.1 e.2 ∨ before p.t w e.2 e.1) → False) :
    ∃ proof, p.checks D proof := by
  induction R using Finset.induction_on generalizing D with
  | empty =>
    have bad : ¬(p.system D).feasible := by
      intro hf
      obtain ⟨w,hw,hd⟩ := (p.feasible_iff D).mp hf
      exact h w hw hd (by simp)
    obtain ⟨q,hq⟩ := (p.system D).complete (fun i => sub_nonneg.mpr (hu i)) bad
    exact ⟨.leaf q,hq⟩
  | @insert e R _ ih =>
    obtain ⟨i,j⟩ := e
    have he : i ≠ j := hne _ (Finset.mem_insert_self _ _)
    have hn : ∀ e ∈ R, e.1 ≠ e.2 := fun e h => hne e (Finset.mem_insert_of_mem h)
    have l : ∃ proof, p.checks (insert (i,j) D) proof := by
      apply ih hn
      intro w hf hd hr
      obtain ⟨hi,hd'⟩ := (p.direct_insert D i j w).mp hd
      apply h w hf hd'
      intro e he
      rcases Finset.mem_insert.mp he with rfl|he'
      · exact Or.inl hi
      · exact hr e he'
    have r : ∃ proof, p.checks (insert (j,i) D) proof := by
      apply ih hn
      intro w hf hd hr
      obtain ⟨hj,hd'⟩ := (p.direct_insert D j i w).mp hd
      apply h w hf hd'
      intro e he
      rcases Finset.mem_insert.mp he with rfl|he'
      · exact Or.inr hj
      · exact hr e he'
    obtain ⟨lp,hl⟩ := l
    obtain ⟨rp,hr⟩ := r
    exact ⟨.fork i j lp rp,he,hl,hr⟩

theorem reject_iff (hu : ∀ i, p.t i ≤ 1) :
    (∃ proof, p.checks ∅ proof) ↔ ¬p.accepts := by
  rw [p.accepts_iff]
  constructor
  · rintro ⟨proof,hp⟩ ⟨w,hf,ha⟩
    exact p.sound proof hp w hf (by simp [Direct]) ha
  · intro bad
    let R := (Finset.univ : Finset (I × I)).filter fun e => e.1 ≠ e.2
    apply p.finish hu R (fun e h => (Finset.mem_filter.mp h).2)
    intro w hf _ hh
    refine bad ⟨w,hf,?_⟩
    intro i _ _ j _ _ he
    exact hh (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

end Problem
namespace Ray
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K] (r : Ray I K) {a b : ℝ}

def query (a b ε : ℝ) : Problem I K where
  t := r.transAt a b
  c := r.color
  low k := r.target Finset.univ a b k - ε
  high k := r.target Finset.univ a b k + ε

omit [Fintype K] in
theorem query_iff (hab : a ≤ b) (hp : ∀ i, 0 < depth (r.density i) a b) (ε : ℝ) :
    (r.query a b ε).accepts ↔ Feasible (r.layers hab) Finset.univ (r.target Finset.univ a b) ε := by
  rw [r.feasible_iff_packed hab (fun i _ => hp i)]
  unfold Problem.accepts query Close
  apply exists_congr
  intro w
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  dsimp only
  rw [abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Every order fails at closed tolerance ε if and only if some finite
tree of pair decisions has a rational contradiction at every leaf. -/
theorem refutation_iff (hab : a ≤ b) (hp : ∀ i, 0 < depth (r.density i) a b) (ε : ℝ) :
    (∃ proof, (r.query a b ε).checks ∅ proof) ↔
      ∀ l, IsOrder Finset.univ l → ¬Close ((r.layers hab).render l)
        (r.target Finset.univ a b) ε := by
  have hu := (of_ray r Finset.univ hab (fun i _ => hp i)).unit
  rw [Problem.reject_iff _ (fun i => (hu i (Finset.mem_univ i)).2.le),r.query_iff hab hp]
  simp [Feasible]

end Ray
end OrderedLayers
