import OrderedLayers.Probes
import OrderedLayers.Cubic

/-!
# Testing all possible first labels with different scalar directions

For each head choose a direction and one suffix sorted in increasing
projected color. This gives the least projection possible for that head.
Cell bounds on the integrated target suffice. Passing the test is only a
sufficient condition for exclusion. The midpoint examples show why.
-/

noncomputable section
namespace OrderedLayers
open Tones
variable {I K : Type}

namespace Tones

def sorted (s : I → ℝ) (l : List I) := l.Pairwise (fun i j => s i ≤ s j)

theorem move_min (t s : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (i : I) (p v : List I) (h : ∀ j ∈ p, s i ≤ s j) :
    bias t s (i::(p++v)) ≤ bias t s (p++i::v) := by
  induction p with
  | nil => simp
  | cons j p ih =>
    have he := ih (fun u hu => h u (by simp [hu]))
    have hp := mul_le_mul_of_nonneg_left he (ht j).1
    have hm := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (ht i).2) (sub_nonneg.mpr (ht j).2))
      (sub_nonneg.mpr (h j (by simp)))
    simp only [List.cons_append,bias] at hp ⊢
    linarith only [hp,hm]

theorem sorted_min (t s : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    {l u : List I} (hs : sorted s l) (perm : u.Perm l) :
    bias t s l ≤ bias t s u := by
  induction l generalizing u with
  | nil => simp [List.Perm.eq_nil perm]
  | cons i l ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    have hm : i ∈ u := perm.mem_iff.mpr (by simp)
    obtain ⟨p,v,rfl⟩ := List.append_of_mem hm
    have he : (p++v).Perm l := List.Perm.cons_inv (List.perm_middle.symm.trans perm)
    have hp : ∀ j ∈ p, s i ≤ s j := fun j hj =>
      hhead j (he.mem_iff.mp (List.mem_append.mpr (Or.inl hj)))
    refine le_trans ?_ (move_min t s ht i p v hp)
    rw [bias,bias]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih htail he) (ht i).1)

end Tones

namespace Ray
variable [Fintype K] (r : Ray I K) {a b h e : ℝ} {S : Finset I}

theorem project (hab : a ≤ b) (p : Probe K) (l : List I) :
    p.dot ((r.layers hab).render l) =
      bias (r.transAt a b) (fun j => p.dot (r.color j)) l := by
  induction l with
  | nil => simp [bias,Probe.dot]
  | cons i t ih =>
    rw [bias,← ih, Model.render_cons,Probe.dot,Probe.dot,Probe.dot,Finset.mul_sum,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [Model.over,layers,transAt]
    ring

variable [DecidableEq I]

def rejectsHead (S : Finset I) (a b : ℝ) (v : K → ℝ) (radius : ℝ) (i : I) :=
  ∃ (p : Probe K) (l : List I), IsOrder (S.erase i) l ∧
    sorted (fun j => p.dot (r.color j)) l ∧
    p.dot v + p.norm * radius <
      bias (r.transAt a b) (fun j => p.dot (r.color j)) (i::l)

theorem exclude_by_head (hab : a ≤ b) (ne : S.Nonempty) {v : K → ℝ} {r₀ : ℝ}
    (hv : Close (r.target S a b) v r₀)
    (exclude : ∀ i ∈ S, r.rejectsHead S a b v (e+r₀) i) :
    ¬ Feasible (r.layers hab) S (r.target S a b) e := by
  rintro ⟨l,hl,hcl⟩
  cases l with
  | nil => exact ne.ne_empty hl.2.symm
  | cons i u =>
    obtain ⟨hi,hu⟩ := cons_iff.mp hl
    obtain ⟨p,l,ho,hs,hbad⟩ := exclude i hi
    have hp := p.close (hcl.trans hv) 0
    simp only [Probe.readout,mul_zero,zero_add,r.project] at hp
    have he := sorted_min (r.transAt a b) _ (r.trans_unit hab) hs ((order_perm ho).mp hu)
    have hlo := mul_le_mul_of_nonneg_left he (r.trans_unit hab i).1
    have ht := (abs_le.mp hp).2
    rw [bias] at ht hbad
    linarith

theorem exclude_by_cells (hab : a ≤ b) (ne : S.Nonempty) (P : Cut (r.total S) h a b)
    (exclude : ∀ i ∈ S, r.rejectsHead S a b (r.center S P)
      (e + h/8 * (1-tr (r.total S) a b)) i) :
    ¬ Feasible (r.layers hab) S (r.target S a b) e :=
  r.exclude_by_head hab ne (r.center_bound S P) exclude

end Ray
end OrderedLayers

