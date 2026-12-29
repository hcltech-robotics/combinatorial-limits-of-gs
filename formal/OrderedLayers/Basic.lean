import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Ordered layers, finite states and exact reachability

A label is used exactly once. Different labels may carry identical data.
Each element of K is a measured coordinate. All coordinates use one common order.
In an RGB ray K can be Fin 3. Alpha may depend on the coordinate, so the
finite results also apply to one order shared across a finite collection of rays.
-/

namespace OrderedLayers

variable {I K B : Type}

section Orders
variable [DecidableEq I]

def IsOrder (S : Finset I) (l : List I) : Prop := l.Nodup ∧ l.toFinset = S

theorem IsOrder.length_eq {S : Finset I} {l : List I} (h : IsOrder S l) :
    l.length = S.card := by
  rw [← h.2, List.toFinset_card_of_nodup h.1]

theorem cons_iff {S : Finset I} {i : I} {l : List I} :
    IsOrder S (i :: l) ↔ i ∈ S ∧ IsOrder (S.erase i) l := by
  constructor
  · rintro ⟨hn, rfl⟩
    obtain ⟨hm, ht⟩ := List.nodup_cons.mp hn
    exact ⟨by simp, ht, by rw [List.toFinset_cons, Finset.erase_insert (by simpa using hm)]⟩
  · rintro ⟨hi, hn, hS⟩
    exact ⟨List.nodup_cons.mpr ⟨by simp [← List.mem_toFinset, hS], hn⟩,
      by rw [List.toFinset_cons, hS, Finset.insert_erase hi]⟩

section DP

variable [DecidableEq B] (f : I → B → B) (z : B)

/-- Defining recurrence of a subset table. For a bottom-up evaluation, retain
each row once and process the sets by increasing cardinality. -/
def row (S : Finset I) : Finset B :=
  if S = ∅ then {z} else
    S.attach.biUnion fun i => (row (S.erase i.val)).image (f i.val)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem i.property

theorem row_iff (S : Finset I) (b : B) :
    b ∈ row f z S ↔ ∃ l, IsOrder S l ∧ l.foldr f z = b := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rw [row]
    split
    · subst S
      constructor
      · intro h
        exact ⟨[], ⟨by simp, by simp⟩, (Finset.mem_singleton.mp h).symm⟩
      · rintro ⟨l, hl, rfl⟩
        have he : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.length_eq)
        simp [he]
    · rename_i hne
      constructor
      · intro hb
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨l, hl, rfl⟩ := (ih _ (Finset.erase_ssubset i.property) _).mp hx
        exact ⟨i.val :: l, cons_iff.mpr ⟨i.property, hl⟩, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        cases l with
        | nil => exact (hne hl.2.symm).elim
        | cons i l =>
          obtain ⟨hi, ht⟩ := cons_iff.mp hl
          exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _,
            Finset.mem_image.mpr ⟨_, (ih _ (Finset.erase_ssubset hi) _).mpr
              ⟨l, ht, rfl⟩, rfl⟩⟩

theorem row_nonempty (S : Finset I) : (row f z S).Nonempty := by
  exact ⟨_, (row_iff f z S _).mpr ⟨S.toList, ⟨S.nodup_toList, S.toList_toFinset⟩, rfl⟩⟩

end DP
end Orders

structure Model (I K : Type) where
  a : I → K → ℝ
  c : I → K → ℝ
  ha : ∀ i k, a i k ∈ Set.Icc (0 : ℝ) 1
  hc : ∀ i k, c i k ∈ Set.Icc (0 : ℝ) 1

namespace Model

variable (m : Model I K)

def over (i : I) (v : K → ℝ) (k : K) := m.a i k * m.c i k + (1 - m.a i k) * v k

def render (l : List I) := l.foldr m.over 0

@[simp] theorem render_nil : m.render [] = 0 := rfl
@[simp] theorem render_cons (i : I) (l : List I) : m.render (i :: l) = m.over i (m.render l) := rfl

theorem over_unit (i : I) {v : K → ℝ} {k : K} (hv : v k ∈ Set.Icc (0 : ℝ) 1) :
    m.over i v k ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ha, hb⟩ := m.ha i k
  obtain ⟨hc, hd⟩ := m.hc i k
  unfold over
  exact ⟨add_nonneg (mul_nonneg ha hc) (mul_nonneg (sub_nonneg.mpr hb) hv.1),
    by nlinarith [mul_le_mul_of_nonneg_left hd ha,
      mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hb)]⟩

theorem render_unit (l : List I) (k : K) : m.render l k ∈ Set.Icc (0 : ℝ) 1 := by
  induction l with
  | nil => simp
  | cons i t ih => exact m.over_unit i ih

theorem over_dist (i : I) (v w : K → ℝ) (k : K) :
    |m.over i v k - m.over i w k| = (1 - m.a i k) * |v k - w k| := by
  unfold over
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (m.ha i k).2)]

end Model

/-- Coordinatewise closed tolerance. With finite RGB this is the maximum channel norm. -/
def Close (x y : K → ℝ) (r : ℝ) := ∀ k, |x k - y k| ≤ r

theorem Close.symm {x y : K → ℝ} {r : ℝ} (h : Close x y r) : Close y x r := by
  intro k
  rw [abs_sub_comm]
  exact h k

theorem Close.trans {x y z : K → ℝ} {r s : ℝ} (h : Close x y r) (g : Close y z s) :
    Close x z (r+s) := fun k => (abs_sub_le _ (y k) _).trans (add_le_add (h k) (g k))

theorem Close.mono {x y : K → ℝ} {r s : ℝ} (h : Close x y r) (hrs : r ≤ s) :
    Close x y s := fun k => (h k).trans hrs

def Feasible [DecidableEq I] (m : Model I K) (S : Finset I) (v : K → ℝ) (r : ℝ) :=
  ∃ l, IsOrder S l ∧ Close (m.render l) v r

end OrderedLayers

