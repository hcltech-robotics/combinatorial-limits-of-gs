import OrderedLayers.Weights

/-!
# A smaller, exact decision procedure for label contributions

For each subset only a Boolean is needed. Unlike the RGB problem, the error
of a fixed contribution stops changing as soon as that label is appended.
-/

noncomputable section
namespace OrderedLayers.Ray
open Tones
variable {I K : Type} [DecidableEq I] (r : Ray I K) (a b : ℝ)
variable {S : Finset I} {i : I} {l : List I}

def marginal (U : Finset I) (i : I) :=
  tr (r.total U) a b * (1 - r.transAt a b i)

theorem last_weight (hl : IsOrder S l) (hi : i ∉ S) :
    r.layerWeight a b (l ++ [i]) i = r.marginal a b S i := by
  have hn : i ∉ l := by simpa [← hl.2] using hi
  have hz := r.weight_absent hn a b
  unfold layerWeight at *
  rw [bias_append, hz, r.trans_product hl]
  simp [bias, marginal]

theorem earlier_weight {j : I} (h : j ≠ i) :
    r.layerWeight a b (l ++ [i]) j = r.layerWeight a b l j := by
  rw [layerWeight, bias_append]
  simp [bias, h, layerWeight]

def weightPass (w : I → ℝ) (e : ℝ) (S : Finset I) : Prop :=
  if S = ∅ then True else ∃ i : S,
    |r.marginal a b (S.erase i.val) i.val - w i.val| ≤ e ∧
    weightPass w e (S.erase i.val)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem i.property

theorem weightPass_iff (w : I → ℝ) (e : ℝ) (S : Finset I) :
    r.weightPass a b w e S ↔
    ∃ l, IsOrder S l ∧ ∀ i ∈ S, |r.layerWeight a b l i - w i| ≤ e := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [weightPass]
    split
    · subst S
      exact iff_of_true trivial ⟨[], ⟨by simp, by simp⟩, by simp⟩
    · rename_i ne
      constructor
      · rintro ⟨⟨i, hi⟩, hm, pass⟩
        obtain ⟨l, hl, hw⟩ := (ih _ (Finset.erase_ssubset hi)).mp pass
        have ho : IsOrder S (i :: l) := cons_iff.mpr ⟨hi, hl⟩
        refine ⟨l ++ [i], (order_perm ho).mpr List.perm_append_comm, ?_⟩
        intro j hj
        by_cases he : j = i
        · subst j
          rw [r.last_weight a b hl (Finset.notMem_erase _ _)]
          exact hm
        · rw [r.earlier_weight a b he]
          exact hw j (Finset.mem_erase.mpr ⟨he, hj⟩)
      · rintro ⟨l, hl, hw⟩
        have hn : l ≠ [] := by
          rintro rfl
          exact ne hl.2.symm
        let i := l.getLast hn
        let u := l.dropLast
        have he : u ++ [i] = l := List.dropLast_concat_getLast hn
        have ho : IsOrder S (i :: u) := by
          apply (order_perm hl).mpr
          rw [← he]
          exact (List.perm_append_comm (l₁ := u) (l₂ := [i])).symm
        obtain ⟨hi, hu⟩ := cons_iff.mp ho
        rw [← he] at hw
        refine ⟨⟨i, hi⟩, ?_, (ih _ (Finset.erase_ssubset hi)).mpr ⟨u, hu, ?_⟩⟩
        · have hc := hw i hi
          rw [r.last_weight a b hu (Finset.notMem_erase _ _)] at hc
          exact hc
        · intro j hj
          obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hj
          have hc := hw j hs
          rw [r.earlier_weight a b hne] at hc
          exact hc

end OrderedLayers.Ray

