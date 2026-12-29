import OrderedLayers.WeightDP

/-!
# Min-sum and minimax paths on the subset lattice

Keep one real number per subset. These exact minima measure errors in
the full vector of label contributions. Colors can hide such errors.
-/

noncomputable section
namespace OrderedLayers.Ray
variable {I K : Type} [DecidableEq I] (r : Ray I K) (a b : ℝ) (w : I → ℝ)

omit [DecidableEq I] in
theorem attached {S : Finset I} (hn : S ≠ ∅) : S.attach.Nonempty := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  exact ⟨⟨i,hi⟩,Finset.mem_attach _ _⟩

def path (join : ℝ → ℝ → ℝ) (S : Finset I) : ℝ :=
  if h : S = ∅ then 0 else S.attach.inf' (attached h) fun i =>
    join (path join (S.erase i.val)) |r.marginal a b (S.erase i.val) i.val - w i.val|
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem i.property

theorem minimax_iff (e : ℝ) (S : Finset I) :
    r.path a b w max S ≤ e ↔ 0 ≤ e ∧ r.weightPass a b w e S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [path,weightPass]
    split
    · simp
    · rename_i hn
      rw [Finset.inf'_le_iff]
      constructor
      · rintro ⟨⟨i,hi⟩,_,he⟩
        obtain ⟨hprev,hstep⟩ := max_le_iff.mp he
        obtain ⟨hp,hpass⟩ := (ih _ (Finset.erase_ssubset hi)).mp hprev
        exact ⟨hp,⟨i,hi⟩,hstep,hpass⟩
      · rintro ⟨hp,⟨i,hi⟩,hstep,hpass⟩
        exact ⟨⟨i,hi⟩,Finset.mem_attach _ _,max_le
          ((ih _ (Finset.erase_ssubset hi)).mpr ⟨hp,hpass⟩) hstep⟩

theorem path_max (e : ℝ) (S : Finset I) :
    r.path a b w max S ≤ e ↔ 0 ≤ e ∧
      ∃ l, IsOrder S l ∧ ∀ i ∈ S, |r.layerWeight a b l i - w i| ≤ e := by
  rw [r.minimax_iff, r.weightPass_iff]

theorem sum_last {S : Finset I} {i : I} {l : List I}
    (hi : i ∈ S) (hl : IsOrder (S.erase i) l) :
    ∑ j ∈ S, |r.layerWeight a b (l++[i]) j - w j| =
      (∑ j ∈ S.erase i, |r.layerWeight a b l j - w j|) +
        |r.marginal a b (S.erase i) i - w i| := by
  rw [← Finset.sum_erase_add _ _ hi, r.last_weight a b hl (Finset.notMem_erase _ _)]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [r.earlier_weight a b (Finset.mem_erase.mp hj).1]

theorem path_sum (e : ℝ) (S : Finset I) :
    r.path a b w (· + ·) S ≤ e ↔
      ∃ l, IsOrder S l ∧ ∑ i ∈ S, |r.layerWeight a b l i - w i| ≤ e := by
  induction S using Finset.strongInductionOn generalizing e with
  | _ S ih =>
    rw [path]
    split
    · subst S
      constructor
      · intro he
        exact ⟨[],⟨by simp,by simp⟩,by simpa using he⟩
      · rintro ⟨_,_,he⟩
        simpa using he
    · rename_i hn
      rw [Finset.inf'_le_iff]
      constructor
      · rintro ⟨⟨i,hi⟩,_,he⟩
        obtain ⟨l,hl,hprev⟩ := (ih _ (Finset.erase_ssubset hi) _).mp (le_sub_iff_add_le.mpr he)
        have ho : IsOrder S (i::l) := cons_iff.mpr ⟨hi,hl⟩
        refine ⟨l++[i], (order_perm ho).mpr List.perm_append_comm,?_⟩
        rw [r.sum_last a b w hi hl]
        exact le_sub_iff_add_le.mp hprev
      · rintro ⟨l,hl,he⟩
        have hne : l ≠ [] := by rintro rfl; exact hn hl.2.symm
        let i := l.getLast hne
        let u := l.dropLast
        have eq : u ++ [i] = l := List.dropLast_concat_getLast hne
        have ho : IsOrder S (i::u) := by
          apply (order_perm hl).mpr
          rw [← eq]
          exact (List.perm_append_comm (l₁ := u) (l₂ := [i])).symm
        obtain ⟨hi,hu⟩ := cons_iff.mp ho
        rw [← eq,r.sum_last a b w hi hu] at he
        exact ⟨⟨i,hi⟩,Finset.mem_attach _ _,le_sub_iff_add_le.mp
          ((ih _ (Finset.erase_ssubset hi) _).mpr ⟨u,hu,le_sub_iff_add_le.mpr he⟩)⟩

end OrderedLayers.Ray

