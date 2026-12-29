import OrderedLayers.Form

/-!
# Locating, replacing and cleaning two slots in an optical stack

A missing second occurrence is represented by a vacant slot of
transmission one. The clean operation removes all such placeholders.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S : Finset I} {t w : I → ℝ} {L : Stack I} {i : I}

def clean : Stack I → Stack I
  | [] => []
  | (i,q)::L => if q = 1 then clean L else (i,q)::clean L

omit [DecidableEq I] in
theorem clean_valid (h : ∀ y ∈ L, y.1 ∈ S ∧ y.2 ∈ Set.Ioc (0:ℝ) 1) :
    ∀ y ∈ clean L, y.1 ∈ S ∧ 0 < y.2 ∧ y.2 < 1 := by
  induction L with
  | nil => simp [clean]
  | cons y L ih =>
    obtain ⟨j,q⟩ := y
    have ht := ih (fun p hp => h _ (by simp [hp]))
    rw [clean]
    split
    · exact ht
    · rename_i he
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hl
      · obtain ⟨hj,hp,hq⟩ := h (j,q) (by simp)
        exact ⟨hj,hp,lt_of_le_of_ne hq he⟩
      · exact ht _ hl

omit [DecidableEq I] in
@[simp] theorem clean_pass (L : Stack I) : through (clean L) = through L := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨j,q⟩ := y
    by_cases he : q = 1 <;> simp [clean,he,ih]

@[simp] theorem clean_rem (i : I) (L : Stack I) : remain i (clean L) = remain i L := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨j,q⟩ := y
    by_cases he : q = 1 <;> simp [clean,he,ih]

@[simp] theorem clean_gain (i : I) (L : Stack I) : gain i (clean L) = gain i L := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨j,q⟩ := y
    by_cases he : q = 1 <;> simp [clean,gain,he,ih]

theorem clean_freq (i : I) (L : Stack I) : freq i (clean L) ≤ freq i L := by
  induction L with
  | nil => exact le_rfl
  | cons y L ih =>
    obtain ⟨j,q⟩ := y
    rw [clean]
    split <;> simp only [freq_cons] <;> omega

theorem no_freq (h : ∀ y ∈ L, i ≠ y.1) : freq i L = 0 := by
  by_contra he
  obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.pos_of_ne_zero
    (show (L.map Prod.fst).count i ≠ 0 from he)))
  exact h p hp e.symm

theorem Realizes.no_freq (h : Realizes S t w L) (hi : i ∉ S) : freq i L = 0 :=
  Split.no_freq fun p hp e => hi (e.symm ▸ (h.valid p hp).1)

omit [DecidableEq I] in
theorem UnitPieces.pass (h : UnitPieces L) : through L ∈ Set.Ioc (0:ℝ) 1 := by
  induction L with
  | nil => exact ⟨one_pos,le_rfl⟩
  | cons y L ih =>
    obtain ⟨j,q⟩ := y
    have hq : 0 < q ∧ q < 1 := h (j,q) (by simp)
    obtain ⟨hp,hu⟩ := ih (tail_unit h)
    exact ⟨mul_pos hq.1 hp,mul_le_one₀ hq.2.le hp.le hu⟩

def slot (i : I) (p : ℝ) : Stack I := if p = 1 then [] else [(i,p)]
def splice (A F G R C : Stack I) := A ++ (F ++ (G ++ (R ++ C)))

omit [DecidableEq I] in
@[simp] theorem slot_through (i : I) (p : ℝ) : through (slot i p) = p := by
  by_cases h : p = 1 <;> simp [slot,h]

@[simp] theorem slot_rem (i j : I) (q : ℝ) :
    remain i (slot j q) = if i = j then q else 1 := by
  by_cases h : q = 1 <;> simp [slot,h]

@[simp] theorem slot_gain (i j : I) (q : ℝ) :
    gain i (slot j q) = if i = j then 1-q else 0 := by
  by_cases h : q = 1 <;> simp [slot,h,gain]

@[simp] theorem slot_freq (i j : I) (q : ℝ) :
    freq i (slot j q) = if i = j ∧ q ≠ 1 then 1 else 0 := by
  by_cases h : q = 1 <;> simp [slot,h]

theorem first_slot (h : 0 < freq i L) :
    ∃ A p D, L = A ++ (i,p)::D ∧ freq i A = 0 := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
    obtain ⟨j,q⟩ := y
    by_cases he : i = j
    · subst j
      exact ⟨[],q,L,rfl,rfl⟩
    rw [freq_cons,if_neg he,add_zero] at h
    obtain ⟨A,p,D,rfl,ha⟩ := ih h
    exact ⟨(j,q)::A,p,D,rfl,by simp [he,ha]⟩

theorem locate (hu : UnitPieces L) (hp : 0 < freq i L) (hc : freq i L ≤ 2) :
    ∃ A G C p q, L = splice A (slot i p) G (slot i q) C ∧
      p ∈ Set.Ioc (0:ℝ) 1 ∧ q ∈ Set.Ioc (0:ℝ) 1 ∧
      freq i A = 0 ∧ freq i G = 0 ∧ freq i C = 0 ∧ (freq i L ≤ 1 → q = 1) := by
  obtain ⟨A,p,D,rfl,ha⟩ := first_slot hp
  have hu' : 0 < p ∧ p < 1 := hu (i,p) (by simp)
  simp only [freq_append,ha,freq_cons,if_true,zero_add] at hc
  by_cases hz : freq i D = 0
  · exact ⟨A,[],D,p,1,by simp [splice,slot,hu'.2.ne],⟨hu'.1,hu'.2.le⟩,
      ⟨one_pos,le_rfl⟩,ha,rfl,hz,fun _ => rfl⟩
  obtain ⟨G,q,C,rfl,hg⟩ := first_slot (Nat.pos_of_ne_zero hz)
  have hq : 0 < q ∧ q < 1 := hu (i,q) (by simp)
  simp only [freq_append,hg,freq_cons,if_true,zero_add] at hc
  refine ⟨A,G,C,p,q,by simp [splice,slot,hu'.2.ne,hq.2.ne],
    ⟨hu'.1,hu'.2.le⟩,⟨hq.1,hq.2.le⟩,ha,hg,by omega,?_⟩
  simp only [freq_append,ha,hg,freq_cons,if_true,zero_add]
  omega

end OrderedLayers.Split
