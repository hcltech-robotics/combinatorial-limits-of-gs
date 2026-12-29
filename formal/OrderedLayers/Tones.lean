import OrderedLayers.Basic

/-!
# Three collinear tones

Signed scores are +1, 0 and -1. The neutral tone is the midpoint of the
two extremes. Transmittances are arbitrary and may all differ. The two
branches are classified by the first NONNEUTRAL label.
-/

noncomputable section
namespace OrderedLayers.Tones

variable {I : Type} (t s : I → ℝ)

def prod (l : List I) := (l.map t).prod

def part (v : ℝ) (l : List I) := prod (fun i => if s i = v then t i else 1) l

def bias : List I → ℝ
  | [] => 0
  | i :: l => (1 - t i) * s i + t i * bias l

@[simp] theorem prod_nil : prod t [] = 1 := rfl
@[simp] theorem prod_cons (i : I) (l : List I) : prod t (i::l) = t i * prod t l := rfl
theorem prod_append (l u : List I) : prod t (l ++ u) = prod t l * prod t u := by
  simp [prod]
theorem prod_perm {l u : List I} (h : l.Perm u) : prod t l = prod t u := (h.map t).prod_eq

@[simp] theorem part_nil (v : ℝ) : part t s v [] = 1 := rfl
@[simp] theorem part_cons (v : ℝ) (i : I) (l : List I) :
    part t s v (i :: l) = (if s i = v then t i else 1) * part t s v l := rfl
theorem part_append (v : ℝ) (l u : List I) :
    part t s v (l ++ u) = part t s v l * part t s v u := prod_append _ _ _
theorem part_perm (v : ℝ) {l u : List I} (h : l.Perm u) :
    part t s v l = part t s v u := prod_perm _ h

theorem prod_unit (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (l : List I) :
    prod t l ∈ Set.Icc (0:ℝ) 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    exact ⟨mul_nonneg (ht i).1 ih.1, (mul_le_of_le_one_right (ht i).1 ih.2).trans (ht i).2⟩

theorem part_unit (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (v : ℝ) (l : List I) :
    part t s v l ∈ Set.Icc (0:ℝ) 1 := by
  apply prod_unit
  intro i
  split
  · exact ht i
  · simp

theorem bias_append (l u : List I) :
    bias t s (l ++ u) = bias t s l + prod t l * bias t s u := by
  induction l with
  | nil => simp [bias]
  | cons i l ih =>
    rw [List.cons_append, bias, ih, bias, prod_cons]
    ring

theorem flip_bias (l : List I) : bias t (-s) l = -bias t s l := by
  induction l with
  | nil => simp [bias]
  | cons i l ih => rw [bias, bias, ih, Pi.neg_apply]; ring

theorem flip_part (v : ℝ) (l : List I) : part t (-s) v l = part t s (-v) l := by
  simp only [part, Pi.neg_apply, neg_eq_iff_eq_neg]

theorem flat_bias {v : ℝ} {l : List I} (hs : ∀ i ∈ l, s i = v) :
    bias t s l = (1 - prod t l) * v := by
  induction l with
  | nil => simp [bias]
  | cons i l ih =>
    rw [bias, hs i (by simp), ih (fun j hj => hs j (by simp [hj])), prod_cons]
    ring

theorem flat_part {v : ℝ} {l : List I} (hs : ∀ i ∈ l, s i = v) (w : ℝ) :
    part t s w l = if v = w then prod t l else 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [part_cons, hs i (by simp), ih (fun j hj => hs j (by simp [hj])), prod_cons]
    split <;> simp

/-- The least possible signed score of a free suffix is achieved by placing
all negatives before neutrals, followed by all positives. -/
theorem suffix_bound (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0) (l : List I) :
    (1 - part t s 1 l) * part t s (-1) l * part t s 0 l - (1 - part t s (-1) l)
      ≤ bias t s l := by
  induction l with
  | nil => simp [bias]
  | cons i l ih =>
    have hp := part_unit t s ht (-1) l
    have hz := part_unit t s ht 0 l
    have hq := sub_nonneg.mpr (ht i).2
    rw [bias]
    apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ih (ht i).1))
    rcases hs i with h | h | h
    · norm_num [h]
      have h1 := mul_le_of_le_one_right hp.1 hz.2
      have h2 : 0 ≤ 2 - part t s (-1) l - part t s (-1) l * part t s 0 l := by
        linarith [hp.2]
      linarith [mul_nonneg hq h2]
    · norm_num [h]
      exact le_of_eq (by ring)
    · norm_num [h]
      linarith [mul_nonneg hq (sub_nonneg.mpr hp.2)]

/-- P,N,Z are the products of the positive, negative and neutral transmissions.
p is the largest transmission among positives. Both terms are attained. -/
def edge (p P N Z : ℝ) : ℝ :=
  min (Z * (1 - P*N - 2*p*(1-N))) (1 - 2*p + p*N + Z*N*(p-P))

theorem neutral_step {q Z : ℝ} (p P N : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hz : Z ∈ Set.Icc (0:ℝ) 1) :
    edge p P N (q*Z) ≤ q * edge p P N Z := by
  unfold edge
  rw [mul_min_of_nonneg _ _ hq.1]
  apply le_min
  · apply (min_le_left _ _).trans
    exact le_of_eq (by ring)
  · by_cases h : 0 ≤ 1 - 2*p + p*N
    · apply (min_le_left _ _).trans
      linarith [mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hz.2)) h]
    · apply (min_le_right _ _).trans
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq.2) (le_of_not_ge h)]

theorem front (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0)
    (i : I) (l : List I) (hi : s i = 1) {p : ℝ} (hp : t i ≤ p) :
    edge p (part t s 1 (i::l)) (part t s (-1) (i::l)) (part t s 0 (i::l)) ≤
      bias t s (i::l) := by
  rw [bias]
  apply le_trans _ (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (suffix_bound t s ht hs l) (ht i).1))
  norm_num [hi, edge]
  have hn := part_unit t s ht (-1) l
  have hz := part_unit t s ht 0 l
  have h1 : 0 ≤ 2 - part t s (-1) l - part t s 0 l * part t s (-1) l := by
    linarith [hn.2, mul_le_of_le_one_left hn.1 hz.2]
  have h2 := mul_nonneg (sub_nonneg.mpr hp) h1
  right
  linarith

theorem alternatives (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0)
    (l : List I) {p n : ℝ} (hp : ∀ i ∈ l, s i = 1 → t i ≤ p)
    (hn : ∀ i ∈ l, s i = -1 → t i ≤ n) (hne : ∃ i ∈ l, s i ≠ 0) :
    edge p (part t s 1 l) (part t s (-1) l) (part t s 0 l) ≤ bias t s l ∨
    edge n (part t s (-1) l) (part t s 1 l) (part t s 0 l) ≤ -bias t s l := by
  induction l with
  | nil => simp at hne
  | cons i l ih =>
    rcases hs i with h | h | h
    · left
      exact front t s ht hs i l h (hp i (by simp) h)
    · right
      have hsf : ∀ j, (-s) j = 1 ∨ (-s) j = -1 ∨ (-s) j = 0 := by
        intro j
        rcases hs j with hj | hj | hj <;> norm_num [hj]
      have hh := front t (-s) ht hsf i l (by simp [h]) (hn i (by simp) h)
      simpa only [flip_bias, flip_part, neg_neg, neg_zero] using hh
    · have he : ∃ j ∈ l, s j ≠ 0 := by
        obtain ⟨j, hj, hj'⟩ := hne
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (hj' h).elim
        · exact ⟨j, hj, hj'⟩
      have hu := part_unit t s ht 0 l
      have ht' := ht i
      specialize ih (fun j hj => hp j (by simp [hj])) (fun j hj => hn j (by simp [hj])) he
      norm_num [h, bias]
      rcases ih with h1 | h1
      · left
        exact (neutral_step _ _ _ ht' hu).trans (mul_le_mul_of_nonneg_left h1 ht'.1)
      · right
        rw [← mul_neg]
        exact (neutral_step _ _ _ ht' hu).trans (mul_le_mul_of_nonneg_left h1 ht'.1)

theorem blocks (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0) (l : List I) :
    ∃ z n p : List I, (z ++ (n ++ p)).Perm l ∧
      (∀ i ∈ z, s i = 0) ∧ (∀ i ∈ n, s i = -1) ∧ (∀ i ∈ p, s i = 1) := by
  let a := fun i => decide (s i = 0)
  let b := fun i => decide (s i = -1)
  let t := l.filter (fun i => !a i)
  refine ⟨l.filter a, t.filter b, t.filter (fun i => !b i),
    ((List.filter_append_perm b t).append_left _).trans (List.filter_append_perm a l),
    ?_, ?_, ?_⟩
  · intro i hi
    simpa [a] using (List.mem_filter.mp hi).2
  · intro i hi
    simpa [b] using (List.mem_filter.mp hi).2
  · intro i hi
    simp [t, a, b] at hi
    exact (hs i).resolve_right (not_or.mpr hi.2)

/-- Construction of a boundary order in the positive branch. -/
theorem attain (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0)
    {l : List I} {i : I} (hi : i ∈ l) (hi' : s i = 1) :
    ∃ w, w.Perm l ∧ bias t s w =
      edge (t i) (part t s 1 l) (part t s (-1) l) (part t s 0 l) := by
  classical
  obtain ⟨z, n, p, h, hz, hn, hp⟩ := blocks s hs (l.erase i)
  have h0 : (i :: (z ++ (n ++ p))).Perm l :=
    (h.cons i).trans (List.perm_cons_erase hi).symm
  have h1 : (z ++ (i :: (n ++ p))).Perm l := List.perm_middle.trans h0
  have h2 : (i :: (n ++ (z ++ p))).Perm l := by
    apply List.Perm.trans _ h0
    apply List.Perm.cons
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  rw [← part_perm t s 1 h0, ← part_perm t s (-1) h0, ← part_perm t s 0 h0]
  norm_num [part_append, hi', flat_part t s hz, flat_part t s hn, flat_part t s hp]
  unfold edge
  rw [min_def]
  split
  · refine ⟨_, h1, ?_⟩
    rw [bias_append, bias, bias_append, flat_bias t s hz, flat_bias t s hn,
      flat_bias t s hp, hi']
    ring
  · refine ⟨_, h2, ?_⟩
    rw [bias, bias_append, bias_append, flat_bias t s hz, flat_bias t s hn,
      flat_bias t s hp, hi']
    ring

/-- A maximum transmission within a sign class is attained. -/
def Peak (l : List I) (v p : ℝ) : Prop :=
  (∃ i ∈ l, s i = v ∧ t i = p) ∧ ∀ i ∈ l, s i = v → t i ≤ p

def rightEdge (l : List I) (p : ℝ) := edge p (part t s 1 l) (part t s (-1) l) (part t s 0 l)
def leftEdge (l : List I) (n : ℝ) := -edge n (part t s (-1) l) (part t s 1 l) (part t s 0 l)

theorem boundaries (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0)
    (l : List I) {p n : ℝ} (hp : Peak t s l 1 p) (hn : Peak t s l (-1) n) :
    (∀ w, w.Perm l → bias t s w ≤ leftEdge t s l n ∨ rightEdge t s l p ≤ bias t s w) ∧
    (∃ w, w.Perm l ∧ bias t s w = leftEdge t s l n) ∧
    (∃ w, w.Perm l ∧ bias t s w = rightEdge t s l p) := by
  obtain ⟨⟨i, hi, hi', rfl⟩, hp'⟩ := hp
  obtain ⟨⟨j, hj, hj', rfl⟩, hn'⟩ := hn
  refine ⟨?_, ?_, attain t s hs hi hi'⟩
  · intro w hw
    have h := alternatives t s ht hs w (p := t i) (n := t j)
      (fun x hx => hp' x (hw.subset hx)) (fun x hx => hn' x (hw.subset hx))
      ⟨i, hw.symm.subset hi, by simp [hi']⟩
    rw [part_perm t s 1 hw, part_perm t s (-1) hw, part_perm t s 0 hw] at h
    exact h.elim Or.inr (fun hh => Or.inl (by unfold leftEdge; linarith))
  · have hsf : ∀ x, (-s) x = 1 ∨ (-s) x = -1 ∨ (-s) x = 0 := by
      intro x
      rcases hs x with hx | hx | hx <;> norm_num [hx]
    obtain ⟨w, hw, he⟩ := attain t (-s) hsf hj (by simp [hj'])
    simp only [flip_bias, flip_part, neg_neg, neg_zero] at he
    exact ⟨w, hw, neg_eq_iff_eq_neg.mp he⟩

/-- Exact nearest signed score whenever the target lies between the two edges. -/
theorem best_inside (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0)
    (l : List I) {p n y : ℝ} (hp : Peak t s l 1 p) (hn : Peak t s l (-1) n)
    (hleft : leftEdge t s l n ≤ y) (hright : y ≤ rightEdge t s l p) :
    IsLeast {d | ∃ w, w.Perm l ∧ |bias t s w - y| = d}
      (min (y - leftEdge t s l n) (rightEdge t s l p - y)) := by
  obtain ⟨hall, ⟨wl, hl, el⟩, ⟨wr, hr, er⟩⟩ := boundaries t s ht hs l hp hn
  constructor
  · rcases min_choice (y - leftEdge t s l n) (rightEdge t s l p - y) with h | h
    · exact ⟨wl, hl, by rw [el, h, abs_of_nonpos (sub_nonpos.mpr hleft)]; ring⟩
    · exact ⟨wr, hr, by rw [er, h, abs_of_nonneg (sub_nonneg.mpr hright)]⟩
  · rintro _ ⟨w, hw, rfl⟩
    rcases hall w hw with e | e
    · exact (min_le_left _ _).trans (by linarith [neg_le_abs (bias t s w - y)])
    · exact (min_le_right _ _).trans (by linarith [le_abs_self (bias t s w - y)])

end OrderedLayers.Tones

