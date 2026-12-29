import OrderedLayers.Peel

/-!
# Ordered optical pieces

A piece is a label and a transmission strictly between zero and one.
Each piece retains its original source color. The product per label fixes
its total optical mass. A list is in front-to-back order.
-/

noncomputable section
namespace OrderedLayers.Split

variable {I K : Type}

abbrev Stack (I : Type) := List (I × ℝ)

def through (L : Stack I) : ℝ := (L.map Prod.snd).prod

def paint (color : I → K → ℝ) : Stack I → (K → ℝ)
  | [] => 0
  | (i,q) :: L => (1-q) • color i + q • paint color L

@[simp] theorem through_nil : through ([] : Stack I) = 1 := rfl
@[simp] theorem through_cons (i : I) (q : ℝ) (L : Stack I) :
    through ((i,q) :: L) = q * through L := rfl

theorem through_append (L R : Stack I) : through (L ++ R) = through L * through R := by
  simp [through]

variable [DecidableEq I]

def remain (i : I) (L : Stack I) := (L.map fun p => if i = p.1 then p.2 else 1).prod
def gain (i : I) : Stack I → ℝ
  | [] => 0
  | (j,q) :: L => (if i = j then 1-q else 0) + q * gain i L

@[simp] theorem remain_nil (i : I) : remain i [] = 1 := rfl
@[simp] theorem remain_cons (i j : I) (q : ℝ) (L : Stack I) :
    remain i ((j,q) :: L) = (if i = j then q else 1) * remain i L := rfl

theorem remain_append (i : I) (L R : Stack I) :
    remain i (L ++ R) = remain i L * remain i R := by simp [remain]

theorem gain_append (i : I) (L R : Stack I) :
    gain i (L ++ R) = gain i L + through L * gain i R := by
  induction L with
  | nil => simp [gain]
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    rw [List.cons_append, gain, ih, gain, through_cons]
    ring

theorem absent {i : I} {L : Stack I} (h : ∀ p ∈ L, i ≠ p.1) :
    remain i L = 1 ∧ gain i L = 0 := by
  induction L with
  | nil => simp [gain]
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    obtain ⟨hr,hg⟩ := ih (fun a ha => h _ (by simp [ha]))
    have he : i ≠ j := h (j,q) (by simp)
    simp [he, hr, gain, hg]

/-- Rendering the pieces equals the linear combination by label gains. -/
theorem paint_by_gain (color : I → K → ℝ) {S : Finset I} {L : Stack I}
    (h : ∀ p ∈ L, p.1 ∈ S) : paint color L = ∑ i ∈ S, gain i L • color i := by
  induction L with
  | nil => simp [paint, gain]
  | cons p L ih =>
    obtain ⟨j,q⟩ := p
    have hj : j ∈ S := h (j,q) (by simp)
    rw [paint, ih (fun p hp => h _ (by simp [hp]))]
    simp only [gain, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      ite_smul, zero_smul, Finset.sum_ite_eq', if_pos hj]

structure Realizes (S : Finset I) (t w : I → ℝ) (L : Stack I) : Prop where
  valid : ∀ p ∈ L, p.1 ∈ S ∧ 0 < p.2 ∧ p.2 < 1
  pass : through L = T t S
  labels : ∀ i ∈ S, remain i L = t i
  weights : ∀ i ∈ S, gain i L = w i

variable {S U : Finset I} {t w : I → ℝ} {L R : Stack I}

theorem Realizes.outside (h : Realizes S t w L) {i : I} (hi : i ∉ S) :
    remain i L = 1 ∧ gain i L = 0 :=
  absent fun p hp e => hi (e.symm ▸ (h.valid p hp).1)

theorem Realizes.combine (h : Base S t w) (hu : U ⊆ S)
    (hl : Realizes U t w L) (hr : Realizes (S \ U) t (after t w U) R) :
    Realizes S t w (L ++ R) := by
  have hp := (h.tpos hu).ne'
  constructor
  · intro p hmem
    rcases List.mem_append.mp hmem with h1|h2
    · exact ⟨hu (hl.valid p h1).1, (hl.valid p h1).2⟩
    · exact ⟨(Finset.mem_sdiff.mp (hr.valid p h2).1).1,(hr.valid p h2).2⟩
  · rw [through_append, hl.pass, hr.pass, mul_comm, tdiff t hu]
  · intro i hi
    rw [remain_append]
    by_cases he : i ∈ U
    · rw [hl.labels i he, (hr.outside (by simp [he])).1, mul_one]
    · rw [(hl.outside he).1, hr.labels i (Finset.mem_sdiff.mpr ⟨hi,he⟩), one_mul]
  · intro i hi
    rw [gain_append]
    by_cases he : i ∈ U
    · rw [hl.weights i he, (hr.outside (by simp [he])).2, mul_zero, add_zero]
    · rw [(hl.outside he).2, hl.pass, hr.weights i (Finset.mem_sdiff.mpr ⟨hi,he⟩),
        after, mul_div_cancel₀ _ hp, zero_add]

theorem Realizes.prepend {i : I} {q : ℝ} (hi : i ∈ S) (h0 : 0 < q) (h1 : q < 1)
    (hr : Realizes S (restT t i q) (restW w i q) L) :
    Realizes S t w ((i,q) :: L) := by
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hh
    · exact ⟨hi,h0,h1⟩
    · exact hr.valid p hh
  · rw [through_cons, hr.pass, rest_prod, if_pos hi, mul_div_cancel₀ _ h0.ne']
  · intro j hj
    rw [remain_cons, hr.labels j hj, restT]
    by_cases e : i = j
    · subst j
      simp [mul_div_cancel₀ _ h0.ne']
    · simp [e, Ne.symm e]
  · intro j hj
    rw [gain, hr.weights j hj, restW, mul_div_cancel₀ _ h0.ne']
    by_cases e : i = j
    · subst j
      simp
    · simp [e, Ne.symm e]

theorem Realizes.painted (h : Realizes S t w L) (color : I → K → ℝ) :
    paint color L = ∑ i ∈ S, w i • color i := by
  rw [paint_by_gain color (S := S) (fun p hp => (h.valid p hp).1)]
  exact Finset.sum_congr rfl fun i hi => by rw [h.weights i hi]

end OrderedLayers.Split

