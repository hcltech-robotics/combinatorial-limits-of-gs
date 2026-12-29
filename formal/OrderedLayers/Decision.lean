import OrderedLayers.Grid

/-!
# Error bars and completeness away from a tolerance tie
-/

noncomputable section
namespace OrderedLayers
variable {I K B : Type}

section Loss
variable [Fintype K] [Nonempty K]

def loss (x y : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => |x k - y k|)

theorem loss_le_iff {x y : K → ℝ} {r : ℝ} : loss x y ≤ r ↔ Close x y r := by
  simp [loss, Finset.sup'_le_iff, Close]

theorem loss_lt_iff {x y : K → ℝ} {r : ℝ} : loss x y < r ↔ ∀ k, |x k - y k| < r := by
  simp [loss, Finset.sup'_lt_iff]

def tableMin (T : Finset B) (h : T.Nonempty) (value : B → K → ℝ) (v : K → ℝ) : ℝ :=
  (T.image fun b => loss (value b) v).min' (h.image _)

theorem tableMin_le_iff {T : Finset B} {h : T.Nonempty} {value : B → K → ℝ} {v : K → ℝ}
    {r : ℝ} :
    tableMin T h value v ≤ r ↔ ∃ b ∈ T, Close (value b) v r := by
  constructor
  · intro hle
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp
      (Finset.min'_mem _ (h.image (fun b => loss (value b) v)))
    exact ⟨b, hb, loss_le_iff.mp (he.le.trans hle)⟩
  · rintro ⟨b, hb, hc⟩
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)).trans (loss_le_iff.mpr hc)

end Loss

section Stability
variable (m u : Model I K)

/-- The color perturbation is paid only once, while each opacity perturbation
can act on the full contrast of its suffix. -/
theorem perturb (l : List I) {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (ha : ∀ i ∈ l, Close (m.a i) (u.a i) η)
    (hc : ∀ i ∈ l, Close (m.c i) (u.c i) ξ) :
    Close (m.render l) (u.render l) (l.length * η + ξ) := by
  intro k
  induction l with
  | nil => simpa using hξ
  | cons i t ih =>
    have hk := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hc j (by simp [hj]))
    have hx := ha i (by simp) k
    have hy := hc i (by simp) k
    have ha0 := (m.ha i k).1
    have ha1 := sub_nonneg.mpr (m.ha i k).2
    have hd : |u.c i k - u.render t k| ≤ 1 := by
      rw [abs_le]
      obtain ⟨hl, hr⟩ := u.hc i k
      obtain ⟨hl', hr'⟩ := u.render_unit t k
      constructor <;> linarith
    rw [Model.render_cons, Model.render_cons, List.length_cons, Nat.cast_succ]
    have key : m.over i (m.render t) k - u.over i (u.render t) k =
        m.a i k * (m.c i k - u.c i k) +
        (1 - m.a i k) * (m.render t k - u.render t k) +
        (m.a i k - u.a i k) * (u.c i k - u.render t k) := by
      unfold Model.over
      ring
    rw [key]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg ha1]
    apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy ha0)
      (mul_le_mul_of_nonneg_left hk ha1)) (mul_le_mul hx hd (abs_nonneg _) hη)).trans
    nlinarith [mul_nonneg ha0 (mul_nonneg (Nat.cast_nonneg (α := ℝ) t.length) hη)]
end Stability

section Decision

variable [DecidableEq I] [Fintype K] [Nonempty K]

def best (m : Model I K) (S : Finset I) (v : K → ℝ) :=
  tableMin (row m.over 0 S) (row_nonempty ..) id v

theorem best_le_iff {m : Model I K} {S : Finset I} {v : K → ℝ} {r : ℝ} :
    best m S v ≤ r ↔ Feasible m S v r := by
  rw [best, tableMin_le_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨l, hl, rfl⟩ := (row_iff ..).mp hx
    exact ⟨l, hl, h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, (row_iff ..).mpr ⟨l, hl, rfl⟩, h⟩

namespace Grid

def estimate (g : Grid) (m : Model I K) (S : Finset I) (v : K → ℝ) :=
  tableMin (g.table m S) (row_nonempty ..) g.val v

theorem estimate_le_iff {g : Grid} {m : Model I K} {S : Finset I} {v : K → ℝ} {r : ℝ} :
    g.estimate m S v ≤ r ↔
    ∃ l, IsOrder S l ∧ Close (g.val (g.state m l)) v r := by
  rw [estimate, tableMin_le_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨l, hl, rfl⟩ := (g.table_iff ..).mp hx
    exact ⟨l, hl, h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, (g.table_iff ..).mpr ⟨l, hl, rfl⟩, h⟩

/-- A two-sided estimate. The rounded order and the true order can be matched
in both directions, even when distinct orders collide in a table cell. -/
theorem comparison (g : Grid) (m u : Model I K) (S : Finset I)
    {v v' : K → ℝ} {e b : ℝ} (hv : Close v v' b)
    (h : ∀ l, IsOrder S l → Close (m.render l) (g.val (g.state u l)) e) :
    |best m S v - g.estimate u S v'| ≤ e + b := by
  rw [abs_le]
  constructor
  · obtain ⟨l, hl, ht⟩ := best_le_iff.mp (le_refl (best m S v))
    have hi : g.estimate u S v' ≤ e + best m S v + b :=
      estimate_le_iff.mpr ⟨l, hl, (((h l hl).symm.trans ht).trans hv)⟩
    linarith
  · obtain ⟨l, hl, ht⟩ := estimate_le_iff.mp (le_refl (g.estimate u S v'))
    have hi : best m S v ≤ e + g.estimate u S v' + b :=
      best_le_iff.mpr ⟨l, hl, (((h l hl).trans ht).trans hv.symm)⟩
    linarith

theorem certified (g : Grid) (m u : Model I K) (S : Finset I)
    {v v' : K → ℝ} {η ξ b : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (ha : ∀ i ∈ S, Close (m.a i) (u.a i) η)
    (hc : ∀ i ∈ S, Close (m.c i) (u.c i) ξ)
    (hv : Close v v' b) :
    |best m S v - g.estimate u S v'| ≤ S.card * η + ξ + g.radius S + b := by
  apply g.comparison m u S hv
  intro l hl
  have mem : ∀ i ∈ l, i ∈ S := by rw [← hl.2]; simp
  have hp := perturb m u l hη hξ (fun i hi => ha i (mem i hi)) (fun i hi => hc i (mem i hi))
  simpa only [hl.length_eq, radius] using hp.trans (g.state_err u l)

theorem bound (g : Grid) (m : Model I K) (S : Finset I) (v : K → ℝ) :
    |best m S v - g.estimate m S v| ≤ g.radius S := by
  have hv : Close v v 0 := by simp [Close]
  rw [← add_zero (g.radius S)]
  apply g.comparison m m S hv
  intro l hl
  simpa only [hl.length_eq, radius] using g.state_err m l

theorem opaque_bound (g : Grid) (m : Model I K) (S : Finset I) (v : K → ℝ)
    {a : ℝ} (ha : 0 < a) (h : ∀ i ∈ S, ∀ k, a ≤ m.a i k) :
    |best m S v - g.estimate m S v| ≤ g.half / a := by
  have hv : Close v v 0 := by simp [Close]
  rw [← add_zero (g.half / a)]
  apply g.comparison m m S hv
  intro l hl
  apply g.state_err_opaque m l ha
  rw [← hl.2] at h
  simpa using h

omit [DecidableEq I] in
theorem fine (S : Finset I) {d : ℝ} (hd : 0 < d) : ∃ g : Grid, 2 * g.radius S < d := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((S.card : ℝ) / d)
  have hm : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  refine ⟨⟨M, by exact_mod_cast hm⟩, ?_⟩
  change 2 * ((S.card : ℝ) * (1 / (2 * M))) < d
  have hh := (div_lt_iff₀' hd).mp hM
  field_simp
  linarith

/-- Every strictly impossible tolerance has a finite rejecting grid. -/
theorem impossible_iff (m : Model I K) (S : Finset I) (v : K → ℝ) (r : ℝ) :
    ¬ Feasible m S v r ↔ ∃ g : Grid, r + g.radius S < g.estimate m S v := by
  rw [← best_le_iff, not_le]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := fine S (sub_pos.mpr h)
    exact ⟨g, by linarith [(abs_le.mp (g.bound m S v)).2]⟩
  · rintro ⟨g, hg⟩
    linarith [(abs_le.mp (g.bound m S v)).1]

theorem strict_iff (m : Model I K) (S : Finset I) (v : K → ℝ) (r : ℝ) :
    best m S v < r ↔ ∃ g : Grid, g.estimate m S v + g.radius S < r := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := fine S (sub_pos.mpr h)
    exact ⟨g, by linarith [(abs_le.mp (g.bound m S v)).1]⟩
  · rintro ⟨g, hg⟩
    linarith [(abs_le.mp (g.bound m S v)).2]

end Grid
end Decision
end OrderedLayers

