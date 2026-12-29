import OrderedLayers.Transport

/-!
# Partitioning a finite ray and enclosing its radiance

The cell endpoints and optical-depth cap are shared by all channels.
No sample depths or stochastic assumptions are used.
-/

noncomputable section
namespace OrderedLayers
open MeasureTheory
variable {f j : ℝ → ℝ} {a b c h : ℝ}

structure Channel (f j : ℝ → ℝ) : Prop where
  cf : Continuous f
  cj : Continuous j
  lo : ∀ x, 0 ≤ j x
  hi : ∀ x, j x ≤ f x

theorem Channel.pos (p : Channel f j) (x : ℝ) : 0 ≤ f x := (p.lo x).trans (p.hi x)

def lower (f j : ℝ → ℝ) (a b : ℝ) := tr (f - j) a b - tr f a b
def upper (j : ℝ → ℝ) (a b : ℝ) := 1 - tr j a b

theorem split_upper (p : Channel f j) (hab : a ≤ b) (hbc : b ≤ c) :
    upper j a b + tr f a b * upper j b c ≤ upper j a c := by
  have hx : tr (f-j) a b ≤ 1 := tr_le_one (fun x => sub_nonneg.mpr (p.hi x)) hab
  have hy := tr_le_one p.lo hbc
  have hp := tr_pos j a b
  have ht : tr f a b ≤ tr j a b := by
    rw [← tr_complement p.cf p.cj]
    exact mul_le_of_le_one_right hp.le hx
  unfold upper
  rw [tr_append p.cj a b c]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hy)]

theorem split_lower (p : Channel f j) (hab : a ≤ b) (hbc : b ≤ c) :
    lower f j a c ≤ lower f j a b + tr f a b * lower f j b c := by
  have hcf : Continuous (f - j) := p.cf.sub p.cj
  have hx : tr (f-j) b c ≤ 1 := tr_le_one (fun x => sub_nonneg.mpr (p.hi x)) hbc
  have ht : tr f a b ≤ tr (f-j) a b := by
    rw [← tr_complement p.cf p.cj]
    exact mul_le_of_le_one_left (tr_pos _ _ _).le (tr_le_one p.lo hab)
  unfold lower
  rw [tr_append hcf a b c, tr_append p.cf a b c]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx)]

/-- A binary partition. The constructor enforces the optical-depth cap. -/
inductive Cut (f : ℝ → ℝ) (h : ℝ) : ℝ → ℝ → Type
  | cell {a b} (hab : a ≤ b) (small : depth f a b ≤ h) : Cut f h a b
  | join {a b c} (left : Cut f h a b) (right : Cut f h b c) : Cut f h a c

namespace Cut

theorem ordered (P : Cut f h a b) : a ≤ b := by
  induction P with
  | cell hab _ => exact hab
  | join _ _ hl hr => exact hl.trans hr

def count : {a b : ℝ} → Cut f h a b → ℕ
  | _, _, .cell _ _ => 1
  | _, _, .join L R => L.count + R.count

def lo (j : ℝ → ℝ) : {a b : ℝ} → Cut f h a b → ℝ
  | a, b, .cell _ _ => lower f j a b
  | a, _, .join (b := b) L R => lo j L + tr f a b * lo j R

def hi (j : ℝ → ℝ) : {a b : ℝ} → Cut f h a b → ℝ
  | a, b, .cell _ _ => upper j a b
  | a, _, .join (b := b) L R => hi j L + tr f a b * hi j R

def mid (P : Cut f h a b) (j : ℝ → ℝ) := (P.lo j + P.hi j) / 2

theorem enclosed (P : Cut f h a b) (p : Channel f j) :
    P.lo j ≤ radiance f j a b ∧ radiance f j a b ≤ P.hi j := by
  induction P with
  | cell hab _ =>
    exact ⟨radiance_lower p.cf p.cj p.lo p.hi hab,
      radiance_upper p.cf p.cj p.lo p.hi hab⟩
  | @join a b c L R hl hr =>
    rw [radiance_append p.cf p.cj a b c]
    have ht := (tr_pos f a b).le
    exact ⟨add_le_add hl.1 (mul_le_mul_of_nonneg_left hr.1 ht),
      add_le_add hl.2 (mul_le_mul_of_nonneg_left hr.2 ht)⟩

theorem nested (P : Cut f h a b) (p : Channel f j) :
    lower f j a b ≤ P.lo j ∧ P.hi j ≤ upper j a b := by
  induction P with
  | cell _ _ => exact ⟨le_rfl, le_rfl⟩
  | @join a b c L R hl hr =>
    have ht := (tr_pos f a b).le
    exact ⟨(split_lower p L.ordered R.ordered).trans
        (add_le_add hl.1 (mul_le_mul_of_nonneg_left hr.1 ht)),
      (add_le_add hl.2 (mul_le_mul_of_nonneg_left hr.2 ht)).trans
        (split_upper p L.ordered R.ordered)⟩

theorem width (P : Cut f h a b) (p : Channel f j) :
    P.hi j - P.lo j ≤ h / 4 * (1 - tr f a b) := by
  induction P with
  | @cell a b hab small =>
    apply (width_linear p.cf p.cj p.pos hab).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (tr_le_one p.pos hab))
  | @join a b c L R hl hr =>
    have ht := (tr_pos f a b).le
    rw [hi, lo, tr_append p.cf a b c]
    linarith [mul_le_mul_of_nonneg_left hr ht]

theorem mid_bound (P : Cut f h a b) (p : Channel f j) :
    |radiance f j a b - P.mid j| ≤ h / 8 * (1 - tr f a b) := by
  obtain ⟨hl, hu⟩ := P.enclosed p
  have hw := P.width p
  rw [mid, abs_le]
  constructor <;> linarith

theorem mid_simple (P : Cut f h a b) (p : Channel f j) (hh : 0 ≤ h) :
    |radiance f j a b - P.mid j| ≤ h / 8 :=
  (P.mid_bound p).trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (tr_pos _ _ _).le))

/-- N cells suffice for total optical depth at most N times the cap.
The construction cuts off optical depth h at the left until the remainder fits. -/
theorem exists_bounded (hf : Continuous f) (hh : 0 ≤ h) (n : ℕ)
    (hab : a ≤ b) (hs : depth f a b ≤ (n+1:ℝ) * h) :
    ∃ P : Cut f h a b, P.count ≤ n+1 := by
  induction n generalizing a with
  | zero =>
    exact ⟨.cell hab (by simpa using hs), le_rfl⟩
  | succ n ih =>
    by_cases small : depth f a b ≤ h
    · exact ⟨.cell hab small, Nat.succ_le_succ (Nat.zero_le _)⟩
    have hc : Continuous (depth f a) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
        (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt).continuousAt
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab hc.continuousOn
      (show h ∈ Set.Icc (depth f a a) (depth f a b) from
        ⟨by simpa using hh, (lt_of_not_ge small).le⟩)
    rw [Nat.cast_succ] at hs
    have hr : depth f x b ≤ (n+1:ℝ) * h := by
      rw [depth_append hf a x b, he] at hs
      linarith
    obtain ⟨R, hR⟩ := ih hx.2 hr
    exact ⟨.join (.cell hx.1 he.le) R, by rw [count, count]; omega⟩

theorem exists_cut (hf : Continuous f) (hh : 0 < h) (hab : a ≤ b) :
    Nonempty (Cut f h a b) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (depth f a b / h)
  have he : depth f a b ≤ (n+1:ℝ) * h := by
    linarith [(div_lt_iff₀ hh).mp hn]
  obtain ⟨P, _⟩ := exists_bounded hf hh.le n hab he
  exact ⟨P⟩
end Cut
end OrderedLayers

