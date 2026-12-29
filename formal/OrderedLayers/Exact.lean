import OrderedLayers.Basic

/-!
# Integer tables for exact fixed-opacity ordering

Opacities have a common denominator within each label. Colors have one common
denominator. The product of the remaining denominators depends only on the
subset. Keeping the joint numerator preserves cross-channel dependencies.
-/

namespace OrderedLayers

variable {I K : Type}

structure Codes (I K : Type) where
  b : I → ℕ
  p : I → K → ℕ
  Q : ℕ
  u : I → K → ℕ
  hb : ∀ i, 0 < b i
  hQ : 0 < Q
  hp : ∀ i k, p i k ≤ b i
  hu : ∀ i k, u i k ≤ Q

namespace Codes

variable (d : Codes I K)

noncomputable def model : Model I K where
  a i k := (d.p i k : ℝ) / d.b i
  c i k := (d.u i k : ℝ) / d.Q
  ha i k := ⟨by positivity, by
    apply (div_le_one (by exact_mod_cast d.hb i : (0 : ℝ) < d.b i)).mpr
    exact_mod_cast d.hp i k⟩
  hc i k := ⟨by positivity, by
    apply (div_le_one (by exact_mod_cast d.hQ : (0 : ℝ) < d.Q)).mpr
    exact_mod_cast d.hu i k⟩

def step (i : I) (s : ℕ × (K → ℕ)) : ℕ × (K → ℕ) :=
  (d.b i * s.1, fun k => d.p i k * d.u i k * s.1 + (d.b i - d.p i k) * s.2 k)

def state (l : List I) := l.foldr d.step (1, 0)

theorem numerator (l : List I) (k : K) :
    ((d.state l).2 k : ℝ) = (d.Q : ℝ) * (d.state l).1 * d.model.render l k := by
  induction l with
  | nil => simp [state]
  | cons i t ih =>
    change ((d.p i k * d.u i k * (d.state t).1 +
       (d.b i - d.p i k) * (d.state t).2 k : ℕ) : ℝ) =
       (d.Q : ℝ) * ((d.b i * (d.state t).1 : ℕ) : ℝ) * d.model.over i (d.model.render t) k
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (d.hp i k),
      ih, Nat.cast_mul]
    have hb : (0 : ℝ) < d.b i := by exact_mod_cast d.hb i
    have hq : (0 : ℝ) < d.Q := by exact_mod_cast d.hQ
    simp only [Model.over, model]
    field_simp

variable [DecidableEq I]

theorem denominator {l : List I} {S : Finset I} (h : IsOrder S l) :
    (d.state l).1 = ∏ i ∈ S, d.b i := by
  induction l generalizing S with
  | nil => rw [← h.2]; simp [state]
  | cons i t ih =>
    obtain ⟨hi, ht⟩ := cons_iff.mp h
    change d.b i * (d.state t).1 = _
    rw [ih ht, Finset.mul_prod_erase _ _ hi]

def scale (S : Finset I) := d.Q * ∏ i ∈ S, d.b i

omit [DecidableEq I] in
theorem scale_pos (S : Finset I) : 0 < d.scale S :=
  Nat.mul_pos d.hQ (Finset.prod_pos fun i _ => d.hb i)

theorem clear_denominators {l : List I} {S : Finset I} (h : IsOrder S l) (k : K) :
    ((d.state l).2 k : ℝ) = (d.scale S : ℝ) * d.model.render l k := by
  rw [d.numerator, d.denominator h, scale, Nat.cast_mul]

/-- A one-coordinate lattice hole excludes all orders, with no table required. -/
theorem lattice_hole {S : Finset I} {v : K → ℝ} {r : ℝ} (k : K)
    (gap : ∀ n : ℕ, n ≤ d.scale S →
      r * d.scale S < |(n : ℝ) - (d.scale S : ℝ) * v k|) :
    ¬ Feasible d.model S v r := by
  rintro ⟨l, hl, ok⟩
  have hp : (0 : ℝ) < d.scale S := by exact_mod_cast d.scale_pos S
  have hn : ((d.state l).2 k : ℝ) ≤ d.scale S := by
    rw [d.clear_denominators hl]
    exact mul_le_of_le_one_right hp.le (d.model.render_unit l k).2
  have bad := gap ((d.state l).2 k) (by exact_mod_cast hn)
  rw [d.clear_denominators hl, ← mul_sub, abs_mul, abs_of_pos hp, mul_comm r] at bad
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left (ok k) hp.le)) bad

variable [Fintype K]

def table (S : Finset I) := row d.step (1, 0) S

theorem table_iff (S : Finset I) (s : ℕ × (K → ℕ)) :
    s ∈ d.table S ↔ ∃ l, IsOrder S l ∧ d.state l = s := row_iff _ _ _ _

/-- Necessary and sufficient even at equality. One row entry must work
for all coordinates together. -/
theorem exact_iff (S : Finset I) (v : K → ℝ) (r : ℝ) :
    Feasible d.model S v r ↔
      ∃ s ∈ d.table S, ∀ k, |(s.2 k : ℝ) - (d.scale S : ℝ) * v k| ≤ (d.scale S : ℝ) * r := by
  have hp : (0 : ℝ) < d.scale S := by exact_mod_cast d.scale_pos S
  constructor
  · rintro ⟨l, hl, h⟩
    refine ⟨_, (d.table_iff _ _).mpr ⟨l, hl, rfl⟩, fun k => ?_⟩
    rw [d.clear_denominators hl, ← mul_sub, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (h k) hp.le
  · rintro ⟨s, hs, h⟩
    obtain ⟨l, hl, rfl⟩ := (d.table_iff _ _).mp hs
    refine ⟨l, hl, fun k => ?_⟩
    have hk := h k
    rw [d.clear_denominators hl, ← mul_sub, abs_mul, abs_of_pos hp] at hk
    exact (mul_le_mul_iff_right₀ hp).mp hk

theorem table_card (S : Finset I) :
    (d.table S).card ≤ (d.scale S + 1) ^ Fintype.card K := by
  classical
  let T := Fintype.piFinset (fun _ : K => Finset.range (d.scale S + 1))
  have hc : T.card = (d.scale S + 1) ^ Fintype.card K := by
    simp [T, Fintype.card_piFinset]
  rw [← hc]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro s hs
    obtain ⟨l, hl, rfl⟩ := (d.table_iff _ _).mp hs
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    have h : ((d.state l).2 k : ℝ) ≤ d.scale S := by
      rw [d.clear_denominators hl]
      exact mul_le_of_le_one_right (by positivity) (d.model.render_unit l k).2
    exact_mod_cast h
  · intro x hx y hy eq
    obtain ⟨l, hl, rfl⟩ := (d.table_iff _ _).mp hx
    obtain ⟨t, ht, rfl⟩ := (d.table_iff _ _).mp hy
    exact Prod.ext ((d.denominator hl).trans (d.denominator ht).symm) eq

theorem total_states (S : Finset I) :
    ∑ U ∈ S.powerset, (d.table U).card ≤
      (d.Q + 1) ^ Fintype.card K * ∏ i ∈ S, (1 + d.b i ^ Fintype.card K) := by
  rw [Finset.prod_one_add, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U _
  apply (d.table_card U).trans
  rw [Finset.prod_pow, ← mul_pow, add_mul, one_mul]
  exact Nat.pow_le_pow_left
    (Nat.add_le_add_left (Finset.prod_pos (s := U) fun i _ => d.hb i) _) _

end Codes
end OrderedLayers

