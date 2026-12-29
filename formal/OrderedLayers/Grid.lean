import OrderedLayers.Basic

/-!
# A finite grid for arbitrary real opacities and colors

The signed radiances in a projection need not be in the unit interval.
The grid is applied to normalized channels before any such projection.
All grid statements here concern exact real rounding.
-/

noncomputable section
namespace OrderedLayers

variable {I K : Type}

structure Grid where
  M : ℕ
  pos : 0 < M

namespace Grid

variable (g : Grid)

def snap (x : ℝ) : ℕ := ⌊x * g.M + 1/2⌋₊
def val (q : K → ℕ) (k : K) : ℝ := (q k : ℝ) / g.M
def half : ℝ := 1 / (2 * g.M)
def radius (S : Finset I) : ℝ := S.card * g.half

theorem realPos : (0 : ℝ) < g.M := by exact_mod_cast g.pos
theorem half_pos : 0 < g.half := by unfold half; have := g.realPos; positivity

theorem snap_le {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) : g.snap x ≤ g.M := by
  have hp := g.realPos
  have ht : 0 ≤ x * (g.M : ℝ) + 1/2 := by have := h.1; positivity
  apply Nat.le_of_lt_succ
  rw [snap, Nat.floor_lt ht, Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_right h.2 hp.le]

theorem snap_err {x : ℝ} (hx : 0 ≤ x) :
    |x - (g.snap x : ℝ) / g.M| ≤ g.half := by
  have hp := g.realPos
  have h := Nat.floor_le (show (0:ℝ) ≤ x * g.M + 1/2 by positivity)
  have j := Nat.lt_floor_add_one (x * g.M + 1/2)
  unfold half snap
  generalize ⌊x * (g.M : ℝ) + 1/2⌋₊ = q at h j ⊢
  rw [abs_le]
  constructor <;> field_simp <;> linarith

def step (m : Model I K) (i : I) (q : K → ℕ) (k : K) : ℕ :=
  g.snap (m.over i (g.val q) k)

def state (m : Model I K) (l : List I) := l.foldr (g.step m) 0

theorem state_le (m : Model I K) (l : List I) (k : K) : g.state m l k ≤ g.M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i t ih =>
    apply g.snap_le
    apply m.over_unit
    exact ⟨by unfold val; positivity, (div_le_one g.realPos).mpr (by exact_mod_cast ih)⟩

theorem step_err (m : Model I K) (i : I) (t : List I) (k : K) :
    |m.render (i :: t) k - g.val (g.state m (i :: t)) k| ≤
    g.half + (1 - m.a i k) * |m.render t k - g.val (g.state m t) k| := by
  let w := g.val (g.state m t)
  have hn : 0 ≤ m.over i w k := add_nonneg (mul_nonneg (m.ha i k).1 (m.hc i k).1)
    (mul_nonneg (sub_nonneg.mpr (m.ha i k).2) (by unfold w val; positivity))
  apply (abs_sub_le _ (m.over i w k) _).trans
  rw [Model.render_cons, Model.over_dist, add_comm g.half]
  exact add_le_add le_rfl (g.snap_err hn)

theorem state_err (m : Model I K) (l : List I) :
    Close (m.render l) (g.val (g.state m l)) ((l.length : ℝ) * g.half) := by
  intro k
  induction l with
  | nil => simp [state, val]
  | cons i t ih =>
    apply (g.step_err m i t k).trans
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm _ g.half]
    have ha : 1 - m.a i k ≤ 1 := sub_le_self _ (m.ha i k).1
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) ha).trans ih)

/-- The depth-independent variant when all layers have opacity at least a. -/
theorem state_err_opaque (m : Model I K) (l : List I) {a : ℝ}
    (ha : 0 < a) (h : ∀ i ∈ l, ∀ k, a ≤ m.a i k) :
    Close (m.render l) (g.val (g.state m l)) (g.half / a) := by
  intro k
  induction l with
  | nil => simp only [Model.render_nil, Pi.zero_apply, state, List.foldr_nil, val,
      Nat.cast_zero, zero_div, sub_self, abs_zero]
           exact div_nonneg g.half_pos.le ha.le
  | cons i t ih =>
    have ht := ih (fun j hj => h j (by simp [hj]))
    have hn := sub_nonneg.mpr (m.ha i k).2
    apply (g.step_err m i t k).trans
    apply (add_le_add (le_refl g.half) (mul_le_mul_of_nonneg_left ht hn)).trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (h i (by simp) k) g.half_pos.le]

variable [DecidableEq I] [Fintype K]

def table (m : Model I K) (S : Finset I) := row (g.step m) 0 S

theorem table_iff (m : Model I K) (S : Finset I) (q : K → ℕ) :
    q ∈ g.table m S ↔ ∃ l, IsOrder S l ∧ g.state m l = q := row_iff _ _ _ _

theorem table_card (m : Model I K) (S : Finset I) :
    (g.table m S).card ≤ (g.M + 1) ^ Fintype.card K := by
  classical
  let T := Fintype.piFinset (fun _ : K => Finset.range (g.M + 1))
  have hc : T.card = (g.M + 1) ^ Fintype.card K := by
    simp [T, Fintype.card_piFinset]
  rw [← hc]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨l, _, rfl⟩ := (g.table_iff _ _ _).mp hq
  exact Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (Nat.lt_succ_of_le (g.state_le m l k))

theorem total_states (m : Model I K) (S : Finset I) :
    ∑ U ∈ S.powerset, (g.table m U).card ≤ 2 ^ S.card * (g.M + 1) ^ Fintype.card K := by
  simpa using Finset.sum_le_card_nsmul S.powerset (fun U => (g.table m U).card)
    ((g.M + 1) ^ Fintype.card K) (fun U _ => g.table_card m U)

end Grid
end OrderedLayers

