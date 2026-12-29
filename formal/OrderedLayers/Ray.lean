import OrderedLayers.Cells
import OrderedLayers.Decision

/-!
# Linking integrated radiance to a common layer order

The background, if fixed, is suppressed on both sides. Both transmittances
are the product of the isolated transmittances. All channels are normalized.
-/

noncomputable section
namespace OrderedLayers

variable {I K : Type} {a b h : ℝ}

structure Ray (I K : Type) where
  density : I → ℝ → ℝ
  color : I → K → ℝ
  cont : ∀ i, Continuous (density i)
  pos : ∀ i x, 0 ≤ density i x
  unit : ∀ i k, color i k ∈ Set.Icc (0 : ℝ) 1

namespace Ray
variable (r : Ray I K)

def total (S : Finset I) (x : ℝ) := ∑ i ∈ S, r.density i x
def source (S : Finset I) (k : K) (x : ℝ) := ∑ i ∈ S, r.density i x * r.color i k
def target (S : Finset I) (a b : ℝ) (k : K) := radiance (r.total S) (r.source S k) a b

def layers (hab : a ≤ b) : Model I K where
  a i _ := 1 - tr (r.density i) a b
  c := r.color
  ha i _ := ⟨sub_nonneg.mpr (tr_le_one (r.pos i) hab), sub_le_self _ (tr_pos _ _ _).le⟩
  hc := r.unit

theorem total_cont (S : Finset I) : Continuous (r.total S) :=
  continuous_finset_sum S (fun i _ => r.cont i)

theorem total_pos (S : Finset I) (x : ℝ) : 0 ≤ r.total S x :=
  Finset.sum_nonneg fun i _ => r.pos i x

theorem channel (S : Finset I) (k : K) : Channel (r.total S) (r.source S k) where
  cf := r.total_cont S
  cj := continuous_finset_sum S fun i _ => (r.cont i).mul continuous_const
  lo x := Finset.sum_nonneg fun i _ => mul_nonneg (r.pos i x) (r.unit i k).1
  hi x := Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (r.pos i x) (r.unit i k).2

theorem total_depth (S : Finset I) (a b : ℝ) :
    depth (r.total S) a b = ∑ i ∈ S, depth (r.density i) a b :=
  intervalIntegral.integral_finset_sum (fun i _ => (r.cont i).intervalIntegrable _ _)

theorem source_depth (S : Finset I) (a b : ℝ) (k : K) :
    depth (r.source S k) a b = ∑ i ∈ S, depth (r.density i) a b * r.color i k := by
  unfold depth source
  rw [intervalIntegral.integral_finset_sum
    (f := fun i x => r.density i x * r.color i k)
    (fun i _ => ((r.cont i).mul continuous_const).intervalIntegrable a b)]
  simp only [intervalIntegral.integral_mul_const]

theorem background (S : Finset I) (hab : a ≤ b) (k : K) :
    tr (r.total S) a b = ∏ i ∈ S, (1 - (r.layers hab).a i k) := by
  rw [tr, r.total_depth, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp [layers, tr]

def center (S : Finset I) (P : Cut (r.total S) h a b) (k : K) := P.mid (r.source S k)

theorem center_bound (S : Finset I) (P : Cut (r.total S) h a b) :
    Close (r.target S a b) (r.center S P) (h / 8 * (1 - tr (r.total S) a b)) :=
  fun k => P.mid_bound (r.channel S k)

variable [DecidableEq I] [Fintype K] [Nonempty K]

def optimalError (S : Finset I) (hab : a ≤ b) :=
  best (r.layers hab) S (r.target S a b)

theorem combined (S : Finset I) (hab : a ≤ b) (P : Cut (r.total S) h a b)
    (g : Grid) :
    |r.optimalError S hab - g.estimate (r.layers hab) S (r.center S P)| ≤
      g.radius S + h / 8 * (1 - tr (r.total S) a b) := by
  apply g.comparison _ _ _ (r.center_bound S P)
  intro l hl
  simpa only [hl.length_eq, Grid.radius] using g.state_err (r.layers hab) l

/-- Includes error budgets for the input layers and for evaluating the midpoints. -/
theorem combined_perturbed (S : Finset I) (hab : a ≤ b) (P : Cut (r.total S) h a b)
    (g : Grid) (u : Model I K) (v : K → ℝ) {η ξ β : ℝ}
    (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (ha : ∀ i ∈ S, Close ((r.layers hab).a i) (u.a i) η)
    (hc : ∀ i ∈ S, Close (r.color i) (u.c i) ξ)
    (hv : Close (r.center S P) v β) :
    |r.optimalError S hab - g.estimate u S v| ≤
      S.card * η + ξ + g.radius S + (h / 8 * (1 - tr (r.total S) a b) + β) :=
  g.certified (r.layers hab) u S hη hξ ha hc ((r.center_bound S P).trans hv)

/-- No evaluation of the exact volume color occurs in the right-hand test.
A certified cap, cell masses, colors and isolated opacities suffice. -/
theorem impossible_iff (S : Finset I) (hab : a ≤ b) (ε : ℝ) :
    (¬ Feasible (r.layers hab) S (r.target S a b) ε) ↔
    ∃ (g : Grid) (h : ℝ) (_ : 0 < h) (P : Cut (r.total S) h a b),
      ε + (g.radius S + h / 8 * (1 - tr (r.total S) a b)) <
        g.estimate (r.layers hab) S (r.center S P) := by
  rw [← best_le_iff, not_le]
  change ε < r.optimalError S hab ↔ _
  constructor
  · intro gap
    let d := r.optimalError S hab - ε
    have hd : 0 < d := sub_pos.mpr gap
    obtain ⟨g, hg⟩ := Grid.fine S (half_pos hd)
    obtain ⟨P⟩ := Cut.exists_cut (r.total_cont S) hd hab
    refine ⟨g, d, hd, P, ?_⟩
    have ht : d / 8 * (1 - tr (r.total S) a b) ≤ d / 8 :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ (tr_pos _ _ _).le)
    have hb := (abs_le.mp (r.combined S hab P g)).2
    unfold d at *
    linarith
  · rintro ⟨g, h, _, P, fail⟩
    linarith [(abs_le.mp (r.combined S hab P g)).1]

theorem strict_iff (S : Finset I) (hab : a ≤ b) (ε : ℝ) :
    r.optimalError S hab < ε ↔
    ∃ (g : Grid) (h : ℝ) (_ : 0 < h) (P : Cut (r.total S) h a b),
      g.estimate (r.layers hab) S (r.center S P) +
        (g.radius S + h / 8 * (1 - tr (r.total S) a b)) < ε := by
  constructor
  · intro gap
    let d := ε - r.optimalError S hab
    have hd : 0 < d := sub_pos.mpr gap
    obtain ⟨g, hg⟩ := Grid.fine S (half_pos hd)
    obtain ⟨P⟩ := Cut.exists_cut (r.total_cont S) hd hab
    refine ⟨g, d, hd, P, ?_⟩
    have ht : d / 8 * (1 - tr (r.total S) a b) ≤ d / 8 :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ (tr_pos _ _ _).le)
    have hb := (abs_le.mp (r.combined S hab P g)).1
    unfold d at *
    linarith
  · rintro ⟨g, h, _, P, pass⟩
    linarith [(abs_le.mp (r.combined S hab P g)).2]

end Ray
end OrderedLayers

