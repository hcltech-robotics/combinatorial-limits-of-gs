import OrderedLayers.Robust

/-!
# Completeness with entirely rational tree data

The analytic premise is that enclosures of the input and finite cell
integrals can be certified to arbitrary accuracy. This theorem proves
existence of such enclosures and of rational proof data on every failing
instance. It supplies no external transcendental-function evaluator.
-/

noncomputable section
namespace OrderedLayers.RationalProblem
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
  {a b δ ε η : ℝ} (r : Ray I K)

theorem unit_rat {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (hp : 0 < η) :
    ∃ y : ℚ, (y:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ |x - (y:ℝ)| ≤ η := by
  have he : max 0 (x-η) < min 1 (x+η) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith [h.1,h.2]
  obtain ⟨y,hy,hy'⟩ := exists_rat_btwn he
  rw [max_lt_iff] at hy
  rw [lt_min_iff] at hy'
  exact ⟨y,⟨hy.1,hy'.1⟩,abs_le.mpr (by constructor <;> linarith [hy.2,hy'.2])⟩

omit [DecidableEq I] [Fintype K] in
theorem rounded (hab : a ≤ b) (P : Cut (r.total Finset.univ) δ a b) (ε : ℝ)
    (hd : 0 < δ) (hη : 0 < η) :
    ∃ p : RationalProblem I K, p.Valid ∧
      (∀ i, |r.transAt a b i - p.real.t i| ≤ η) ∧
      (∀ i, Close (r.color i) (p.real.c i) η) ∧ p.Encloses r P ε η η ∧
      ∀ k, P.lo (r.source Finset.univ k) - ε - (Fintype.card I * η + η) - δ/8 ≤ p.real.low k ∧
        p.real.high k ≤ P.hi (r.source Finset.univ k) + ε + (Fintype.card I * η + η) + δ/8 := by
  choose t ht ht' using fun i => unit_rat (r.trans_unit hab i) hη
  choose c hc hc' using fun i k => unit_rat (r.unit i k) hη
  let L := fun k => P.lo (r.source Finset.univ k) - ε - (Fintype.card I * η + η)
  let U := fun k => P.hi (r.source Finset.univ k) + ε + (Fintype.card I * η + η)
  choose lo hl hl' using fun k => exists_rat_btwn (show L k - δ/8 < L k by linarith)
  choose hi hh hh' using fun k => exists_rat_btwn (show U k < U k + δ/8 by linarith)
  exact ⟨⟨t,c,lo,hi⟩,⟨ht,fun i k => ⟨(hc i k).1.le,(hc i k).2.le⟩⟩,ht',hc',
    fun k => ⟨(hl' k).le,(hh k).le⟩,fun k => ⟨(hl k).le,(hh' k).le⟩⟩

def allowance (I : Type) [Fintype I] (d : ℚ) : ℚ := d / (16 * (Fintype.card I + 1 : ℚ))

omit [DecidableEq I] [Fintype K] in
theorem allowance_spec {d : ℚ} (h : 0 < d) :
    0 < (allowance I d : ℝ) ∧
    Fintype.card I * (allowance I d : ℝ) + (allowance I d : ℝ) = (d:ℝ)/16 := by
  have hd : (0:ℝ) < d := by exact_mod_cast h
  unfold allowance
  push_cast
  have hp : (0:ℝ) < Fintype.card I + 1 := by positivity
  constructor
  · positivity
  · field_simp


variable [Nonempty K]

/-- Closed-tolerance impossibility has a proof with rational transmissions,
colors, endpoints, multipliers and error budgets. Actual cut locations and
the evidence for analytic enclosures remain real-valued. -/
theorem rational_refutation_iff (hab : a ≤ b) (ε : ℝ) :
    (¬Feasible (r.layers hab) Finset.univ (r.target Finset.univ a b) ε) ↔
    ∃ d : ℚ, 0 < d ∧ ∃ (P : Cut (r.total Finset.univ) (d:ℝ) a b)
      (p : RationalProblem I K) (tree : Problem.Tree I K),
      p.Valid ∧ (∀ i, |r.transAt a b i - p.real.t i| ≤ (allowance I d : ℝ)) ∧
      (∀ i, Close (r.color i) (p.real.c i) (allowance I d : ℝ)) ∧
      p.Encloses r P ε (allowance I d : ℝ) (allowance I d : ℝ) ∧ p.verify ∅ tree = true := by
  constructor
  · intro hn
    rw [← best_le_iff,not_le] at hn
    obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (sub_pos.mpr hn)
    have hp : 0 < d := by exact_mod_cast hd
    obtain ⟨hη,eq⟩ := allowance_spec (I := I) hp
    obtain ⟨P⟩ := Cut.exists_cut (r.total_cont Finset.univ) hd hab
    obtain ⟨p,hv,ht,hc,he,hs⟩ := rounded r hab P ε hd hη
    have bad : ¬p.real.accepts := by
      intro ha
      obtain ⟨l,hl,hb⟩ := (p.accepts_iff hv).mp ha
      have herm := p.compare r hv hab hη.le hη.le ht hc hl
      have hsmall : Feasible (r.layers hab) Finset.univ (r.target Finset.univ a b)
          (ε + (d:ℝ)/2) := by
        refine ⟨l,hl,fun k => ?_⟩
        have hw := P.width (r.channel Finset.univ k)
        have hl' := P.enclosed (r.channel Finset.univ k)
        have hx := abs_le.mp (herm k)
        have hy : (d:ℝ)/4 * (1 - tr (r.total Finset.univ) a b) ≤ (d:ℝ)/4 :=
          mul_le_of_le_one_right (by positivity) (sub_le_self _ (tr_pos _ _ _).le)
        unfold Ray.target
        rw [abs_le]
        constructor <;> linarith only [hw,hl',hx,hy,hb k,hs k,eq]
      linarith only [best_le_iff.mpr hsmall,hd,hd']
    obtain ⟨tree,check⟩ := (p.real.reject_iff (fun i => (hv.trans i).2.le)).mpr bad
    exact ⟨d,hp,P,p,tree,hv,ht,hc,he,(p.verify_iff _ _).mpr check⟩
  · rintro ⟨d,hd,P,p,tree,hv,ht,hc,he,check⟩
    have hη := (allowance_spec (I := I) hd).1.le
    exact p.robust r hv hab P hη hη ht hc he check

end OrderedLayers.RationalProblem
