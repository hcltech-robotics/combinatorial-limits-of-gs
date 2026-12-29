import OrderedLayers.Checker
import OrderedLayers.CellProof

/-!
# Sound rejection under input and cell uncertainty

Nominal transmissions and colors may be rational approximations. The
rounding error of each transmission is charged once. The uniform color
error is charged only once over a whole order. Enlarging every measured
interval by these terms yields a sound test with a purely rational tree.
-/

noncomputable section
namespace OrderedLayers.RationalProblem
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K] (p : RationalProblem I K)

structure Valid (p : RationalProblem I K) : Prop where
  trans : ∀ i, p.real.t i ∈ Set.Ioo (0:ℝ) 1
  color : ∀ i k, p.real.c i k ∈ Set.Icc (0:ℝ) 1

/-- The uniform density is a device to use the arbitrary-target theorem.
The only property needed here is that its layer has the requested opacity. -/
def flat (h : p.Valid) : Ray I K where
  density i _ := -Real.log (p.real.t i)
  color := p.real.c
  cont _ := continuous_const
  pos i _ := neg_nonneg.mpr (Real.log_nonpos (h.trans i).1.le (h.trans i).2.le)
  unit := h.color

omit [DecidableEq I] [Fintype I] [Fintype K] in
theorem flat_depth (h : p.Valid) (i : I) :
    depth ((p.flat h).density i) 0 1 = -Real.log (p.real.t i) := by
  simp [depth,flat]

omit [DecidableEq I] [Fintype I] [Fintype K] in
theorem flat_t (h : p.Valid) : (p.flat h).transAt 0 1 = p.real.t := by
  funext i
  rw [Ray.transAt,tr,p.flat_depth h,neg_neg,Real.exp_log (h.trans i).1]

omit [Fintype K] in
theorem accepts_iff (h : p.Valid) : p.real.accepts ↔
    ∃ l, IsOrder Finset.univ l ∧
      ∀ k, p.real.low k ≤ ((p.flat h).layers (zero_le_one' ℝ)).render l k ∧
        ((p.flat h).layers (zero_le_one' ℝ)).render l k ≤ p.real.high k := by
  have hp : ∀ i, 0 < depth ((p.flat h).density i) 0 1 := by
    intro i
    rw [p.flat_depth h]
    exact neg_pos.mpr (Real.log_neg (h.trans i).1 (h.trans i).2)
  rw [← (p.flat h).band_iff (zero_le_one' ℝ) hp]
  simp only [Ray.band,p.flat_t]
  rfl

variable (r : Ray I K) {a b δ ε η ξ : ℝ}

omit [Fintype K] in
theorem compare (h : p.Valid) (hab : a ≤ b) (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (ht : ∀ i, |r.transAt a b i - p.real.t i| ≤ η)
    (hc : ∀ i, Close (r.color i) (p.real.c i) ξ)
    {l : List I} (hl : IsOrder Finset.univ l) :
    Close ((r.layers hab).render l) (((p.flat h).layers (zero_le_one' ℝ)).render l)
      (Fintype.card I * η + ξ) := by
  have ha (i : I) (_ : i ∈ l) :
      Close ((r.layers hab).a i) (((p.flat h).layers (zero_le_one' ℝ)).a i) η := by
    intro k
    change |(1 - r.transAt a b i) - (1 - (p.flat h).transAt 0 1 i)| ≤ η
    rw [p.flat_t,sub_sub_sub_cancel_left,abs_sub_comm]
    exact ht i
  have he := perturb (r.layers hab) ((p.flat h).layers (zero_le_one' ℝ))
    l hη hξ ha (fun i _ => hc i)
  simpa only [hl.length_eq,Finset.card_univ] using he

def Encloses (P : Cut (r.total Finset.univ) δ a b) (ε η ξ : ℝ) :=
  ∀ k, p.real.low k ≤ P.lo (r.source Finset.univ k) - ε - (Fintype.card I * η + ξ) ∧
    P.hi (r.source Finset.univ k) + ε + (Fintype.card I * η + ξ) ≤ p.real.high k

theorem robust (h : p.Valid) (hab : a ≤ b) (P : Cut (r.total Finset.univ) δ a b)
    (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (ht : ∀ i, |r.transAt a b i - p.real.t i| ≤ η)
    (hc : ∀ i, Close (r.color i) (p.real.c i) ξ)
    (he : p.Encloses r P ε η ξ)
    {tree : Problem.Tree I K} (hv : p.verify ∅ tree = true) :
    ¬Feasible (r.layers hab) Finset.univ (r.target Finset.univ a b) ε := by
  have hn := (p.real.reject_iff (fun i => (h.trans i).2.le)).mp
    ⟨tree,(p.verify_iff _ _).mp hv⟩
  rintro ⟨l,hl,hf⟩
  apply hn
  rw [p.accepts_iff h]
  refine ⟨l,hl,fun k => ?_⟩
  have hp := abs_le.mp (p.compare r h hab hη hξ ht hc hl k)
  have h0 := abs_le.mp (hf k)
  unfold Ray.target at h0
  have h1 := P.enclosed (r.channel Finset.univ k)
  constructor <;> linarith only [hp,h0,h1,he k]

end OrderedLayers.RationalProblem
