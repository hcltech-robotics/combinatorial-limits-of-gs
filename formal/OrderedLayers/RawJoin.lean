import OrderedLayers.Certificates
import OrderedLayers.Join

/-!
# From raw Gaussian data to disjoint keys

For strict comparisons there is a finite precision at which the
half-order test on nominal rational bands settles the physical decision.
The balanced set-size bound is independent of the required precision.
-/

noncomputable section
namespace OrderedLayers.Gaussian.Input
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] (p : Input I K)

def centre (n : ℕ) (k : K) : ℝ := (p.foreground k).atEnd n
def nominal (n : ℕ) (s : ℚ) : Model I K := ((p.band n s).flat (p.valid n s)).layers zero_le_one

omit [Fintype K] in
theorem nominal_iff (n : ℕ) (s : ℚ) :
    (p.band n s).real.accepts ↔ Feasible (p.nominal n s) Finset.univ (p.centre n) s := by
  rw [(p.band n s).accepts_iff (p.valid n s)]
  unfold Feasible Close
  refine exists_congr (fun l => and_congr_right fun _ => forall_congr' fun j => ?_)
  change (((p.foreground j).atEnd n - s:ℚ):ℝ) ≤ (p.nominal n s).render l j ∧
    (p.nominal n s).render l j ≤ (((p.foreground j).atEnd n + s:ℚ):ℝ) ↔ _
  rw [Rat.cast_add,Rat.cast_sub,centre,abs_le]
  constructor <;> intro he <;> constructor <;> linarith only [he]

def disjoint (n : ℕ) (s : ℚ) : Prop :=
  let S := (Finset.univ : Finset I)
  let k := S.card / 2
  let h := Nat.clog 2 (S.card-k).factorial
  let m := p.nominal n s
  ∀ U ∈ S.powersetCard k,
    Disjoint (m.rightKeys S U h) (m.leftKeys S U h (p.centre n) s)

theorem disjoint_iff (n : ℕ) (s : ℚ) : p.disjoint n s ↔ ¬ (p.band n s).real.accepts := by
  rw [p.nominal_iff]
  exact ((p.nominal n s).balanced Finset.univ (p.centre n) s).1.symm

variable [Nonempty K]

theorem all_fail_keys (ε : ℚ) :
    (ε:ℝ) < p.optimum ↔ ∃ n : ℕ, 0 < n ∧ p.disjoint n (ε+p.radius n) := by
  rw [← p.refute_iff]
  simp only [refute,Bool.and_eq_true,decide_eq_true_eq,exists_and_left,outer]
  refine exists_congr (fun n => and_congr_right fun _ => ?_)
  rw [p.disjoint_iff]
  exact RationalProblem.rejection_iff _ (fun i => ((p.pass i).inside_unit n).2.le)

theorem strict_fit_keys (ε : ℚ) :
    p.optimum < (ε:ℝ) ↔ ∃ n : ℕ, 0 < n ∧ ¬p.disjoint n (ε-p.radius n-1/n) := by
  rw [← p.attest_iff]
  simp only [attest,Bool.and_eq_true,decide_eq_true_eq,exists_and_left,inner]
  refine exists_congr (fun n => and_congr_right fun _ => ?_)
  rw [p.disjoint_iff,not_not]
  exact RationalProblem.affirmation_iff _ (p.valid n _)

end OrderedLayers.Gaussian.Input

