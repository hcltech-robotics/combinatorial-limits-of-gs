import OrderedLayers.Band
import OrderedLayers.Primal

/-!
# End-to-end certificates from rational Gaussian parameters

One natural number and a rational tree certify strict failure of every
order. On the other side, one natural number and a rational gain vector
certify a strict fit. No transcendental input or real-valued cut is
supplied to either verifier. Equality need not be resolved by refinement.
-/

namespace OrderedLayers.Gaussian.Input
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] (p : Input I K)

def outer (n : ℕ) (ε : ℚ) := p.band n (ε + p.radius n)
def inner (n : ℕ) (ε : ℚ) := p.band n (ε - p.radius n - 1/n)

def refute (ε : ℚ) (n : ℕ) (tree : Problem.Tree I K) : Bool :=
  decide (0 < n) && (p.outer n ε).verify ∅ tree

def attest (ε : ℚ) (n : ℕ) (w : I → ℚ) : Bool :=
  decide (0 < n) && (p.inner n ε).affirm w

variable {n : ℕ} {s : ℚ} {e : ℝ}

omit [Fintype K] in
theorem order_close (hn : 0 < n) (s : ℚ) {l : List I} (hl : IsOrder Finset.univ l) :
    Close ((p.ray.layers zero_le_one).render l)
      ((((p.band n s).flat (p.valid n s)).layers zero_le_one).render l)
      (Fintype.card I * ((p.transLoss:ℝ)/n)) := by
  have h := (p.band n s).compare p.ray (p.valid n s) zero_le_one
    (div_nonneg p.transLoss0 (Nat.cast_nonneg _)) (le_refl 0)
    (p.nominal_pass hn s) (fun i k => by simp [ray,band,RationalProblem.real]) hl
  rwa [add_zero] at h

omit [DecidableEq I] in
theorem radius_eq (n : ℕ) :
    (p.radius n:ℝ) = Fintype.card I * ((p.transLoss:ℝ)/n) + (p.colorLoss:ℝ)/n := by
  simp only [radius,loss,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,
    add_div,mul_div_assoc]

theorem band_contains (hn : 0 < n)
    (h : Feasible (p.ray.layers zero_le_one) Finset.univ (p.ray.target Finset.univ 0 1) e)
    (hs : e + (p.radius n:ℝ) ≤ s) :
    (p.band n s).real.accepts := by
  obtain ⟨l,hl,hc⟩ := h
  rw [(p.band n s).accepts_iff (p.valid n s)]
  refine ⟨l,hl,fun k => ?_⟩
  have h1 := abs_le.mp (p.order_close hn s hl k)
  have h2 := abs_le.mp (p.nominal_color hn k)
  have h3 := abs_le.mp (hc k)
  rw [p.radius_eq] at hs
  change ((((p.foreground k).atEnd n - s:ℚ):ℝ) ≤ _ ∧
    _ ≤ (((p.foreground k).atEnd n + s:ℚ):ℝ))
  rw [Rat.cast_add,Rat.cast_sub]
  constructor <;> linarith only [h1,h2,h3,hs]

theorem band_implies (hn : 0 < n) (h : (p.band n s).real.accepts) :
    Feasible (p.ray.layers zero_le_one) Finset.univ (p.ray.target Finset.univ 0 1)
      ((s:ℝ)+p.radius n) := by
  obtain ⟨l,hl,hc⟩ := ((p.band n s).accepts_iff (p.valid n s)).mp h
  refine ⟨l,hl,fun k => ?_⟩
  have h1 := abs_le.mp (p.order_close hn s hl k)
  have h2 := abs_le.mp (p.nominal_color hn k)
  have h3 := hc k
  change ((((p.foreground k).atEnd n - s:ℚ):ℝ) ≤ _ ∧
    _ ≤ (((p.foreground k).atEnd n + s:ℚ):ℝ)) at h3
  rw [Rat.cast_add,Rat.cast_sub] at h3
  rw [abs_le,p.radius_eq]
  constructor <;> linarith only [h1,h2,h3]

omit [DecidableEq I] in
theorem small_radius {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ 2*(p.radius n:ℝ) + 1/(n:ℝ) < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*(p.loss:ℝ)+1)/δ)
  have hp : (0:ℝ) < n := lt_trans
    (div_pos (by linarith [p.loss0]) hd) hn
  refine ⟨n,by exact_mod_cast hp,?_⟩
  simp only [radius,Rat.cast_div,Rat.cast_natCast,← mul_div_assoc,← add_div]
  rw [div_lt_iff₀ hp,mul_comm δ]
  exact (div_lt_iff₀ hd).mp hn

variable [Nonempty K]

noncomputable def optimum : ℝ :=
  p.ray.optimalError Finset.univ (zero_le_one' ℝ)

theorem optimum_iff (e : ℝ) : p.optimum ≤ e ↔
    Feasible (p.ray.layers zero_le_one) Finset.univ (p.ray.target Finset.univ 0 1) e :=
  best_le_iff

/-- Every whole order fails the closed tolerance iff a finite rational
certificate checks. The only input data are rational shapes, peaks,
colors and tolerance, and the finite types of labels and channels. -/
theorem refute_iff (ε : ℚ) :
    (∃ n tree, p.refute ε n tree = true) ↔ (ε:ℝ) < p.optimum := by
  simp only [refute,Bool.and_eq_true,decide_eq_true_eq,exists_and_left]
  have huv (n : ℕ) : ∀ i, (p.outer n ε).t i ≤ 1 :=
    fun i => ((p.pass i).inside_unit n).2.le
  simp_rw [RationalProblem.rejection_iff _ (huv _)]
  constructor
  · rintro ⟨n,hn,hb⟩
    by_contra! hh
    apply hb
    exact p.band_contains hn ((p.optimum_iff _).mp hh) (by rw [Rat.cast_add])
  · intro h
    obtain ⟨n,hn,hs⟩ := p.small_radius (sub_pos.mpr h)
    refine ⟨n,hn,fun ha => ?_⟩
    have hh := (p.optimum_iff _).mpr (p.band_implies hn ha)
    rw [Rat.cast_add] at hh
    linarith only [hh,hs,show (0:ℝ) < 1 / n by positivity]

/-- The complementary strict inequality also has a rational witness.
At equality neither strict inequality has a certificate. -/
theorem attest_iff (ε : ℚ) :
    (∃ n w, p.attest ε n w = true) ↔ p.optimum < (ε:ℝ) := by
  simp only [attest,Bool.and_eq_true,decide_eq_true_eq,exists_and_left]
  have hv (n : ℕ) : (p.inner n ε).Valid := p.valid n _
  simp_rw [RationalProblem.affirmation_iff _ (hv _)]
  constructor
  · rintro ⟨n,hn,hb⟩
    have hh := (p.optimum_iff _).mpr (p.band_implies hn hb)
    simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at hh
    linarith only [hh,show (0:ℝ) < 1 / n by positivity]
  · intro h
    obtain ⟨n,hn,hs⟩ := p.small_radius (sub_pos.mpr h)
    refine ⟨n,hn,p.band_contains hn ((p.optimum_iff _).mp le_rfl) ?_⟩
    simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    linarith only [hs]

end OrderedLayers.Gaussian.Input

