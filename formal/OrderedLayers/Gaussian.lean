import OrderedLayers.Pair

/-!
# Real Gaussian profiles and a complete RGB counterexample

A Gaussian is normalized on the specified finite ray before scaling it to its
isolated opacity. No error-function or floating-point approximation is assumed.
-/

noncomputable section
namespace OrderedLayers.Gaussian

structure Shape where
  μ : ℝ
  s : ℝ
  width : 0 < s

def bell (g : Shape) (x : ℝ) := Real.exp (-(((x - g.μ) / g.s)^2) / 2)

theorem bell_pos (g : Shape) (x : ℝ) : 0 < bell g x := Real.exp_pos _

theorem bell_cont (g : Shape) : Continuous (bell g) :=
  (((((continuous_id'.sub continuous_const).div_const g.s).pow 2).neg).div_const 2).rexp

variable {a b : ℝ}

theorem positive_mass (g : Shape) (hab : a < b) : 0 < depth (bell g) a b :=
  intervalIntegral.intervalIntegral_pos_of_pos ((bell_cont g).intervalIntegrable _ _) (bell_pos g) hab

def calibrated (g : Shape) (a b α x : ℝ) :=
  (-Real.log (1-α) / depth (bell g) a b) * bell g x

theorem calibrated_cont (g : Shape) (a b α : ℝ) : Continuous (calibrated g a b α) :=
  continuous_const.mul (bell_cont g)

theorem calibrated_nonneg (g : Shape) (hab : a < b) {α : ℝ} (hα : α ∈ Set.Ico (0:ℝ) 1)
    (x : ℝ) : 0 ≤ calibrated g a b α x :=
  mul_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hα.2.le)
      (sub_le_self _ hα.1))) (positive_mass g hab).le) (bell_pos g x).le

theorem calibrated_pos (g : Shape) (hab : a < b) {α : ℝ} (hα : α ∈ Set.Ioo (0:ℝ) 1)
    (x : ℝ) : 0 < calibrated g a b α x :=
  mul_pos (div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hα.2) (sub_lt_self _ hα.1)))
    (positive_mass g hab)) (bell_pos g x)

theorem calibrated_transmission (g : Shape) (hab : a < b) {α : ℝ} (hα : α < 1) :
    tr (calibrated g a b α) a b = 1-α := by
  have he : depth (calibrated g a b α) a b = -Real.log (1-α) := by
    unfold calibrated depth
    rw [intervalIntegral.integral_const_mul]
    exact div_mul_cancel₀ _ (positive_mass g hab).ne'
  rw [tr, he, neg_neg, Real.exp_log (sub_pos.mpr hα)]

namespace Example

/-- Red, blue and their midpoint purple. -/
def sign (i : Fin 3) : ℝ := if i.val = 0 then 1 else if i.val = 1 then -1 else 0
def center (k : Fin 3) : ℝ := if k = 1 then 0 else 1/2
def offset (k : Fin 3) : ℝ := if k.val = 0 then 1/2 else if k.val = 2 then -(1/2) else 0

/-- g describes the coincident extremes, f can be any neutral Gaussian. -/
def scene (g f : Shape) (hab : a < b) {α γ : ℝ}
    (ha : α ∈ Set.Ico (0:ℝ) 1) (hg : γ ∈ Set.Ico (0:ℝ) 1) : Ray (Fin 3) (Fin 3) where
  density i := if i = 2 then calibrated f a b γ else calibrated g a b α
  color i k := center k + offset k * sign i
  cont i := by split <;> apply calibrated_cont
  pos i x := by
    split
    · exact calibrated_nonneg f hab hg x
    · exact calibrated_nonneg g hab ha x
  unit i k := by fin_cases i <;> fin_cases k <;> norm_num [sign, center, offset]

theorem order : IsOrder Finset.univ ([2,0,1] : List (Fin 3)) := by
  constructor
  · decide
  · ext i
    fin_cases i <;> simp

theorem exact_error (g f : Shape) (hab : a < b) {α γ : ℝ}
    (ha : α ∈ Set.Ico (0:ℝ) 1) (hg : γ ∈ Set.Ico (0:ℝ) 1) :
    (scene g f hab ha hg).optimalError Finset.univ hab.le = (1-γ)*α^2/2 := by
  let r := scene g f hab ha hg
  have h0 : r.transAt a b 0 = 1-α := calibrated_transmission g hab ha.2
  have h2 : r.transAt a b 2 = 1-γ := calibrated_transmission f hab hg.2
  have h := r.pair_and_neutrals sign [2] 0 1 order hab.le center offset
    (fun _ _ => rfl) (D := 1/2)
    (by intro k; fin_cases k <;> norm_num [offset])
    ⟨0, by norm_num [offset]⟩
    (by intro i; fin_cases i <;> norm_num [sign, show (2:Fin 3).val = 2 from rfl])
    (by intro i hi; simp at hi; subst i; norm_num [sign, show (2:Fin 3).val = 2 from rfl])
    (by norm_num [sign, show (2:Fin 3).val = 2 from rfl]) (by norm_num [sign, show (2:Fin 3).val = 2 from rfl]) (by rfl)
  rw [Tones.prod_cons, Tones.prod_nil, h2, h0] at h
  rw [show scene g f hab ha hg = r from rfl, h]
  ring

theorem hull_contains (g f : Shape) (hab : a < b) {α γ : ℝ}
    (ha : α ∈ Set.Ico (0:ℝ) 1) (hg : γ ∈ Set.Ico (0:ℝ) 1) (k : Fin 3) :
    let r := scene g f hab ha hg
    ((r.layers hab.le).render [2,0,1] k + (r.layers hab.le).render [2,1,0] k)/2 =
      r.target Finset.univ a b k := by
  exact (scene g f hab ha hg).prefix_midpoint sign [2] 0 1 order hab.le center offset
    (fun _ _ => rfl) (by intro i hi; simp at hi; subst i; norm_num [sign, show (2:Fin 3).val = 2 from rfl])
    (by norm_num [sign, show (2:Fin 3).val = 2 from rfl]) (by norm_num [sign, show (2:Fin 3).val = 2 from rfl]) (by rfl) k

/-- Each isolated opacity is one half. Exactly one sixteenth of per-channel
error is both necessary and attainable for any two Gaussian shapes. -/
theorem threshold (g f : Shape) (hab : a < b) (ε : ℝ) :
    let h : (1/2:ℝ) ∈ Set.Ico (0:ℝ) 1 := by norm_num
    let r := scene g f hab h h
    Feasible (r.layers hab.le) Finset.univ (r.target Finset.univ a b) ε ↔ 1/16 ≤ ε := by
  intro h r
  rw [← best_le_iff]
  change r.optimalError Finset.univ hab.le ≤ ε ↔ _
  unfold r
  rw [exact_error]
  norm_num

end Example
end OrderedLayers.Gaussian

