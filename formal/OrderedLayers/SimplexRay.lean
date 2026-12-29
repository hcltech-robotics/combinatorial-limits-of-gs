import OrderedLayers.Simplex

/-!
# A tight one-to-four order tradeoff for coincident Gaussians

Each of the four labels is calibrated to opacity 1-q. Three emit one unit
of a different primary each, and the fourth emits black. All blend weights
are shared across the three channels. The errors below are in linear RGB.
-/

noncomputable section
namespace OrderedLayers.Simplex
open Gaussian

variable {a b q : ℝ}

def tetra (g : Shape) (hab : a < b) (hq : q ∈ Set.Ioc (0:ℝ) 1) : Ray Label (Fin 3) where
  density _ := calibrated g a b (1-q)
  color i k := if i = k.castSucc then 1 else 0
  cont _ := calibrated_cont _ _ _ _
  pos _ := calibrated_nonneg g hab ⟨sub_nonneg.mpr hq.2, sub_lt_self _ hq.1⟩
  unit _ _ := by split <;> simp

variable (g : Shape) (hab : a < b) (hq : q ∈ Set.Ioc (0:ℝ) 1)

theorem isolated (i : Label) : (tetra g hab hq).transAt a b i = q := by
  change tr (calibrated g a b (1-q)) a b = q
  rw [calibrated_transmission g hab (sub_lt_self _ hq.1)]
  ring

theorem integrated (k : Fin 3) : (tetra g hab hq).target Finset.univ a b k = mean q := by
  let r := tetra g hab hq
  have hj : ∀ x, r.source Finset.univ k x = r.total Finset.univ x * (1/4) := by
    intro x
    simp [Ray.source, Ray.total, r, tetra, Label]
    ring
  have ht : tr (r.total Finset.univ) a b = q^4 := by
    rw [r.background _ hab.le k]
    have h : ∀ i, (1 - (r.layers hab.le).a i k) = q := by
      intro i
      change 1 - (1 - r.transAt a b i) = q
      rw [show r.transAt a b i = q from isolated _ _ _ i]
      ring
    simp [h, Label]
  change radiance (r.total Finset.univ) (r.source Finset.univ k) a b = _
  rw [constant_mix (r.total_cont _) _ _ _ hj, ht, mean]
  ring

theorem ordered (l : List Label) (k : Fin 3) :
    ((tetra g hab hq).layers hab.le).render l k = mass q l k.castSucc := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : ((tetra g hab hq).layers hab.le).a i k = 1-q :=
      congrArg (fun x => 1-x) (isolated g hab hq i)
    rw [Model.render_cons, Model.over, hi, ih, mass]
    change (1-q) * (if i = k.castSucc then (1:ℝ) else 0) +
        (1-(1-q))*mass q l k.castSucc = _
    by_cases he : i = k.castSucc <;> simp [he]

def attainableTwo (r : Ray Label (Fin 3)) (le : a ≤ b) (e : ℝ) :=
  ∃ l l' u v, Valid l ∧ Valid l' ∧ 0 ≤ u ∧ 0 ≤ v ∧ u+v=(1:ℝ) ∧
    Close (fun k => u*(r.layers le).render l k + v*(r.layers le).render l' k)
      (r.target Finset.univ a b) e

def attainableThree (r : Ray Label (Fin 3)) (le : a ≤ b) (e : ℝ) :=
  ∃ l l' l'' u v w, Valid l ∧ Valid l' ∧ Valid l'' ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=(1:ℝ) ∧
    Close (fun k => u*(r.layers le).render l k + v*(r.layers le).render l' k +
      w*(r.layers le).render l'' k) (r.target Finset.univ a b) e

def exactFour (r : Ray Label (Fin 3)) (le : a ≤ b) :=
  ∃ l l' l'' l''', Valid l ∧ Valid l' ∧ Valid l'' ∧ Valid l''' ∧
    ∀ k, ((r.layers le).render l k + (r.layers le).render l' k +
      (r.layers le).render l'' k + (r.layers le).render l''' k)/4 = r.target Finset.univ a b k

theorem physical_one (e : ℝ) :
    (tetra g hab hq).optimalError Finset.univ hab.le ≤ e ↔ mean q - fourth q ≤ e := by
  rw [Ray.optimalError, best_le_iff, ← one_iff (q := q) ⟨hq.1.le, hq.2⟩]
  simp only [Feasible, Close, One, Observed, ordered, integrated, Valid]

theorem physical_two (e : ℝ) :
    attainableTwo (tetra g hab hq) hab.le e ↔ (first q + fourth q)/2 - mean q ≤ e := by
  rw [← two_iff (q := q) ⟨hq.1.le,hq.2⟩]
  simp only [attainableTwo, Close, Two, Observed, mix, ordered, integrated]

theorem physical_three (e : ℝ) (hc : second q ≤ mean q) :
    attainableThree (tetra g hab hq) hab.le e ↔ (mean q - second q)/3 ≤ e := by
  rw [← three_iff (q := q) ⟨hq.1.le,hq.2⟩ hc]
  simp only [attainableThree, Close, Three, Observed, mix3, ordered, integrated]

theorem physical_four : exactFour (tetra g hab hq) hab.le := by
  simpa only [exactFour, ordered, integrated] using four_exact q

/-- Each of the four errors is attainable. In particular three orders do not
always suffice, even with arbitrary nonnegative mixing coefficients. -/
theorem four_thresholds (e : ℝ) :
    let h : (1/4:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
    let r := tetra g hab h
    (r.optimalError Finset.univ hab.le ≤ e ↔ 243/1024 ≤ e) ∧
    (attainableTwo r hab.le e ↔ 135/1024 ≤ e) ∧
    (attainableThree r hab.le e ↔ 21/1024 ≤ e) ∧
    exactFour r hab.le := by
  intro h r
  unfold r
  have hc : second (1/4) ≤ mean (1/4) := by norm_num [mean,second]
  rw [physical_one, physical_two, physical_three _ _ _ _ hc]
  refine ⟨?_, ?_, ?_, physical_four ..⟩ <;> norm_num [first,second,fourth,mean]

end OrderedLayers.Simplex

