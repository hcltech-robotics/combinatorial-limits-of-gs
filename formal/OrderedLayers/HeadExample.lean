import OrderedLayers.Heads
import OrderedLayers.Gaussian

/-!
# An exact exclusion by conditional scalar sorting

The two bright labels and the dark label are coincident Gaussians.
At isolated opacity 2/5 the exact threshold is 8/375. A dark first label
requires the negative projection. Either bright first label uses the
positive projection. Thus the test is not a single global separation.
-/

noncomputable section
namespace OrderedLayers.Gaussian.HeadsExample
open Tones

variable {a b : ℝ} (g : Shape) (hab : a < b)

def ray : Ray (Fin 3) (Fin 1) where
  density _ := calibrated g a b (2/5)
  color i _ := if i = 0 then 0 else 1
  cont _ := calibrated_cont _ _ _ _
  pos _ := calibrated_nonneg g hab (by norm_num)
  unit _ _ := by split <;> simp

theorem pass (i : Fin 3) : (ray g hab).transAt a b i = 3/5 := by
  change tr (calibrated g a b (2/5)) a b = _
  rw [calibrated_transmission g hab (by norm_num)]
  norm_num

theorem integrated (k : Fin 1) : (ray g hab).target Finset.univ a b k = 196/375 := by
  let r := ray g hab
  have ht : tr (r.total Finset.univ) a b = (3/5)^3 := by
    rw [tr, r.total_depth, ← Finset.sum_neg_distrib,Real.exp_sum]
    change ∏ i : Fin 3, (ray g hab).transAt a b i = _
    norm_num [pass]
  have hc : ∀ x, r.source Finset.univ k x = r.total Finset.univ x * (2/3) := by
    intro x
    simp +decide [r,Ray.source,Ray.total,Fin.sum_univ_three,ray]
    ring
  change radiance (r.total Finset.univ) (r.source Finset.univ k) a b = _
  rw [constant_mix (r.total_cont _) _ _ _ hc,ht]
  norm_num

def plus : Probe (Fin 1) := ⟨0,fun _ => 1⟩
def minus : Probe (Fin 1) := ⟨0,fun _ => -1⟩

theorem heads (e : ℝ) (he : e < 8/375) (i : Fin 3) :
    (ray g hab).rejectsHead Finset.univ a b ((ray g hab).target Finset.univ a b) e i := by
  have hcolor : ∀ i k, (ray g hab).color i k = if i = 0 then 0 else 1 := fun _ _ => rfl
  fin_cases i
  · refine ⟨minus,[1,2],by constructor <;> decide,?_,?_⟩
    · simp +decide [sorted,minus,Probe.dot,hcolor]
    · simp +decide [bias,pass,minus,Probe.dot,Probe.norm,integrated,hcolor]
      linarith
  · refine ⟨plus,[0,2],by constructor <;> decide,?_,?_⟩
    · simp +decide [sorted,plus,Probe.dot,hcolor]
    · simp +decide [bias,pass,plus,Probe.dot,Probe.norm,integrated,hcolor]
      linarith
  · refine ⟨plus,[0,1],by constructor <;> decide,?_,?_⟩
    · simp +decide [sorted,plus,Probe.dot,hcolor]
    · simp +decide [bias,pass,plus,Probe.dot,Probe.norm,integrated,hcolor]
      linarith

theorem sharp (e : ℝ) :
    let r := ray g hab
    Feasible (r.layers hab.le) Finset.univ (r.target Finset.univ a b) e ↔ 8/375 ≤ e := by
  intro r
  constructor
  · intro good
    by_contra! he
    have hv : Close (r.target Finset.univ a b) (r.target Finset.univ a b) 0 := by
      intro k
      simp
    exact r.exclude_by_head hab.le Finset.univ_nonempty hv
      (fun i _ => by rw [add_zero]; exact heads g hab e he i) good
  · intro he
    have ho : IsOrder Finset.univ ([1,0,2] : List (Fin 3)) := by constructor <;> decide
    refine ⟨_,ho,fun k => ?_⟩
    have ha : ∀ i k, (r.layers hab.le).a i k = 2/5 := by
      intro i _
      change 1 - (ray g hab).transAt a b i = _
      rw [pass]
      norm_num
    have hc : ∀ i k, (r.layers hab.le).c i k = if i = 0 then 0 else 1 := fun _ _ => rfl
    have ht : r.target Finset.univ a b k = 196/375 := integrated g hab k
    simp +decide [Model.over,ha,hc,ht]
    rw [abs_le]
    constructor <;> linarith

end OrderedLayers.Gaussian.HeadsExample

