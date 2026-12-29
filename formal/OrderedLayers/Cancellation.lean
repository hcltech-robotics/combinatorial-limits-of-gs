import OrderedLayers.Gaussian
import OrderedLayers.Adaptive

/-!
# Exact cancellation with three distinct colors

Three coincident half-opacity Gaussians can match in one order when the
first is 1/5 red and 4/5 blue. With the same profile and a 1/2,1/2 mix,
the minimum error is 1/16. Geometry alone cannot decide a fixed RGB case.
-/

noncomputable section
namespace OrderedLayers.Gaussian.Cancellation

def color (i k : Fin 3) : ℝ :=
  if i = 0 then (if k = 0 then 1/5 else if k = 2 then 4/5 else 0)
  else if i = 1 then (if k = 0 then 1 else 0)
  else if k = 2 then 1 else 0

variable {a b : ℝ} (g : Shape) (hab : a < b)

def ray : Ray (Fin 3) (Fin 3) where
  density _ := calibrated g a b (1/2)
  color := color
  cont _ := calibrated_cont _ _ _ _
  pos _ := calibrated_nonneg g hab (by norm_num)
  unit i k := by fin_cases i <;> fin_cases k <;> simp +decide only [color] <;> norm_num

def pixel (k : Fin 3) : ℝ := if k = 0 then 7/20 else if k = 2 then 21/40 else 0

theorem isolated (i : Fin 3) : (ray g hab).transAt a b i = 1/2 := by
  change tr (calibrated g a b (1/2)) a b = 1/2
  rw [calibrated_transmission g hab (by norm_num)]
  norm_num

theorem integrated : (ray g hab).target Finset.univ a b = pixel := by
  let r := ray g hab
  have ht : tr (r.total Finset.univ) a b = (1/2)^3 := by
    rw [tr, r.total_depth, ← Finset.sum_neg_distrib, Real.exp_sum]
    change ∏ i : Fin 3, (ray g hab).transAt a b i = _
    simp [isolated]
  funext k
  have hp : ∀ x, r.source Finset.univ k x = r.total Finset.univ x * (pixel k * (8/7)) := by
    intro x
    fin_cases k <;> simp +decide [r,Ray.source,Ray.total,Fin.sum_univ_three,ray,color,pixel] <;> ring
  change radiance (r.total Finset.univ) (r.source Finset.univ k) a b = _
  rw [constant_mix (r.total_cont _) _ _ _ hp,ht]
  ring

theorem ordered :
    ((ray g hab).layers hab.le).render [0,1,2] = pixel := by
  have ht : ∀ i k, ((ray g hab).layers hab.le).a i k = 1/2 := by
    intro i k
    change 1-(ray g hab).transAt a b i = 1/2
    rw [isolated]
    norm_num
  have hc : ((ray g hab).layers hab.le).c = color := rfl
  funext k
  fin_cases k <;> simp +decide only [Model.render_cons,Model.render_nil,Model.over,ht,hc,color,
    pixel,Pi.zero_apply] <;> norm_num

theorem distinct_exact :
    (∀ i j, i ≠ j → (ray g hab).color i ≠ (ray g hab).color j) ∧
    Feasible ((ray g hab).layers hab.le) Finset.univ ((ray g hab).target Finset.univ a b) 0 := by
  constructor
  · intro i j ne he
    have e : color i 0 = color j 0 := congrFun he 0
    fin_cases i <;> fin_cases j <;> first | exact ne rfl | simp +decide [color] at e
  · have ho : IsOrder Finset.univ ([0,1,2] : List (Fin 3)) := by constructor <;> decide
    refine ⟨_,ho,?_⟩
    rw [integrated,ordered]
    intro k
    simp

end OrderedLayers.Gaussian.Cancellation

