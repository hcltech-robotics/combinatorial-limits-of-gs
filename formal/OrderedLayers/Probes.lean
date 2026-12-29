import OrderedLayers.Unsplit

/-!
# From RGB tolerances to mandatory splits

An affine functional of color can act as an approximate indicator of a
label. Its slope gives the cost of channel error. Its residual on each
label is charged only against that label's isolated opacity. Pairs that
cannot occur as singletons in either order give an exclusion certificate.
-/

noncomputable section
namespace OrderedLayers

structure Probe (K : Type) where
  offset : ℝ
  slope : K → ℝ

variable {I K : Type} [Fintype K]
namespace Probe
open Split

def dot (p : Probe K) (v : K → ℝ) := ∑ k, p.slope k * v k
def norm (p : Probe K) := ∑ k, |p.slope k|
def readout (p : Probe K) (x : ℝ) (v : K → ℝ) := p.offset * x + p.dot v

variable (p : Probe K)

theorem close {v y : K → ℝ} {e : ℝ} (h : Close v y e) (x : ℝ) :
    |p.readout x v - p.readout x y| ≤ p.norm * e := by
  rw [readout,readout,add_sub_add_left_eq_sub,dot,dot,← Finset.sum_sub_distrib,norm,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

variable [DecidableEq I]

def residual (c : I → K → ℝ) (i j : I) : ℝ :=
  (if i = j then 1 else 0) - p.readout 1 (c j)

def slack (c : I → K → ℝ) (t : I → ℝ) (S : Finset I) (i : I) :=
  ∑ j ∈ S, |p.residual c i j| * (1 - t j)

def budget (c : I → K → ℝ) (t : I → ℝ) (S : Finset I) (i : I) (e : ℝ) :=
  p.norm * e + p.slack c t S i

theorem identity (c : I → K → ℝ) (w : I → ℝ) (S : Finset I) {i : I} (hi : i ∈ S) :
    w i = p.readout (W w S) (observe c S w) + ∑ j ∈ S, p.residual c i j * w j := by
  have he : p.dot (observe c S w) = ∑ j ∈ S, p.dot (c j) * w j := by
    simp only [dot,observe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [residual,readout,he,W,Finset.mul_sum,sub_mul,ite_mul,one_mul,zero_mul,
    mul_one,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hi]
  ring

theorem interval (c : I → K → ℝ) {S : Finset I} {i : I} (hi : i ∈ S)
    {u w t : I → ℝ} {e : ℝ} (hw : W u S = W w S)
    (hα : ∀ j ∈ S, |u j - w j| ≤ 1 - t j)
    (hc : Close (observe c S u) (observe c S w) e) :
    |u i - w i| ≤ p.budget c t S i e := by
  have hr : |∑ j ∈ S, p.residual c i j * (u j - w j)| ≤ p.slack c t S i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j hj
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hα j hj) (abs_nonneg _)
  have eq : u i - w i =
      p.readout (W w S) (observe c S u) - p.readout (W w S) (observe c S w) +
      ∑ j ∈ S, p.residual c i j * (u j - w j) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    have h := p.identity c u S hi
    rw [hw] at h
    linarith only [h,p.identity c w S hi]
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add (p.close hc _) hr)

end Probe
namespace Ray
open Split
variable {r : Ray I K} {a b e : ℝ} {S U : Finset I}

omit [Fintype K] in
theorem physical_bounds (r : Ray I K) (hab : a ≤ b) {i : I} (hi : i ∈ S) :
    0 ≤ r.weight S a b i ∧ r.weight S a b i ≤ 1 - r.transAt a b i := by
  constructor
  · exact intervalIntegral.integral_nonneg hab fun x _ =>
      mul_nonneg (tr_pos _ _ _).le (r.pos i x)
  · have h := r.weight_antitone (Finset.singleton_subset_iff.mpr hi) hab i
    have he := r.weight_sum {i} a b
    have ht : r.total {i} = r.density i := by ext x; simp [total]
    rw [Finset.sum_singleton,ht] at he
    exact h.trans he.le

variable [DecidableEq I] {L : Stack I}

theorem StackAt.probe (h : r.StackAt S a b L) (hab : a ≤ b)
    (hc : Close (paint r.color L) (r.target S a b) e) (p : Probe K) {i : I} (hi : i ∈ S) :
    |gain i L - r.weight S a b i| ≤ p.budget r.color (r.transAt a b) S i e := by
  have hs : ∀ p ∈ L, p.1 ∈ S := fun p hp => (h.valid p hp).1
  have hu : UnitPieces L := fun p hp => (h.valid p hp).2
  rw [paint_by_gain _ hs, r.target_vector] at hc
  apply p.interval r.color hi (u := fun i => gain i L) _ _ hc
  · unfold W
    rw [sum_gain hs,h.pass,r.weight_sum]
  · intro j hj
    obtain ⟨h0,h1⟩ := gain_bounds hu j
    rw [h.labels j hj] at h1
    obtain ⟨h2,h3⟩ := r.physical_bounds hab hj
    rw [abs_le]
    constructor <;> linarith

/-- Given outer intervals for the physical weights, expand them by the
probe budgets. A clique of pairwise conflicts forces at least |U|−1 splits. -/
theorem StackAt.clique_bound (h : r.StackAt S a b L) (hab : a ≤ b)
    (hp : ∀ i ∈ S, r.transAt a b i < 1)
    (hc : Close (paint r.color L) (r.target S a b) e)
    (sub : U ⊆ S) (p : I → Probe K) (lo hi : I → ℝ)
    (hl : ∀ i ∈ U, lo i + (p i).budget r.color (r.transAt a b) S i e ≤ r.weight S a b i)
    (hu : ∀ i ∈ U, r.weight S a b i + (p i).budget r.color (r.transAt a b) S i e ≤ hi i)
    (bad : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      r.transAt a b i * hi i * (1-r.transAt a b j) < lo j * (1-r.transAt a b i)) :
    S.card + U.card ≤ L.length + 1 := by
  apply bounded_clique (L := L) (fun p hm => (h.valid p hm).2)
    (fun p hm => (h.valid p hm).1) (fun i hm => by rw [h.labels i hm]; exact hp i hm)
    sub (lo := lo) (hi := hi)
  · intro i hm
    have hx := abs_le.mp (h.probe hab hc (p i) (sub hm))
    constructor <;> linarith [hl i hm, hu i hm]
  · intro i hs j ht he
    rw [h.labels i (sub hs), h.labels j (sub ht)]
    exact bad i hs j ht he

/-- In particular any one conflicting pair rules out every whole order. -/
theorem exclude_orders (hab : a ≤ b) (hp : ∀ i ∈ S, r.transAt a b i < 1)
    (sub : U ⊆ S) (hn : 2 ≤ U.card) (p : I → Probe K) (lo hi : I → ℝ)
    (hl : ∀ i ∈ U, lo i + (p i).budget r.color (r.transAt a b) S i e ≤ r.weight S a b i)
    (hu : ∀ i ∈ U, r.weight S a b i + (p i).budget r.color (r.transAt a b) S i e ≤ hi i)
    (bad : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      r.transAt a b i * hi i * (1-r.transAt a b j) < lo j * (1-r.transAt a b i)) :
    ¬ Feasible (r.layers hab) S (r.target S a b) e := by
  rw [← r.within_unsplit hab hp]
  rintro ⟨_,h,hlen,hc⟩
  have hd := h.clique_bound hab hp hc sub p lo hi hl hu bad
  omega

end Ray
end OrderedLayers

