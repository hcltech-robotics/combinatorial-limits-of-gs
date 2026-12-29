import OrderedLayers.Ray
import OrderedLayers.Tones

/-!
# From the two attained endpoints to the actual RGB error on a ray

The scalar coordinate s places each radiance at center + s * offset.
The center and offset are vectors and the order must serve every channel.
-/

noncomputable section
namespace OrderedLayers
open Tones
variable {I K : Type} {a b : ℝ}

theorem order_perm [DecidableEq I] {S : Finset I} {l u : List I}
    (hl : IsOrder S l) : IsOrder S u ↔ u.Perm l := by
  constructor
  · intro hu
    apply (List.perm_ext_iff_of_nodup hu.1 hl.1).mpr
    intro i
    rw [← List.mem_toFinset, ← List.mem_toFinset (l := l), hu.2, hl.2]
  · intro p
    refine ⟨p.symm.nodup hl.1, ?_⟩
    rw [← hl.2]
    ext i
    simp only [List.mem_toFinset, p.mem_iff]

namespace Ray
variable (r : Ray I K) (s : I → ℝ)

def transAt (a b : ℝ) (i : I) := tr (r.density i) a b

theorem trans_unit (hab : a ≤ b) (i : I) :
    r.transAt a b i ∈ Set.Icc (0:ℝ) 1 := ⟨(tr_pos _ _ _).le, tr_le_one (r.pos i) hab⟩

def signedSource (S : Finset I) (x : ℝ) := ∑ i ∈ S, r.density i x * s i

def signedTarget (S : Finset I) (a b : ℝ) :=
  radiance (r.total S) (r.signedSource s S) a b

theorem affine_volume (S : Finset I) (a b : ℝ) (u v : K → ℝ)
    (hc : ∀ i k, r.color i k = u k + v k * s i) (k : K) :
    r.target S a b k = (1 - tr (r.total S) a b) * u k + v k * r.signedTarget s S a b := by
  have hj : Continuous (r.signedSource s S) :=
    continuous_finset_sum S fun i _ => (r.cont i).mul continuous_const
  have h1 : Continuous (fun x => tr (r.total S) a x * r.total S x * u k) :=
    ((tr_cont (r.total_cont S) _).mul (r.total_cont S)).mul continuous_const
  have h2 : Continuous (fun x => v k * (tr (r.total S) a x * r.signedSource s S x)) :=
    continuous_const.mul ((tr_cont (r.total_cont S) _).mul hj)
  rw [← absorbed (r.total_cont S)]
  unfold target signedTarget radiance
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.intervalIntegrable a b) (h2.intervalIntegrable a b)]
  apply intervalIntegral.integral_congr
  intro x _
  have eq : r.source S k x = r.total S x * u k + v k * r.signedSource s S x := by
    unfold source total signedSource
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc]
    ring
  change tr (r.total S) a x * r.source S k x =
    tr (r.total S) a x * r.total S x * u k + v k * (tr (r.total S) a x * r.signedSource s S x)
  rw [eq]
  ring

theorem affine_layers (hab : a ≤ b) (u v : K → ℝ)
    (hc : ∀ i k, r.color i k = u k + v k * s i) (l : List I) (k : K) :
    (r.layers hab).render l k =
      (1 - prod (r.transAt a b) l) * u k + v k * bias (r.transAt a b) s l := by
  induction l with
  | nil => simp [bias]
  | cons i l ih =>
    rw [Model.render_cons, Model.over, ih, prod_cons, bias]
    simp only [layers, transAt, hc]
    ring

theorem zero_target (S : Finset I) (a b : ℝ) (hz : ∀ x, r.signedSource s S x = 0) :
    r.signedTarget s S a b = 0 := by
  simp [signedTarget, radiance, hz]

variable [DecidableEq I]

theorem trans_product {S : Finset I} {l : List I} (hl : IsOrder S l) (a b : ℝ) :
    prod (r.transAt a b) l = tr (r.total S) a b := by
  unfold prod
  rw [← List.prod_toFinset _ hl.1, hl.2, tr, total_depth, ← Finset.sum_neg_distrib,
    Real.exp_sum]
  rfl

theorem channel_error {S : Finset I} {l : List I} (hl : IsOrder S l) (hab : a ≤ b)
    (u v : K → ℝ) (hc : ∀ i k, r.color i k = u k + v k * s i) (k : K) :
    |(r.layers hab).render l k - r.target S a b k| =
    |v k| * |bias (r.transAt a b) s l - r.signedTarget s S a b| := by
  rw [r.affine_layers s hab u v hc, r.affine_volume s S a b u v hc,
      r.trans_product hl, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]

variable [Fintype K] [Nonempty K]

/-- An exact formula under an explicit, testable interval condition. -/
theorem three_tone {S : Finset I} {l : List I} (hl : IsOrder S l) (hab : a ≤ b)
    (u v : K → ℝ) (hc : ∀ i k, r.color i k = u k + v k * s i)
    {D : ℝ} (hd : ∀ k, |v k| ≤ D) (hd' : ∃ k, |v k| = D)
    (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0)
    {p n : ℝ} (hp : Peak (r.transAt a b) s l 1 p) (hn : Peak (r.transAt a b) s l (-1) n)
    (hleft : leftEdge (r.transAt a b) s l n ≤ r.signedTarget s S a b)
    (hright : r.signedTarget s S a b ≤ rightEdge (r.transAt a b) s l p) :
    r.optimalError S hab =
      D * min (r.signedTarget s S a b - leftEdge (r.transAt a b) s l n)
        (rightEdge (r.transAt a b) s l p - r.signedTarget s S a b) := by
  obtain ⟨k₀, hk⟩ := hd'
  have hD : 0 ≤ D := hk ▸ abs_nonneg _
  obtain ⟨⟨w, hw, he⟩, hall⟩ := best_inside _ _ (r.trans_unit hab) hs l hp hn hleft hright
  apply le_antisymm
  · have hwo := (order_perm hl).mpr hw
    refine best_le_iff.mpr ⟨w, hwo, fun k => ?_⟩
    rw [r.channel_error s hwo hab u v hc, ← he]
    exact mul_le_mul_of_nonneg_right (hd k) (abs_nonneg _)
  · obtain ⟨w', hw', e⟩ := best_le_iff.mp (le_refl (r.optimalError S hab))
    specialize e k₀
    rw [r.channel_error s hw' hab u v hc, hk] at e
    exact (mul_le_mul_of_nonneg_left
      (hall ⟨w', (order_perm hl).mp hw', rfl⟩) hD).trans e

end Ray

namespace Tones

theorem balanced_edge {p Q Z : ℝ} (hz : Z ∈ Set.Icc (0:ℝ) 1)
    (h : 0 ≤ 1 - 2*p + p*Q) :
    edge p Q Q Z = Z * (1-Q) * (1-2*p+Q) := by
  unfold edge
  rw [min_eq_left]
  · ring
  · linarith [mul_nonneg (sub_nonneg.mpr hz.2) h]

/-- Two orders sharing an entire neutral prefix have opposite scores.
Their midpoint cannot be separated by any linear functional. -/
theorem straddle (t s : I → ℝ) (z p n : List I)
    (hz : ∀ i ∈ z, s i = 0) (hp : ∀ i ∈ p, s i = 1) (hn : ∀ i ∈ n, s i = -1)
    (eq : prod t p = prod t n) :
    (z ++ (p ++ n)).Perm (z ++ (n ++ p)) ∧
    bias t s (z ++ (p ++ n)) = prod t z * (1 - prod t p)^2 ∧
    bias t s (z ++ (n ++ p)) = -(prod t z * (1 - prod t p)^2) := by
  refine ⟨List.perm_append_comm.append_left _, ?_, ?_⟩ <;>
    rw [bias_append, bias_append, flat_bias t s hz, flat_bias t s hp, flat_bias t s hn, eq] <;>
    ring

end Tones

/-- In the symmetric case with sufficiently opaque extremes the result
simplifies to a product. Signs may be assigned to an arbitrary RGB segment. -/
theorem Ray.balanced (r : Ray I K) (s : I → ℝ) [DecidableEq I] [Fintype K] [Nonempty K]
    {S : Finset I} {l : List I} (hl : IsOrder S l) (hab : a ≤ b)
    (u v : K → ℝ) (hc : ∀ i k, r.color i k = u k + v k * s i)
    {D : ℝ} (hd : ∀ k, |v k| ≤ D) (hd' : ∃ k, |v k| = D)
    (hs : ∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0)
    {p Q : ℝ} (hp : Peak (r.transAt a b) s l 1 p) (hn : Peak (r.transAt a b) s l (-1) p)
    (hQ : part (r.transAt a b) s 1 l = Q)
    (hQ' : part (r.transAt a b) s (-1) l = Q)
    (hy : r.signedTarget s S a b = 0)
    (h : 0 ≤ 1 - 2*p + p*Q) :
    r.optimalError S hab =
      D * (part (r.transAt a b) s 0 l * (1-Q) * (1-2*p+Q)) := by
  let t := r.transAt a b
  have ht := r.trans_unit hab
  have hz := part_unit t s ht 0 l
  have hq : Q ∈ Set.Icc (0:ℝ) 1 := hQ ▸ part_unit t s ht 1 l
  obtain ⟨i, _, _, ei⟩ := hp.1
  have hpp : p ≤ 1 := ei ▸ (ht i).2
  have e : 0 ≤ 1-2*p+Q := by linarith [mul_le_of_le_one_left hq.1 hpp]
  have nn := mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hq.2)) e
  have he := balanced_edge hz h
  have er : rightEdge t s l p = part t s 0 l * (1-Q) * (1-2*p+Q) := by
    unfold rightEdge
    rw [show part t s 1 l = Q from hQ, show part t s (-1) l = Q from hQ', he]
  have el : leftEdge t s l p = -(part t s 0 l * (1-Q) * (1-2*p+Q)) := by
    unfold leftEdge
    rw [show part t s 1 l = Q from hQ, show part t s (-1) l = Q from hQ', he]
  have hl' : leftEdge t s l p ≤ r.signedTarget s S a b := by rw [el, hy]; exact neg_nonpos.mpr nn
  have hr' : r.signedTarget s S a b ≤ rightEdge t s l p := by rw [er, hy]; exact nn
  rw [r.three_tone s hl hab u v hc hd hd' hs hp hn hl' hr', hy]
  change D * min (0 - leftEdge t s l p) (rightEdge t s l p - 0) = _
  rw [el, er, sub_zero, zero_sub, neg_neg, min_self]

end OrderedLayers

