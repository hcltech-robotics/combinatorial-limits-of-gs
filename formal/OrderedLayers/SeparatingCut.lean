import OrderedLayers.Cubic
import OrderedLayers.Weights

/-!
# A single cut for two calibrated layers

Only the two isolated full transmissions and the two transmissions from
the start to a separating cut are needed for this sufficient test.
-/

noncomputable section
namespace OrderedLayers.Ray
open Tones
variable {I K : Type} [DecidableEq I] (r : Ray I K) {a x b : ℝ} {i j : I}

omit [DecidableEq I] in
theorem partial_pass (i : I) (a x b : ℝ) :
    r.transAt a x i * r.transAt x b i = r.transAt a b i :=
  (tr_append (r.cont i) a x b).symm

theorem cut_upper (hne : i ≠ j) (hax : a ≤ x) (hxb : x ≤ b) :
    r.invMass a b i j ≤
      (1-r.transAt a b i)*(1-r.transAt a x j) +
        (r.transAt a x i-r.transAt a b i)*(r.transAt a x j-r.transAt a b j) := by
  have hj : j ∈ ({i,j} : Finset I) := by simp
  have he : tr (r.total {i,j}) a x = r.transAt a x i * r.transAt a x j := by
    rw [r.tr_insert (by simpa using hne)]
    have hs : r.total {j} = r.density j := by ext y; simp [total]
    rw [hs]
    rfl
  have hw : r.weight {i,j} a b j = r.weight {i,j} a x j +
      (r.transAt a x i * r.transAt a x j) * r.weight {i,j} x b j := by
    unfold weight
    rw [radiance_append (r.total_cont _) (r.cont j) a x b,he]
  have h1 := r.isolated_upper hax hj
  have h2 := mul_le_mul_of_nonneg_left (r.isolated_upper hxb hj)
    (mul_nonneg (r.trans_unit hax i).1 (r.trans_unit hax j).1)
  have h3 := congrArg (r.transAt a x i * ·) (r.partial_pass j a x b)
  rw [r.inv_identity hne,hw]
  unfold transAt at *
  linarith only [h1,h2,h3]

theorem cut_lower (hne : i ≠ j) (hax : a ≤ x) (hxb : x ≤ b) :
    (r.transAt a x i-r.transAt a b i)*(1-r.transAt a x j) ≤ r.invMass a b i j := by
  linarith only [r.inv_sum hne a b,r.cut_upper hne.symm hax hxb]

theorem two_exact (hne : i ≠ j) (hab : a ≤ b) (k : K) :
    (r.layers hab).render [i,j] k - r.target {i,j} a b k =
      (r.color i k-r.color j k)*r.invMass a b i j := by
  have he := r.weight_sum {i,j} a b
  have hs : r.total {j} = r.density j := by ext y; simp [total]
  have hi : i ∉ ({j} : Finset I) := by simpa using hne
  rw [Finset.sum_insert hi,Finset.sum_singleton,r.tr_insert hi,hs] at he
  have hw : r.weight {i,j} a b i + r.weight {i,j} a b j =
      1 - r.transAt a b i * r.transAt a b j := he
  rw [r.target_vector,Finset.sum_insert hi,Finset.sum_singleton,r.inv_identity hne]
  change (1-r.transAt a b i)*r.color i k + (1-(1-r.transAt a b i))*
    ((1-r.transAt a b j)*r.color j k + (1-(1-r.transAt a b j))*0) -
      (r.weight {i,j} a b i*r.color i k+r.weight {i,j} a b j*r.color j k) = _
  linarith only [congrArg (r.color i k * ·) hw]

theorem two_distance (hne : i ≠ j) (hab : a ≤ b) (k : K) :
    |(r.layers hab).render [i,j] k - r.target {i,j} a b k| =
      |r.color i k-r.color j k| * r.invMass a b i j := by
  rw [r.two_exact hne hab,abs_mul,abs_of_nonneg (r.inv_nonneg hab i j)]

theorem half_opacity_cut (hne : i ≠ j) (hax : a ≤ x) (hxb : x ≤ b)
    (hi : r.transAt a b i = 1/2) (hj : r.transAt a b j = 1/2)
    (hfront : r.transAt a x i ≤ 501/1000) (hback : 999/1000 ≤ r.transAt a x j) :
    Close ((r.layers (hax.trans hxb)).render [i,j]) (r.target {i,j} a b) (1/1000) := by
  have hu := r.cut_upper hne hax hxb
  rw [hi,hj] at hu
  have ht := (r.trans_unit hax j).2
  have hs := r.pass_prefix i (a := a) hxb
  rw [hi] at hs
  have hh := mul_le_mul_of_nonneg_left (show r.transAt a x j - 1/2 ≤ 1-1/2 by linarith)
    (sub_nonneg.mpr hs)
  have hb : r.invMass a b i j ≤ 1/1000 := by linarith
  intro k
  rw [r.two_distance hne]
  have hc : |r.color i k - r.color j k| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(r.unit i k).1,(r.unit i k).2,(r.unit j k).1,(r.unit j k).2]
  exact (mul_le_of_le_one_left (r.inv_nonneg (hax.trans hxb) i j) hc).trans hb

end OrderedLayers.Ray

