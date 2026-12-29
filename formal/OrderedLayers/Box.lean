import OrderedLayers.Hull

/-!
# A finite rational certificate for an infeasible box of linear inequalities

Residuals are of the form b + sum_i x_i A_i and must be nonpositive.
A certificate is a nonnegative linear combination whose minimum on the
box is strictly positive. Compact separation gives necessity. Strictness
allows rational multipliers even for non-rational input data.
-/

noncomputable section
namespace OrderedLayers.Box
variable {I J : Type} [Fintype I] [Fintype J]

structure System (I J : Type) where
  upper : I → ℝ
  bias : J → ℝ
  column : I → J → ℝ

def dot (y z : J → ℝ) : ℝ := ∑ j, y j * z j

namespace System
variable (s : System I J)

def eval (x : I → ℝ) : J → ℝ := s.bias + ∑ i, x i • s.column i
def feasible : Prop := ∃ x ∈ Set.Icc 0 s.upper, s.eval x ≤ 0

def margin (y : J → ℝ) := dot y s.bias + ∑ i, min 0 (s.upper i * dot y (s.column i))

def cert (q : J → ℚ) := 0 < s.margin (fun j => |(q j : ℝ)|)

theorem dual_value (y : J → ℝ) (x : I → ℝ) :
    dot y (s.eval x) = dot y s.bias + ∑ i, x i * dot y (s.column i) := by
  simp only [dot,eval,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lower (y : J → ℝ) {x : I → ℝ} (hx : x ∈ Set.Icc 0 s.upper) :
    s.margin y ≤ dot y (s.eval x) := by
  rw [s.dual_value,margin]
  refine add_le_add le_rfl ?_
  apply Finset.sum_le_sum
  intro i _
  rcases le_total 0 (dot y (s.column i)) with h|h
  · exact (min_le_left _ _).trans (mul_nonneg (hx.1 i) h)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right (hx.2 i) h)

theorem attained (hu : 0 ≤ s.upper) (y : J → ℝ) :
    ∃ x ∈ Set.Icc 0 s.upper, s.margin y = dot y (s.eval x) := by
  let x := fun i => if 0 ≤ dot y (s.column i) then 0 else s.upper i
  have hx : x ∈ Set.Icc 0 s.upper := by
    constructor
    · intro i
      simp only [x,Pi.zero_apply]
      split
      · exact le_rfl
      exact hu i
    · intro i
      unfold x
      split
      · exact hu i
      exact le_rfl
  refine ⟨x,hx,?_⟩
  rw [s.dual_value,margin]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold x
  split
  · rename_i h
    rw [zero_mul,min_eq_left (mul_nonneg (hu i) h)]
  · rename_i h
    rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos (hu i) (le_of_not_ge h))]

theorem sound {q : J → ℚ} (hc : s.cert q) : ¬s.feasible := by
  rintro ⟨x,hx,he⟩
  have h := lt_of_lt_of_le hc (s.lower _ hx)
  apply h.not_ge
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (he j)

omit [Fintype J] in
theorem continuous_eval : Continuous s.eval := by
  unfold eval
  exact continuous_const.add (continuous_finset_sum _ fun i _ =>
    (continuous_apply i).smul continuous_const)

omit [Fintype J] in
theorem affine (x z : I → ℝ) {a b : ℝ} (h : a + b = 1) :
    s.eval (a • x + b • z) = a • s.eval x + b • s.eval z := by
  have hb : a • s.bias + b • s.bias = s.bias := by rw [← add_smul,h,one_smul]
  simp only [eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib,
    smul_add,Finset.smul_sum,smul_smul]
  rw [add_add_add_comm (a • s.bias) _ (b • s.bias),hb]

omit [Fintype J] in
theorem convex_image : Convex ℝ (s.eval '' Set.Icc 0 s.upper) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb hab
  exact ⟨_,convex_Icc (𝕜 := ℝ) _ _ hx hz ha hb hab,s.affine x z hab⟩

theorem strong (hu : 0 ≤ s.upper) (hf : ¬s.feasible) :
    ∃ y : J → ℝ, 0 ≤ y ∧ 0 < s.margin y := by
  classical
  have hd : Disjoint (Set.Iic (0 : J → ℝ)) (s.eval '' Set.Icc 0 s.upper) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    exact hf ⟨x,hx,h⟩
  obtain ⟨f,u,v,hf1,huv,hf2⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic _) isClosed_Iic s.convex_image (isCompact_Icc.image s.continuous_eval) hd
  have h0 := hf1 0 (show (0:J → ℝ) ∈ Set.Iic 0 from Set.mem_Iic.mpr le_rfl)
  rw [map_zero] at h0
  let e : J → J → ℝ := fun j : J => Pi.single j (1:ℝ)
  let y := fun j => f (e j)
  have hy : 0 ≤ y := by
    intro j
    change 0 ≤ f (e j)
    by_contra! hn
    have hmem : (u / f (e j)) • (e j) ∈ Set.Iic (0:J → ℝ) := by
      intro k
      simp only [e,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Pi.zero_apply]
      split
      · rw [mul_one]
        exact (div_neg_of_pos_of_neg h0 hn).le
      · simp
    have he := hf1 _ hmem
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at he
    exact lt_irrefl u he
  have eq (z : J → ℝ) : dot y z = f z := by
    have h : ∑ j, z j • e j = z := by
      ext k
      simp [e,Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← h,map_sum]
    unfold dot
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨y,hy,?_⟩
  obtain ⟨x,hx,he⟩ := s.attained hu y
  rw [he,eq]
  exact (h0.trans huv).trans (hf2 _ ⟨x,hx,rfl⟩)

theorem continuous_margin : Continuous (fun y : J → ℝ => s.margin (fun j => |y j|)) := by
  have h (v : J → ℝ) : Continuous (fun y : J → ℝ => dot (fun j => |y j|) v) :=
    continuous_finset_sum _ fun j _ => (continuous_apply j).abs.mul continuous_const
  exact (h _).add (continuous_finset_sum _ fun i _ =>
    continuous_const.min (continuous_const.mul (h _)))

theorem complete (hu : 0 ≤ s.upper) (hf : ¬s.feasible) : ∃ q, s.cert q := by
  obtain ⟨y,hy,he⟩ := s.strong hu hf
  have hd : DenseRange (fun q : J → ℚ => fun j => (q j : ℝ)) :=
    DenseRange.piMap (f := fun _ => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  have hne : {z : J → ℝ | 0 < s.margin (fun j => |z j|)}.Nonempty := by
    have h : (fun j => |y j|) = y := funext fun j => abs_of_nonneg (hy j)
    exact ⟨y,by simpa only [Set.mem_setOf_eq,h] using he⟩
  exact hd.exists_mem_open (isOpen_lt continuous_const s.continuous_margin) hne

theorem cert_iff (hu : 0 ≤ s.upper) : (∃ q, s.cert q) ↔ ¬s.feasible :=
  ⟨fun ⟨_,h⟩ => s.sound h,s.complete hu⟩

end System
end OrderedLayers.Box
