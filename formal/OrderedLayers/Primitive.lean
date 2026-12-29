import OrderedLayers.Packet

/-!
# Uniform evidence for prefix integrals

A certificate for f with Lipschitz bound L and error E/n gives a
certificate for x ↦ ∫₀ˣ f with error at most (L+E)/n on [0,1].
This rule can be applied again to an integrand containing a prefix integral.
-/

namespace OrderedLayers.Packet
open Set MeasureTheory

variable {p : Packet} {f : ℝ → ℝ}

theorem int_cap {a b B : ℝ} (h : ∀ y ∈ uIoc a b, |f y| ≤ B) :
    |depth f a b| ≤ B * |b-a| := by
  simp only [depth,← Real.norm_eq_abs (∫ x in a..b, f x)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  simpa only [Real.norm_eq_abs] using h

theorem Cert.depth_cap (h : p.Cert f) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |depth f a b| ≤ p.cap * |b-a| :=
  int_cap (fun y hy => h.bound y (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hy)))

theorem Cert.cell (h : p.Cert f) {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hx : x ∈ Icc (0:ℚ) 1) (hy : y ∈ Icc (0:ℚ) 1)
    (hxy : x ≤ y) (hstep : (n:ℚ) * (y-x) ≤ 1) :
    (n:ℝ) * |(p.atQ n x:ℝ) * ((y:ℝ)-x) - depth f x y| ≤
      ((p.slope:ℝ)+p.loss) * ((y:ℝ)-x) := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (x:ℝ) ≤ y := by exact_mod_cast hxy
  have h3 : (n:ℝ) * ((y:ℝ)-x) ≤ 1 := by exact_mod_cast hstep
  have h4 : |depth (fun z => (p.atQ n x:ℝ) - f z) x y| ≤
      (((p.slope:ℝ)+p.loss)/n) * |(y:ℝ)-x| := by
    apply int_cap
    intro z hz
    have hu := uIcc_subset_Icc (real_unit hx) (real_unit hy) (uIoc_subset_uIcc hz)
    rw [uIoc_of_le h2] at hz
    have hz' : (n:ℝ) * |(x:ℝ)-z| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hz.1.le),neg_sub]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hz.2 (le_refl (x:ℝ))) h1.le).trans h3
    rw [le_div_iff₀' h1]
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (f x) _) h1.le).trans ?_
    rw [mul_add,add_comm ((p.slope:ℝ))]
    refine add_le_add (h.close n hn x hx) ?_
    refine (mul_le_mul_of_nonneg_left (h.lip _ (real_unit hx) _ hu) h1.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right h.slope0 hz'
  unfold depth at *
  rw [intervalIntegral.integral_sub intervalIntegrable_const (h.cont.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,mul_comm ((y:ℝ)-x),
    abs_of_nonneg (sub_nonneg.mpr h2)] at h4
  refine (mul_le_mul_of_nonneg_left h4 h1.le).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ h1.ne']

def point (n : ℕ) (x : ℚ) (k : ℕ) : ℚ := k * (x/n)

def area (p : Packet) (n : ℕ) (x : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, p.atQ n (point n x i) * (x/n)

theorem point_end {n : ℕ} (hn : 0 < n) (x : ℚ) : point n x n = x :=
  mul_div_cancel₀ _ (by positivity)

theorem point_succ (n : ℕ) (x : ℚ) (k : ℕ) :
    point n x (k+1) - point n x k = x/n := by
  unfold point
  push_cast
  ring

theorem point_unit {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {x : ℚ} (hx : x ∈ Icc (0:ℚ) 1) :
    point n x k ∈ Icc (0:ℚ) 1 := by
  have h0 := div_nonneg hx.1 (Nat.cast_nonneg n)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h0,?_⟩
  have h1 : point n x k ≤ point n x n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h0
  rw [point_end hn] at h1
  exact h1.trans hx.2

theorem Cert.area_bound (h : p.Cert f) {n : ℕ} (hn : 0 < n) {x : ℚ} (hx : x ∈ Icc (0:ℚ) 1)
    {k : ℕ} (hk : k ≤ n) :
    (n:ℝ) * |(area p n x k:ℝ) - depth f 0 (point n x k)| ≤
      ((p.slope:ℝ)+p.loss) * point n x k := by
  induction k with
  | zero => simp [area,point]
  | succ k ih =>
    have h0 := point_unit hn (Nat.le_of_succ_le hk) hx
    have h1 := point_unit hn hk hx
    have h2 := point_succ n x k
    have h3 := h.cell hn h0 h1
      (sub_nonneg.mp (h2.symm ▸ div_nonneg hx.1 (Nat.cast_nonneg n)))
      (by rw [h2,mul_div_cancel₀ _ (by positivity)]; exact hx.2)
    have h4 : ((point n x (k+1):ℚ):ℝ) - point n x k = (x:ℝ)/n := by exact_mod_cast h2
    rw [h4] at h3
    rw [show area p n x (k+1) = area p n x k + p.atQ n (point n x k) * (x/n)
      by simp [area,Finset.sum_range_succ], Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,
      depth_append h.cont 0 (point n x k) (point n x (k+1)),add_sub_add_comm]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    refine (add_le_add (ih (Nat.le_of_succ_le hk)) h3).trans ?_
    rw [← mul_add,← h4,add_sub_cancel]

def primitive (p : Packet) : Packet where
  cap := p.cap
  slope := p.cap
  loss := p.slope+p.loss
  atQ n x := area p n x n

theorem Cert.primitive (h : p.Cert f) :
    p.primitive.Cert (fun x => depth f 0 x) := by
  refine ⟨h.cap0,h.cap0,?_,intervalIntegral.continuous_primitive
    (fun a b => h.cont.intervalIntegrable a b) 0,?_,?_,?_⟩
  · simpa only [Packet.primitive,Rat.cast_add] using add_nonneg h.slope0 h.loss0
  · intro x hx
    have h0 := h.depth_cap (a := 0) ⟨le_rfl,zero_le_one⟩ hx
    rw [sub_zero,abs_of_nonneg hx.1] at h0
    exact h0.trans (mul_le_of_le_one_right h.cap0 hx.2)
  · intro x hx y hy
    rw [depth_append h.cont 0 y x,add_sub_cancel_left]
    exact h.depth_cap hy hx
  · intro n hn x hx
    have he := h.area_bound hn hx (le_refl n)
    rw [point_end hn] at he
    simp only [Packet.primitive,Rat.cast_add]
    exact he.trans (mul_le_of_le_one_right (add_nonneg h.slope0 h.loss0) (real_unit hx).2)

end OrderedLayers.Packet

