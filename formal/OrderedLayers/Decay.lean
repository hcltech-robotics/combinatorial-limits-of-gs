import OrderedLayers.Packet

/-!
# A rational bound for exponential attenuation

For u ≥ 0 use (1 + u/n)^(-n). One step overestimates exp(-u/n)
by at most (u/n)^2. Taking powers of numbers in [0,1] costs at
most n times the one-step error.
-/

namespace OrderedLayers.Packet
open Set
variable {p : Packet} {f : ℝ → ℝ} {a b : ℝ}

theorem decay_side (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ b-a := by
  have he : Real.exp (-a) * (a-b+1) ≤ Real.exp (-b) := by
    calc
      _ ≤ Real.exp (-a) * Real.exp (a-b) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have h := mul_le_of_le_one_right (sub_nonneg.mpr hab)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  linarith only [he,h]

theorem decay_lip (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a-b| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact decay_side ha h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      neg_sub,abs_of_nonneg (sub_nonneg.mpr h)]
    exact decay_side hb h

theorem decay_step (ha : 0 ≤ a) :
    |(1+a)⁻¹ - Real.exp (-a)| ≤ a^2 := by
  have hp : 0 < 1+a := by linarith
  have hu : Real.exp (-a) ≤ (1+a)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hp,add_comm 1]
    exact Real.add_one_le_exp a
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  have h0 : (1+a)⁻¹ ≤ a^2 + (-a+1) := by
    rw [inv_eq_one_div,div_le_iff₀ hp]
    linarith only [pow_nonneg ha 3]
  linarith only [h0,Real.add_one_le_exp (-a)]

theorem decay_power {n : ℕ} (hn : 0 < n) (ha : 0 ≤ a) :
    (n:ℝ) * |((1+a/n)⁻¹)^n - Real.exp (-a)| ≤ a^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq := div_nonneg ha hp.le
  have h1 : |(1+a/n)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < (1+a/n)⁻¹)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have h2 : |Real.exp (-(a/n))| ≤ 1 := by
    rw [Real.abs_exp]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have h3 : max |(1+a/n)⁻¹| |Real.exp (-(a/n))| ^ (n-1) ≤ 1 :=
    pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le h1 h2)
  have he : Real.exp (-a) = Real.exp (-(a/n)) ^ n := by
    rw [← Real.exp_nat_mul, mul_neg,mul_div_cancel₀ _ hp.ne']
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le _ _ n) hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (mul_nonneg (abs_nonneg _) hp.le) h3) hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (decay_step hq) hp.le) hp.le).trans ?_
  apply le_of_eq
  field_simp

def decay (p : Packet) : Packet where
  cap := 1
  slope := p.slope
  loss := (p.cap+p.loss)^2 + p.loss
  atQ n x := ((1 + max (p.atQ n x) 0 / n)⁻¹)^n

theorem Cert.decay (h : p.Cert f) (hf : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) :
    p.decay.Cert (fun x => Real.exp (-f x)) := by
  refine ⟨by simp [Packet.decay],h.slope0,?_,h.cont.neg.rexp,?_,?_,?_⟩
  · simp only [Packet.decay,Rat.cast_add,Rat.cast_pow]
    exact add_nonneg (sq_nonneg _) h.loss0
  · intro x hx
    simp only [Packet.decay,Rat.cast_one,Real.abs_exp]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x hx))
  · intro x hx y hy
    exact (decay_lip (hf x hx) (hf y hy)).trans (h.lip x hx y hy)
  · intro n hn x hx
    have h0 := hf _ (real_unit hx)
    let u := max (p.atQ n x:ℝ) 0
    have u0 : 0 ≤ u := le_max_right _ _
    have hu : u ≤ (p.cap:ℝ) + p.loss :=
      max_le ((le_abs_self _).trans (h.nominal hn hx)) (add_nonneg h.cap0 h.loss0)
    have hd : |u - f x| ≤ |(p.atQ n x:ℝ) - f x| := by
      simpa only [u,max_eq_left h0] using abs_max_sub_max_le_abs (p.atQ n x:ℝ) (f x) 0
    simp only [Packet.decay,Rat.cast_pow,Rat.cast_add,Rat.cast_inv,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_max,Rat.cast_zero,Rat.cast_one]
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (Real.exp (-u)) _) (Nat.cast_nonneg n)).trans ?_
    rw [mul_add]
    exact add_le_add ((decay_power hn u0).trans (pow_le_pow_left₀ u0 hu 2))
      ((mul_le_mul_of_nonneg_left ((decay_lip u0 h0).trans hd)
        (Nat.cast_nonneg _)).trans (h.close n hn x hx))

end OrderedLayers.Packet

