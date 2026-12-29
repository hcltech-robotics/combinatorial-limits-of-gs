import OrderedLayers.Raw
import OrderedLayers.Robust

/-!
# Rational bands for a physical Gaussian ray

Keep each nominal transmission strictly inside (0,1) by shrinking its
clipped value towards 1/2. This costs at most 1/n. The resulting upper
and lower bands allow validation using only rational numbers.
-/

namespace OrderedLayers
open Set

namespace Packet

def atEnd (p : Packet) (n : ℕ) : ℚ := p.atQ n 1

def inside (p : Packet) (n : ℕ) : ℚ :=
  (1 + n * min (max (p.atEnd n) 0) 1) / (n+2)

theorem inside_unit (p : Packet) (n : ℕ) : p.inside n ∈ Ioo (0:ℚ) 1 := by
  have h0 : (0:ℚ) ≤ min (max (p.atEnd n) 0) 1 := le_min (le_max_right _ _) zero_le_one
  have h1 : min (max (p.atEnd n) 0) 1 ≤ 1 := min_le_right _ _
  exact ⟨by unfold inside; positivity,(div_lt_one (by positivity : (0:ℚ) < n+2)).mpr
    (by linarith only [mul_le_of_le_one_right (Nat.cast_nonneg n) h1])⟩

variable {p : Packet} {f : ℝ → ℝ} {n : ℕ}

theorem Cert.end_loss (h : p.Cert f) (hn : 0 < n) :
    (n:ℝ) * |(p.atEnd n:ℝ) - f 1| ≤ p.loss := by
  simpa only [atEnd,Rat.cast_one] using h.close n hn 1 ⟨zero_le_one,le_rfl⟩

theorem Cert.inside_loss (h : p.Cert f) (hn : 0 < n) (hu : f 1 ∈ Icc (0:ℝ) 1) :
    (n:ℝ) * |(p.inside n:ℝ) - f 1| ≤ (p.loss:ℝ) + 1 := by
  let u := min (max (p.atEnd n:ℝ) 0) 1
  have he : |u-f 1| ≤ |(p.atEnd n:ℝ)-f 1| := by
    have he := abs_max_sub_max_le_abs (p.atEnd n:ℝ) (f 1) 0
    rw [max_eq_left hu.1] at he
    refine le_trans ?_ he
    rcases le_total (max (p.atEnd n:ℝ) 0) 1 with hq|hq
    · exact le_of_eq (by rw [show u = max (p.atEnd n:ℝ) 0 from min_eq_left hq])
    · rw [show u = 1 from min_eq_right hq,abs_of_nonneg (sub_nonneg.mpr hu.2),
        abs_of_nonneg (sub_nonneg.mpr (hu.2.trans hq))]
      exact sub_le_sub hq le_rfl
  have hd : (n:ℝ) * |u-f 1| ≤ p.loss :=
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans (h.end_loss hn)
  have hu0 := hu.1
  have hu1 := hu.2
  have hs : |1-2*f 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hp : (0:ℝ) < n+2 := by positivity
  have h1 : (p.inside n:ℝ) - f 1 = ((n:ℝ)*(u-f 1) + (1-2*f 1)) / (n+2) := by
    simp only [inside,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,
      Rat.cast_min,Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,u]
    field_simp
    ring
  rw [h1,abs_div,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ n+2 by linarith) (div_nonneg (abs_nonneg _) hp.le)).trans ?_
  rw [mul_div_cancel₀ _ hp.ne']
  refine (abs_add_le _ _).trans (add_le_add ?_ hs)
  rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]

end Packet

namespace Gaussian.Input

variable {I K : Type} [Fintype I] [Fintype K] (p : Input I K)

def transLoss : ℚ := ∑ i, ((p.pass i).loss + 1)

def colorLoss : ℚ := ∑ k, (p.foreground k).loss

def loss : ℚ := Fintype.card I * p.transLoss + p.colorLoss

def radius (n : ℕ) : ℚ := p.loss / n

def band (n : ℕ) (s : ℚ) : RationalProblem I K where
  t i := (p.pass i).inside n
  c := p.color
  low k := (p.foreground k).atEnd n - s
  high k := (p.foreground k).atEnd n + s

omit [Fintype K] in
theorem valid (n : ℕ) (s : ℚ) : (p.band n s).Valid := by
  refine ⟨fun i => ?_, p.ray.unit⟩
  change (((p.pass i).inside n:ℚ):ℝ) ∈ Ioo (0:ℝ) 1
  have hu := (p.pass i).inside_unit n
  exact ⟨by exact_mod_cast hu.1,by exact_mod_cast hu.2⟩

omit [Fintype K] in
theorem transLoss0 : 0 ≤ (p.transLoss:ℝ) := by
  simp only [transLoss,Rat.cast_sum,Rat.cast_add,Rat.cast_one]
  exact Finset.sum_nonneg (fun i _ => add_nonneg (p.cert_pass i).loss0 zero_le_one)

theorem colorLoss0 : 0 ≤ (p.colorLoss:ℝ) := by
  simp only [colorLoss,Rat.cast_sum]
  exact Finset.sum_nonneg (fun k _ => (p.cert_foreground k).loss0)

theorem loss0 : 0 ≤ (p.loss:ℝ) := by
  simp only [loss,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) p.transLoss0) p.colorLoss0

theorem radius0 (n : ℕ) : 0 ≤ (p.radius n:ℝ) := by
  simp only [radius,Rat.cast_div,Rat.cast_natCast]
  exact div_nonneg p.loss0 (Nat.cast_nonneg _)

variable {n : ℕ}

omit [Fintype K] in
theorem nominal_pass (hn : 0 < n) (s : ℚ) (i : I) :
    |p.ray.transAt 0 1 i - (p.band n s).real.t i| ≤ (p.transLoss:ℝ)/n := by
  rw [abs_sub_comm,le_div_iff₀' (by positivity : (0:ℝ)<n)]
  refine ((p.cert_pass i).inside_loss hn (p.ray.trans_unit zero_le_one i)).trans ?_
  simp only [transLoss,Rat.cast_sum,Rat.cast_add,Rat.cast_one]
  exact Finset.single_le_sum (f := fun i => ((p.pass i).loss:ℝ)+1)
    (fun j _ => add_nonneg (p.cert_pass j).loss0 zero_le_one) (Finset.mem_univ i)

theorem nominal_color (hn : 0 < n) (k : K) :
    |((p.foreground k).atEnd n:ℝ) - p.ray.target Finset.univ 0 1 k| ≤ (p.colorLoss:ℝ)/n := by
  rw [le_div_iff₀' (by positivity : (0:ℝ)<n)]
  refine ((p.cert_foreground k).end_loss hn).trans ?_
  simp only [colorLoss,Rat.cast_sum]
  exact Finset.single_le_sum (f := fun k => ((p.foreground k).loss:ℝ))
    (fun j _ => (p.cert_foreground j).loss0) (Finset.mem_univ k)

end Gaussian.Input
end OrderedLayers

