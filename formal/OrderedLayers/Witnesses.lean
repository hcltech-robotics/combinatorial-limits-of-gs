import OrderedLayers.Spectrum

/-!
# Attaining every lower bound by explicit transmissions

These are identities in a real parameter q with 0 < q < 1. No numerical
solver or enumeration is used. The final seven pieces form a palindrome
of labels and preserve every individual contribution.
-/

noncomputable section
namespace OrderedLayers.Simplex.Spectrum
open Split

def s3 (q : ℝ) := 1 + q + q^2
def s4 (q : ℝ) := 1 + q + q^2 + q^3

def p5 (q : ℝ) := s4 q / (2+q+q^2)
def u6 (q : ℝ) := s4 q * (2+q) / ((3+q) * s3 q)
def v6 (q : ℝ) := s3 q / (2+q)
def u7 (q : ℝ) := 3 * s4 q / (4 * s3 q)
def v7 (q : ℝ) := 2 * s3 q / (3 * (1+q))
def w7 (q : ℝ) := (1+q) / 2

def stack5 (q : ℝ) : Stack Label :=
  [(0,p5 q),(1,q),(2,q),(3,q),(0,q/p5 q)]

def stack6 (q : ℝ) : Stack Label :=
  [(0,u6 q),(1,v6 q),(2,q),(3,q),(1,q/v6 q),(0,q/u6 q)]

def stack7 (q : ℝ) : Stack Label :=
  [(0,u7 q),(1,v7 q),(2,w7 q),(3,q),(2,q/w7 q),(1,q/v7 q),(0,q/u7 q)]

variable {q : ℝ}

theorem parts (hq : q ∈ Set.Ioo (0:ℝ) 1) {u : ℝ} (h : q < u ∧ u < 1) :
    0 < u ∧ u < 1 ∧ 0 < q/u ∧ q/u < 1 := by
  have hu := hq.1.trans h.1
  exact ⟨hu,h.2,div_pos hq.1 hu,(div_lt_one hu).mpr h.1⟩

theorem p5_valid (hq : q ∈ Set.Ioo (0:ℝ) 1) : q < p5 q ∧ p5 q < 1 := by
  have hp := hq.1
  have hu := sub_pos.mpr hq.2
  unfold p5 s4
  rw [lt_div_iff₀ (by positivity),div_lt_one (by positivity)]
  constructor
  · linarith
  · linarith [show 0 < (1-q)*(1+q+q^2) by positivity]

theorem u6_valid (hq : q ∈ Set.Ioo (0:ℝ) 1) : q < u6 q ∧ u6 q < 1 := by
  have hp := hq.1
  have hu := sub_pos.mpr hq.2
  unfold u6 s4 s3
  rw [lt_div_iff₀ (by positivity),div_lt_one (by positivity)]
  constructor
  · linarith [show 0 < (1-q)*(q^2+2*q+2) by positivity]
  · linarith [show 0 < (1-q)*(q^3+3*q^2+2*q+1) by positivity]

theorem v6_valid (hq : q ∈ Set.Ioo (0:ℝ) 1) : q < v6 q ∧ v6 q < 1 := by
  have hp := hq.1
  have hu := sub_pos.mpr hq.2
  unfold v6 s3
  rw [lt_div_iff₀ (by positivity),div_lt_one (by positivity)]
  constructor
  · linarith
  · linarith [show 0 < (1-q)*(1+q) by positivity]

theorem u7_valid (hq : q ∈ Set.Ioo (0:ℝ) 1) : q < u7 q ∧ u7 q < 1 := by
  have hp := hq.1
  have hu := sub_pos.mpr hq.2
  unfold u7 s4 s3
  rw [lt_div_iff₀ (by positivity),div_lt_one (by positivity)]
  constructor
  · linarith [show 0 < (1-q)*(q^2+2*q+3) by positivity]
  · linarith [show 0 < (1-q)*(3*q^2+2*q+1) by positivity]

theorem v7_valid (hq : q ∈ Set.Ioo (0:ℝ) 1) : q < v7 q ∧ v7 q < 1 := by
  have hp := hq.1
  have hu := sub_pos.mpr hq.2
  unfold v7 s3
  rw [lt_div_iff₀ (by positivity),div_lt_one (by positivity)]
  constructor
  · linarith [show 0 < (1-q)*(q+2) by positivity]
  · linarith [show 0 < (1-q)*(2*q+1) by positivity]

theorem w7_valid (hq : q ∈ Set.Ioo (0:ℝ) 1) : q < w7 q ∧ w7 q < 1 := by
  unfold w7
  constructor <;> linarith [hq.2]

theorem fit5 (hq : q ∈ Set.Ioo (0:ℝ) 1) : fits q (stack5 q) := by
  obtain ⟨hp,hp',hpr,hpr'⟩ := parts hq (p5_valid hq)
  refine ⟨?_,?_,?_⟩
  · simp [UnitPieces,stack5,hp,hp',hpr,hpr',hq.1,hq.2]
  · simp only [stack5,through_cons,through_nil]
    field_simp
  · intro i
    fin_cases i <;> simp +decide only [stack5,remain_cons,remain_nil,if_true,if_false,one_mul,mul_one,
      mul_div_cancel₀ _ hp.ne']

theorem fit6 (hq : q ∈ Set.Ioo (0:ℝ) 1) : fits q (stack6 q) := by
  obtain ⟨hu,hu',hur,hur'⟩ := parts hq (u6_valid hq)
  obtain ⟨hv,hv',hvr,hvr'⟩ := parts hq (v6_valid hq)
  refine ⟨?_,?_,?_⟩
  · simp [UnitPieces,stack6,hu,hu',hur,hur',hv,hv',hvr,hvr',hq.1,hq.2]
  · simp only [stack6,through_cons,through_nil]
    field_simp
  · intro i
    fin_cases i <;> simp +decide only [stack6,remain_cons,remain_nil,if_true,if_false,one_mul,mul_one,
      mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hv.ne']

theorem fit7 (hq : q ∈ Set.Ioo (0:ℝ) 1) : fits q (stack7 q) := by
  obtain ⟨hu,hu',hur,hur'⟩ := parts hq (u7_valid hq)
  obtain ⟨hv,hv',hvr,hvr'⟩ := parts hq (v7_valid hq)
  obtain ⟨hw,hw',hwr,hwr'⟩ := parts hq (w7_valid hq)
  refine ⟨?_,?_,?_⟩
  · simp [UnitPieces,stack7,hu,hu',hur,hur',hv,hv',hvr,hvr',hw,hw',hwr,hwr',hq.1,hq.2]
  · simp only [stack7,through_cons,through_nil]
    field_simp
  · intro i
    fin_cases i <;> simp +decide only [stack7,remain_cons,remain_nil,if_true,if_false,one_mul,mul_one,
      mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hv.ne',mul_div_cancel₀ _ hw.ne']

theorem color5 (hq : q ∈ Set.Ioo (0:ℝ) 1) (k : Fin 3) :
    gains (stack5 q) k.castSucc =
      (if k = 2 then q else 1) * (4*mean q / (2+q+q^2)) := by
  have h0 := hq.1
  fin_cases k <;> simp +decide only [stack5,gains,gain,if_true,if_false,mul_zero,
    add_zero,zero_add,p5,s4,mean] <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
theorem color6 (hq : q ∈ Set.Ioo (0:ℝ) 1) (k : Fin 3) :
    gains (stack6 q) k.castSucc = 4*mean q/(3+q) := by
  have h0 := hq.1
  fin_cases k <;> simp +decide only [stack6,gains,gain,if_true,if_false,mul_zero,
    add_zero,zero_add,u6,v6,s3,s4,mean] <;> field_simp <;> ring

set_option maxHeartbeats 1200000 in
theorem color7 (hq : q ∈ Set.Ioo (0:ℝ) 1) (k : Label) :
    gains (stack7 q) k = mean q := by
  have h0 := hq.1
  fin_cases k <;> simp +decide only [stack7,gains,gain,if_true,if_false,mul_zero,
    add_zero,zero_add,u7,v7,w7,s3,s4,mean] <;> field_simp <;> ring

theorem five_upper (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    Observed q (five q) (gains (stack5 q)) := by
  have h0 := hq.1
  have h1 := hq.2
  have hm : 0 ≤ mean q := div_nonneg
    (sub_nonneg.mpr (pow_le_one₀ h0.le h1.le)) (by norm_num)
  let t := 4*mean q/(2+q+q^2)
  have hp : 0 ≤ t := by unfold t; positivity
  have he : t * (2+q+q^2) = 4*mean q := div_mul_cancel₀ _ (by positivity)
  have ht : q*t ≤ t := mul_le_of_le_one_left hp h1.le
  have hb : 2*mean q ≤ (1+q)*t := by
    have h := mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr h1.le)) hp
    linarith
  intro k
  rw [color5 hq, abs_le]
  change -(t-mean q) ≤ (if k = 2 then q else 1)*t - mean q ∧
    (if k = 2 then q else 1)*t - mean q ≤ t-mean q
  split <;> constructor <;> linarith

theorem six_upper (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    Observed q (six q) (gains (stack6 q)) := by
  have h0 := hq.1
  have hm : 0 ≤ mean q := div_nonneg
    (sub_nonneg.mpr (pow_le_one₀ h0.le hq.2.le)) (by norm_num)
  have hn : mean q ≤ 4*mean q/(3+q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_of_le_one_right hm hq.2.le]
  intro k
  rw [color6 hq, abs_of_nonneg (sub_nonneg.mpr hn)]
  exact le_rfl

theorem seven_upper (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    Observed q 0 (gains (stack7 q)) := by
  intro k
  rw [color7 hq,sub_self,abs_zero]

end OrderedLayers.Simplex.Spectrum

