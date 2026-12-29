import OrderedLayers.Merge

/-!
# Three ways to recut a merged pair

A first piece of transmission p and a later piece of transmission ab/p
surround an arbitrary intervening stack of transmission B. The formulas
parametrize the gain of i relative to the front of the first piece.
The central family uses i,j | j,i. The two end families use i | j,i,j
or j,i,j | i. Endpoints with transmission one are simply omitted.
-/

noncomputable section
namespace OrderedLayers.Split

def joint (a b p B : ℝ) := 1-p+B*(p-a*b)
def middle (a b B z : ℝ) := 1-z+B*b*(z-a)
def high (a p B s : ℝ) := 1-p+B*s*(p-a)
def low (a b p B s : ℝ) := s*(1-p/b)+B*(p-a*b)

inductive Recut (a b p B x : ℝ) : Prop
  | mid (z : ℝ) (ha : a ≤ z) (hz : z ≤ 1) (hp : p ≤ z) (hb : b*z ≤ p)
      (eq : middle a b B z = x)
  | upper (s : ℝ) (ha : a ≤ p) (hb : b ≤ s) (hs : s ≤ 1) (eq : high a p B s = x)
  | lower (s : ℝ) (hp : p ≤ b) (hb : b ≤ s) (hs : s ≤ 1) (eq : low a b p B s = x)

variable {a b p B X Y x : ℝ}

theorem Share.divide {z : ℝ} (h : Share a b X Y) (hz : 0 < z) :
    Share a b (X/z) (Y/z) := by
  unfold Share
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h.1 hz.le,div_le_div_of_nonneg_right h.2 hz.le⟩

theorem one_recut (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (h : Share a b (1-a*b) x) :
    ∃ z ∈ Set.Icc a 1, 1-z+b*(z-a) = x := by
  have hp := sub_pos.mpr ((mul_le_of_le_one_right ha.1.le hb.2.le).trans_lt ha.2)
  have h1 := le_of_mul_le_mul_left ((mul_comm _ _).trans_le h.1) hp
  have h2 := le_of_mul_le_mul_left (h.2.trans_eq (mul_comm _ _)) hp
  let F := fun z => 1-z+b*(z-a)
  have hf : Continuous F := (continuous_const.sub continuous_id').add
    (continuous_const.mul (continuous_id'.sub continuous_const))
  have hx : x ∈ Set.Icc (F 1) (F a) := by unfold F; constructor <;> linarith
  exact intermediate_value_Icc' ha.2.le hf.continuousOn hx

theorem recut (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hp : p ∈ Set.Icc (a*b) 1) (hB : B ∈ Set.Icc (0:ℝ) 1)
    (h : Share a b (joint a b p B) x) : Recut a b p B x := by
  have hpos := sub_pos.mpr ((mul_le_of_le_one_right ha.1.le hb.2.le).trans_lt ha.2)
  have ha' := sub_pos.mpr ha.2
  have hb' := sub_pos.mpr hb.2
  have hB' := sub_nonneg.mpr hB.2
  have top : joint a b p B ≤ 1-a*b := by
    unfold joint
    linarith only [mul_nonneg hB' (sub_nonneg.mpr hp.1)]
  have bottom : B*(1-a*b) ≤ joint a b p B := by
    unfold joint
    linarith only [mul_nonneg hB' (sub_nonneg.mpr hp.2)]
  have mid : x ∈ Set.Icc (middle a b B 1) (middle a b B a) := by
    unfold middle
    constructor <;> apply le_of_mul_le_mul_left _ hpos
    · linarith only [h.1,mul_le_mul_of_nonneg_left bottom (mul_nonneg hb.1.le ha'.le)]
    · linarith only [h.2,mul_le_mul_of_nonneg_left top ha'.le]
  have cm : Continuous (middle a b B) :=
    (continuous_const.sub continuous_id').add
      (continuous_const.mul (continuous_id'.sub continuous_const))
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' ha.2.le cm.continuousOn mid
  have hmono := sub_nonneg.mpr (mul_le_one₀ hB.2 hb.1.le hb.2.le)
  by_cases hzp : p ≤ z
  · by_cases hzb : b*z ≤ p
    · exact Recut.mid z hz.1 hz.2 hzp hzb he
    have hp' := (le_of_not_ge hzb).trans (mul_le_of_le_one_right hb.1.le hz.2)
    have ch : Continuous (low a b p B) :=
      (continuous_id'.mul continuous_const).add continuous_const
    have hlo : x ∈ Set.Icc (low a b p B b) (low a b p B 1) := by
      unfold low
      constructor
      · rw [mul_sub,mul_one,mul_div_cancel₀ _ hb.1.ne']
        apply le_of_mul_le_mul_left _ hpos
        have hδ := mul_nonneg (mul_nonneg hB' hb'.le) (sub_nonneg.mpr hp.1)
        have hl := h.1
        unfold joint at hl
        linarith only [hδ,hl]
      · have hz' : p/b ≤ z := (div_le_iff₀ hb.1).mpr (by linarith)
        have hδ := mul_nonneg (sub_nonneg.mpr hz') hmono
        unfold middle at he
        have he' := mul_div_cancel₀ p hb.1.ne'
        linarith only [he,hδ,congrArg (B * ·) he']
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hb.2.le ch.continuousOn hlo
    exact Recut.lower s hp' hs.1 hs.2 eq
  · have hz' := le_of_not_ge hzp
    have ch : Continuous (high a p B) :=
      continuous_const.add ((continuous_const.mul continuous_id').mul continuous_const)
    have hhi : x ∈ Set.Icc (high a p B b) (high a p B 1) := by
      unfold high
      constructor
      · unfold middle at he
        linarith only [he,mul_nonneg (sub_nonneg.mpr hz') hmono]
      · apply le_of_mul_le_mul_left _ hpos
        have hδ := mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr hp.2))
          (mul_nonneg hB' hb'.le)
        have hu := h.2
        unfold joint at hu
        linarith only [hδ,hu]
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hb.2.le ch.continuousOn hhi
    exact Recut.upper s (hz.1.trans hz') hs.1 hs.2 eq

end OrderedLayers.Split

