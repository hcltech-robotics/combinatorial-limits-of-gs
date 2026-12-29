import OrderedLayers.Basic

/-!
# A gap construction using rational isolated opacities

Represent a nonempty family of positive integer weights by the rational
opacities s*wᵢ, where A is their sum and s = 1/(8*A²). If the white labels
before the single black label have exactly half the total integer weight,
the prefix transmission is near the midpoint of the empty and full products.
Every unbalanced subset stays quantitatively far from that midpoint.
-/

noncomputable section
namespace OrderedLayers.Balance

variable {I : Type} [DecidableEq I]

theorem product_bounds (z : I → ℝ) (U : Finset I)
    (h : ∀ i ∈ U, z i ∈ Set.Icc (0:ℝ) 1) :
    let A := ∑ i ∈ U, z i
    let P := ∏ i ∈ U, (1-z i)
    0 ≤ P - (1-A) ∧ P - (1-A) ≤ A^2/2 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    dsimp only
    obtain ⟨h0,h1⟩ := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ U, z j ∈ Set.Icc (0:ℝ) 1 :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨hl,hu⟩ := ih hs
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hp := Finset.sum_nonneg (fun j hj => (hs j hj).1)
    have hm := mul_nonneg (sub_nonneg.mpr h1) hl
    have hn := mul_nonneg h0 hl
    constructor
    · linarith [mul_nonneg h0 hp]
    · linarith [sq_nonneg (z i)]

structure Data (I : Type) where
  white : Finset I
  ne : white.Nonempty
  black : I
  fresh : black ∉ white
  w : I → ℕ
  pos : ∀ i ∈ white, 0 < w i

namespace Data
variable (D : Data I)

def A := ∑ i ∈ D.white, D.w i
def s : ℝ := 1 / (8 * (D.A:ℝ)^2)
def z (i : I) : ℝ := D.s * D.w i
def P (U : Finset I) := ∏ i ∈ U, (1-D.z i)
def T := D.P D.white
def scale := (1-D.T) * D.s
def balanced (U : Finset I) := 2 * ∑ i ∈ U, D.w i = D.A
def partition := ∃ U ⊆ D.white, D.balanced U

omit [DecidableEq I] in
theorem A_pos : 0 < D.A :=
  Finset.sum_pos D.pos D.ne

omit [DecidableEq I] in
theorem s_pos : 0 < D.s := by
  have hp := D.A_pos
  unfold s
  positivity

omit [DecidableEq I] in
theorem small : D.s * D.A ≤ 1/8 := by
  have hp : 1 ≤ (D.A:ℝ) := by exact_mod_cast D.A_pos
  have h0 : 0 < (D.A:ℝ) := by linarith
  unfold s
  field_simp
  exact hp

omit [DecidableEq I] in
theorem z_unit {i : I} (hi : i ∈ D.white) : D.z i ∈ Set.Ioo (0:ℝ) 1 := by
  have hw : D.w i ≤ D.A := Finset.single_le_sum (f := D.w) (fun j _ => Nat.zero_le _) hi
  have h0 := D.s_pos
  have h1 := D.pos i hi
  refine ⟨mul_pos h0 (by exact_mod_cast h1),?_⟩
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left
    (show (D.w i:ℝ) ≤ D.A by exact_mod_cast hw) h0.le).trans D.small) (by norm_num)

omit [DecidableEq I] in
theorem T_unit : D.T ∈ Set.Ioo (0:ℝ) 1 := by
  have hp : ∀ i ∈ D.white, 0 < 1 - D.z i := fun i hi => sub_pos.mpr (D.z_unit hi).2
  refine ⟨Finset.prod_pos hp,?_⟩
  simpa [T,P] using Finset.prod_lt_prod_of_nonempty (g := fun _ => (1:ℝ)) hp
    (fun i hi => sub_lt_self _ (D.z_unit hi).1) D.ne

omit [DecidableEq I] in
theorem scale_pos : 0 < D.scale := mul_pos (sub_pos.mpr D.T_unit.2) D.s_pos

theorem approx {U : Finset I} (hu : U ⊆ D.white) :
    let B := ∑ i ∈ U, D.w i
    0 ≤ D.P U - (1 - D.s*B) ∧ D.P U - (1 - D.s*B) ≤ D.s/16 := by
  have he := product_bounds D.z U (fun i hi =>
    ⟨(D.z_unit (hu hi)).1.le,(D.z_unit (hu hi)).2.le⟩)
  have hw : (∑ i ∈ U, D.z i) = D.s * (∑ i ∈ U, D.w i : ℕ) := by
    simp [z,Finset.mul_sum]
  dsimp only at he ⊢
  rw [hw] at he
  refine ⟨he.1,he.2.trans ?_⟩
  have hB : ∑ i ∈ U, D.w i ≤ D.A :=
    Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)
  have h' : ((∑ i ∈ U, D.w i : ℕ):ℝ) ≤ D.A := by exact_mod_cast hB
  have h0 := D.s_pos
  have hm := mul_le_mul_of_nonneg_left h' h0.le
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hp := D.A_pos
  unfold s
  field_simp
  norm_num

def discrepancy (U : Finset I) := (1-D.T) * |D.P U - (1+D.T)/2|

theorem good {U : Finset I} (hu : U ⊆ D.white) (hb : D.balanced U) :
    D.discrepancy U ≤ D.scale / 16 := by
  have hp := D.approx hu
  dsimp only at hp
  have ht : 0 ≤ D.T - (1-D.s*D.A) ∧ D.T - (1-D.s*D.A) ≤ D.s/16 :=
    D.approx (Finset.Subset.refl _)
  have he : 2 * ((∑ i ∈ U, D.w i : ℕ):ℝ) = D.A := by
    unfold balanced at hb
    exact_mod_cast hb
  have h : |D.P U - (1+D.T)/2| ≤ D.s/16 := by
    rw [abs_le]
    constructor <;> linarith [congrArg (D.s * ·) he, D.s_pos]
  rw [discrepancy,scale,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr D.T_unit.2.le)

theorem bad {U : Finset I} (hu : U ⊆ D.white) (hb : ¬ D.balanced U) :
    7 * D.scale / 16 ≤ D.discrepancy U := by
  have hp := D.approx hu
  dsimp only at hp
  have ht : 0 ≤ D.T - (1-D.s*D.A) ∧ D.T - (1-D.s*D.A) ≤ D.s/16 :=
    D.approx (Finset.Subset.refl _)
  have h : 7 * D.s / 16 ≤ |D.P U - (1+D.T)/2| := by
    unfold balanced at hb
    rcases lt_or_gt_of_ne hb with hl|hl
    · have he : 2 * ((∑ i ∈ U, D.w i : ℕ):ℝ) + 1 ≤ D.A := by
        exact_mod_cast (Nat.succ_le_of_lt hl)
      apply le_trans _ (le_abs_self _)
      linarith [mul_le_mul_of_nonneg_left he D.s_pos.le,D.s_pos]
    · have he : (D.A:ℝ) + 1 ≤ 2 * ((∑ i ∈ U, D.w i : ℕ):ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hl)
      apply le_trans _ (neg_le_abs _)
      linarith [mul_le_mul_of_nonneg_left he D.s_pos.le]
  unfold discrepancy scale
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr D.T_unit.2.le)]

end Data
end OrderedLayers.Balance

