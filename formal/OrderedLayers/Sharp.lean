import OrderedLayers.Probes
import OrderedLayers.Features
import OrderedLayers.Gaussian

/-!
# A worst case for every number of labels and measured components

Use k different unit channel vectors and one black label, all coincident
with isolated opacity 3/4. Other labels are weak black Gaussians, each
strictly positive. The k+1 distinguished labels form a conflict clique
even at a positive RGB tolerance. This lower bound matches the universal
piece bound for k = min(d,n-1).
-/

noncomputable section
namespace OrderedLayers.Sharp
open Gaussian Split

abbrev Index (k x : ℕ) := Option (Fin k) ⊕ Fin x

def distinguished (k x : ℕ) : Finset (Index k x) :=
  Finset.univ.image Sum.inl

theorem distinguished_card (k x : ℕ) : (distinguished k x).card = k+1 := by
  rw [distinguished, Finset.card_image_of_injective _ Sum.inl_injective]
  simp

theorem total_card (k x : ℕ) : (Finset.univ : Finset (Index k x)).card = k+1+x := by
  simp [Index]

def allowance (k : ℕ) : ℝ := 1 / (8*((k:ℝ)+1))
def faint (k x : ℕ) : ℝ := allowance k / ((x:ℝ)+1)
def tolerance (k d : ℕ) : ℝ := allowance k / ((d:ℝ)+1)

theorem allowance_pos (k : ℕ) : 0 < allowance k := by unfold allowance; positivity

theorem scaled (k : ℕ) : ((k:ℝ)+1) * allowance k = 1/8 := by
  unfold allowance
  field_simp

theorem allowance_bound (k : ℕ) : allowance k ≤ 1/8 := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (allowance_pos k).le
  linarith [scaled k]

theorem tolerance_pos (k d : ℕ) : 0 < tolerance k d := by
  unfold tolerance allowance
  positivity

theorem tolerance_bound (k d : ℕ) : d * tolerance k d ≤ allowance k := by
  have h : ((d:ℝ)+1) * tolerance k d = allowance k := mul_div_cancel₀ _ (by positivity)
  linarith [tolerance_pos k d]

theorem faint_pos (k x : ℕ) : 0 < faint k x := tolerance_pos k x

theorem faint_bound (k x : ℕ) : x * faint k x ≤ allowance k := tolerance_bound k x

variable {k d x : ℕ} {a b : ℝ}

def opacity : Index k x → ℝ
  | .inl _ => 3/4
  | .inr _ => faint k x

theorem opacity_unit (i : Index k x) : opacity i ∈ Set.Ioo (0:ℝ) 1 := by
  cases i with
  | inl j => norm_num [opacity]
  | inr j =>
    have h : ((x:ℝ)+1) * faint k x = allowance k := mul_div_cancel₀ _ (by positivity)
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (faint_pos k x).le
    exact ⟨faint_pos k x,by rw [opacity]; linarith [allowance_bound k]⟩

def color (h : k ≤ d) : Index k x → Fin d → ℝ
  | .inl (some j) => fun c => if Fin.castLEEmb h j = c then 1 else 0
  | _ => fun _ => 0

def decoder (h : k ≤ d) : Index k x → Probe (Fin d)
  | .inl none => ⟨1,fun _ => -1⟩
  | .inl (some j) => ⟨0,fun c => if Fin.castLEEmb h j = c then 1 else 0⟩
  | .inr _ => ⟨0,fun _ => 0⟩

theorem decoder_norm (h : k ≤ d) (i : Option (Fin k)) :
    (decoder (x := x) h (.inl i)).norm ≤ d := by
  have hsum : ∑ c, |(decoder (x := x) h (.inl i)).slope c| ≤ ∑ _c : Fin d, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro c _
    cases i with
    | none => simp [decoder]
    | some j => simp [decoder]; split <;> norm_num
  simpa [Probe.norm] using hsum

theorem decoder_exact (h : k ≤ d) (i j : Option (Fin k)) :
    (decoder (x := x) h (.inl i)).residual (color (x := x) h) (.inl i) (.inl j) = 0 := by
  cases i <;> cases j <;>
    simp [Probe.residual,Probe.readout,Probe.dot,decoder,color,mul_ite]

theorem decoder_weak (h : k ≤ d) (i : Option (Fin k)) (j : Fin x) :
    |(decoder (x := x) h (.inl i)).residual (color (x := x) h) (.inl i) (.inr j)| ≤ 1 := by
  cases i <;> simp [Probe.residual,Probe.readout,Probe.dot,decoder,color]

def ray (g : Shape) (hab : a < b) (h : k ≤ d) (x : ℕ) : Ray (Index k x) (Fin d) where
  density i := calibrated g a b (opacity i)
  color := color h
  cont _ := calibrated_cont _ _ _ _
  pos i := calibrated_nonneg g hab ⟨(opacity_unit i).1.le,(opacity_unit i).2⟩
  unit i c := by
    cases i with
    | inr => simp [color]
    | inl j =>
      cases j with
      | none => simp [color]
      | some i => simp [color]; split <;> simp

variable (g : Shape) (hab : a < b) (h : k ≤ d) (x : ℕ)

theorem pass (i : Index k x) : (ray g hab h x).transAt a b i = 1 - opacity i :=
  calibrated_transmission g hab (opacity_unit i).2

theorem pass_lt (i : Index k x) : (ray g hab h x).transAt a b i < 1 := by
  rw [pass]
  exact sub_lt_self _ (opacity_unit i).1

theorem positive_depth (i : Index k x) : 0 < depth ((ray g hab h x).density i) a b :=
  neg_lt_zero.mp (Real.exp_lt_one_iff.mp (pass_lt g hab h x i))

theorem valid_inputs (i : Index k x) :
    ∃ α ∈ Set.Ioo (0:ℝ) 1, (ray g hab h x).density i = calibrated g a b α :=
  ⟨_,opacity_unit i,rfl⟩

theorem budget_bound (i : Option (Fin k)) :
    let r := ray g hab h x
    (decoder (x := x) h (.inl i)).budget r.color (r.transAt a b) Finset.univ (.inl i)
      (tolerance k d) ≤ 2 * allowance k := by
  intro r
  let p := decoder (x := x) h (.inl i)
  have hs : p.slack r.color (r.transAt a b) Finset.univ (.inl i) ≤ allowance k := by
    unfold Probe.slack
    rw [Fintype.sum_sum_type]
    have hm : ∀ j : Option (Fin k), p.residual r.color (.inl i) (.inl j) = 0 :=
      fun j => decoder_exact (x := x) h i j
    simp only [hm, abs_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have he : ∑ j : Fin x, |p.residual r.color (.inl i) (.inr j)| *
        (1-r.transAt a b (.inr j)) ≤ ∑ _j : Fin x, faint k x := by
      apply Finset.sum_le_sum
      intro j _
      have eq : 1-r.transAt a b (.inr j) = faint k x := by
        unfold r
        rw [pass, sub_sub_cancel,opacity]
      rw [eq]
      exact mul_le_of_le_one_left (faint_pos k x).le (decoder_weak h i j)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact he.trans (faint_bound k x)
  have hd := mul_le_mul_of_nonneg_right (decoder_norm (x := x) h i) (tolerance_pos k d).le
  rw [Probe.budget,two_mul]
  exact add_le_add (hd.trans (tolerance_bound k d)) hs

def common := (ray g hab h x).weight Finset.univ a b (.inl none)

theorem same (i : Option (Fin k)) :
    (ray g hab h x).weight Finset.univ a b (.inl i) = common g hab h x := rfl

theorem absorption :
    3/4 ≤ 1 - tr ((ray g hab h x).total Finset.univ) a b := by
  let r := ray g hab h x
  let i : Index k x := .inl none
  have hp : ∀ j, 0 < r.transAt a b j := fun j => tr_pos _ _ _
  have ht : tr (r.total Finset.univ) a b = ∏ j, r.transAt a b j := by
    rw [tr,r.total_depth,← Finset.sum_neg_distrib,Real.exp_sum]
    rfl
  have he := Finset.prod_le_one (s := Finset.univ.erase i) (f := r.transAt a b)
    (fun j _ => (hp j).le) (fun j _ => (pass_lt g hab h x j).le)
  have hi : r.transAt a b i = 1/4 := by
    unfold r i
    rw [pass,opacity]
    norm_num
  change 3/4 ≤ 1 - tr (r.total Finset.univ) a b
  rw [ht,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hi]
  linarith

theorem common_lower : 5 * allowance k ≤ common g hab h x := by
  let r := ray g hab h x
  have he : ∑ j : Fin x, r.weight Finset.univ a b (.inr j) ≤ ∑ _j : Fin x, faint k x := by
    apply Finset.sum_le_sum
    intro j _
    have hh := (r.physical_bounds hab.le (Finset.mem_univ (.inr j))).2
    simpa only [r, pass, sub_sub_cancel,opacity] using hh
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have ht := r.weight_sum Finset.univ a b
  rw [Fintype.sum_sum_type] at ht
  have hm : ∀ j : Option (Fin k), r.weight Finset.univ a b (.inl j) = common g hab h x :=
    same g hab h x
  simp only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add_one] at ht
  have hs : 3/4 ≤ 1 - tr (r.total Finset.univ) a b := absorption g hab h x
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  linarith only [hs,ht,he,faint_bound k x,allowance_bound k,scaled k]

theorem lower {L : Stack (Index k x)}
    (hl : (ray g hab h x).StackAt Finset.univ a b L)
    (hc : Close (paint (ray g hab h x).color L) ((ray g hab h x).target Finset.univ a b)
      (tolerance k d)) :
    k+1+x+k ≤ L.length := by
  let m := common g hab h x
  let r := ray g hab h x
  have bound : ∀ i ∈ distinguished k x,
      (decoder h i).budget r.color (r.transAt a b) Finset.univ i (tolerance k d) ≤
        2 * allowance k ∧ r.weight Finset.univ a b i = m ∧ r.transAt a b i = 1/4 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    refine ⟨budget_bound g hab h x j,same g hab h x j,?_⟩
    unfold r
    rw [pass,opacity]
    norm_num
  have result : (Finset.univ : Finset (Index k x)).card + (distinguished k x).card ≤ L.length + 1 := by
    apply hl.clique_bound hab.le (fun i _ => pass_lt g hab h x i) hc (Finset.subset_univ _)
      (decoder h) (fun _ => m - 2 * allowance k) (fun _ => m + 2 * allowance k)
    · intro i hi
      obtain ⟨hs,hw,_⟩ := bound i hi
      unfold r at *
      linarith
    · intro i hi
      obtain ⟨hs,hw,_⟩ := bound i hi
      unfold r at *
      linarith
    · intro i hi j hj _
      have ht : 5 * allowance k ≤ m := common_lower g hab h x
      obtain ⟨_,_,ei⟩ := bound i hi
      obtain ⟨_,_,ej⟩ := bound j hj
      unfold r at ei ej
      rw [ei,ej]
      linarith [allowance_pos k]
  rw [total_card, distinguished_card] at result
  omega

/-- Worst-case piece count when both the number of labels and the number
of observed channels are fixed. All inputs have strictly positive depth. -/
theorem sharp_for_all (n d : ℕ) (hn : 0 < n) :
    let k := min (n-1) d
    let x := n - (k+1)
    let r := ray g hab (min_le_right (n-1) d) x
    let S := (Finset.univ : Finset (Index k x))
    S.card = n ∧
    (∀ i, ∃ α ∈ Set.Ioo (0:ℝ) 1, r.density i = calibrated g a b α) ∧
    0 < tolerance k d ∧
    (∃ L, r.StackAt S a b L ∧ paint r.color L = r.target S a b ∧
      L.length = min (n+d) (2*n-1)) ∧
    (∀ L, r.StackAt S a b L → Close (paint r.color L) (r.target S a b) (tolerance k d) →
      min (n+d) (2*n-1) ≤ L.length) := by
  intro k x r S
  have hn' : k+1+x = n := by unfold x k; omega
  have hcard : S.card = n := (total_card k x).trans hn'
  have opt : k+1+x+k = min (n+d) (2*n-1) := by rw [hn']; unfold k; omega
  have hp : ∀ i ∈ S, 0 < depth (r.density i) a b :=
    fun i _ => positive_depth g hab (min_le_right (n-1) d) x i
  have ne : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hn)
  obtain ⟨L,hs,hc,hl⟩ := r.optimal_count ne hab.le hp
  rw [hcard,Fintype.card_fin] at hl
  have lb : ∀ L, r.StackAt S a b L → Close (paint r.color L) (r.target S a b)
      (tolerance k d) → min (n+d) (2*n-1) ≤ L.length := by
    rw [← opt]
    exact fun _ => lower g hab (min_le_right (n-1) d) x
  have exactColor : Close (paint r.color L) (r.target S a b) (tolerance k d) := by
    intro j
    rw [hc,sub_self,abs_zero]
    exact (tolerance_pos k d).le
  exact ⟨hcard,valid_inputs g hab (min_le_right (n-1) d) x,tolerance_pos k d,
    ⟨L,hs,hc,le_antisymm hl (lb L hs exactColor)⟩,lb⟩

end OrderedLayers.Sharp

