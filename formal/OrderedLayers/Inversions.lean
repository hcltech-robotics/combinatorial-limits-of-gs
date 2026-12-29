import OrderedLayers.Support

/-!
# Pairwise inversions in continuous transport

For an order putting i before j, the inversion mass is the probability
that the first event of j precedes a finite first event of i when only
that pair is present. The proof below uses transmission identities and
ordinary real integrals directly. No probability library is required.
-/

noncomputable section
namespace OrderedLayers.Ray
open Tones
variable {I K : Type} [DecidableEq I] (r : Ray I K)
  {S : Finset I} {i j : I} {a b : ℝ}

theorem tr_insert (hi : i ∉ S) (a b : ℝ) :
    tr (r.total (insert i S)) a b = r.transAt a b i * tr (r.total S) a b := by
  rw [tr, r.total_depth, Finset.sum_insert hi,neg_add,Real.exp_add,
    ← r.total_depth]
  rfl

omit [DecidableEq I] in
theorem pass_prefix (i : I) {x : ℝ} (hxb : x ≤ b) :
    r.transAt a b i ≤ r.transAt a x i := by
  unfold transAt
  rw [tr_append (r.cont i) a x b]
  exact mul_le_of_le_one_right (tr_pos _ _ _).le (tr_le_one (r.pos i) hxb)

omit [DecidableEq I] in
def invMass (a b : ℝ) (i j : I) :=
  ∫ x in a..b, tr (r.density j) a x * r.density j x * (r.transAt a x i - r.transAt a b i)

def transfer (a b : ℝ) (i : I) (S : Finset I) (j : I) :=
  r.weight (insert i S) a b j - r.transAt a b i * r.weight S a b j

theorem transfer_integral (hi : i ∉ S) (j : I) (a b : ℝ) :
    r.transfer a b i S j =
      ∫ x in a..b, tr (r.total S) a x * r.density j x * (r.transAt a x i - r.transAt a b i) := by
  have c1 := (tr_cont (r.total_cont (insert i S)) a).mul (r.cont j)
  have c2 := continuous_const (y := r.transAt a b i) |>.mul
    ((tr_cont (r.total_cont S) a).mul (r.cont j))
  unfold transfer weight radiance
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (c1.intervalIntegrable a b) (c2.intervalIntegrable a b)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [r.tr_insert hi]
  ring

omit [DecidableEq I] in
theorem inv_nonneg (hab : a ≤ b) (i j : I) : 0 ≤ r.invMass a b i j :=
  intervalIntegral.integral_nonneg hab fun x hx =>
    mul_nonneg (mul_nonneg (tr_pos _ _ _).le (r.pos j x)) (sub_nonneg.mpr (r.pass_prefix i hx.2))

theorem transfer_range (hab : a ≤ b) (hi : i ∉ S) (hj : j ∈ S) :
    tr (r.total (S.erase j)) a b * r.invMass a b i j ≤ r.transfer a b i S j ∧
    r.transfer a b i S j ≤ r.invMass a b i j := by
  let U := S.erase j
  let F := fun x => tr (r.density j) a x * r.density j x * (r.transAt a x i - r.transAt a b i)
  have cont : Continuous F := ((tr_cont (r.cont j) a).mul (r.cont j)).mul
    ((tr_cont (r.cont i) a).sub continuous_const)
  have pos : ∀ x ∈ Set.Icc a b, 0 ≤ F x := fun x hx =>
    mul_nonneg (mul_nonneg (tr_pos _ _ _).le (r.pos j x)) (sub_nonneg.mpr (r.pass_prefix i hx.2))
  have eq : r.transfer a b i S j = ∫ x in a..b, tr (r.total U) a x * F x := by
    rw [r.transfer_integral hi]
    apply intervalIntegral.integral_congr
    intro x _
    have he : tr (r.total S) a x = r.transAt a x j * tr (r.total U) a x := by
      have he' := r.tr_insert (Finset.notMem_erase j S) a x
      rw [Finset.insert_erase hj] at he'
      exact he'
    dsimp only
    rw [he]
    unfold F transAt
    ring
  rw [eq]
  have int := ((tr_cont (r.total_cont U) a).mul cont).intervalIntegrable (μ := MeasureTheory.volume) a b
  change tr (r.total U) a b * (∫ x in a..b, F x) ≤ _ ∧ _ ≤ (∫ x in a..b, F x)
  rw [← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on hab
      ((continuous_const.mul cont).intervalIntegrable a b) int
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (pos x hx)
    rw [tr_append (r.total_cont U) a x b]
    exact mul_le_of_le_one_right (tr_pos _ _ _).le (tr_le_one (r.total_pos U) hx.2)
  · apply intervalIntegral.integral_mono_on hab int (cont.intervalIntegrable a b)
    intro x hx
    exact mul_le_of_le_one_left (pos x hx) (tr_le_one (r.total_pos U) hx.1)

theorem inv_identity (hne : i ≠ j) (a b : ℝ) :
    r.invMass a b i j = r.weight {i,j} a b j -
      r.transAt a b i * (1-r.transAt a b j) := by
  have hs : r.total {j} = r.density j := by ext x; simp [total]
  have hw := r.weight_sum {j} a b
  rw [Finset.sum_singleton,hs] at hw
  have he := r.transfer_integral (S := {j}) (i := i) (by simpa using hne) j a b
  rw [transfer,hw,hs] at he
  exact he.symm

theorem inv_sum (hne : i ≠ j) (a b : ℝ) :
    r.invMass a b i j + r.invMass a b j i = (1-r.transAt a b i) * (1-r.transAt a b j) := by
  rw [r.inv_identity hne,r.inv_identity hne.symm,Finset.pair_comm j i]
  have hs : r.total {j} = r.density j := by ext x; simp [total]
  have hw := r.weight_sum {i,j} a b
  have h : i ∉ ({j} : Finset I) := by simpa using hne
  rw [Finset.sum_insert h,Finset.sum_singleton,r.tr_insert h,hs] at hw
  unfold transAt at *
  linarith

theorem inv_upper (hab : a ≤ b) (hne : i ≠ j) :
    r.invMass a b i j ≤ (1-r.transAt a b i)*(1-r.transAt a b j) := by
  rw [← r.inv_sum hne]
  exact le_add_of_nonneg_right (r.inv_nonneg hab _ _)

theorem transfer_sum (hi : i ∉ S) (a b : ℝ) :
    ∑ j ∈ S, r.transfer a b i S j =
      1-r.transAt a b i-r.weight (insert i S) a b i := by
  have h := r.weight_sum (insert i S) a b
  rw [Finset.sum_insert hi, r.tr_insert hi] at h
  simp only [transfer,Finset.sum_sub_distrib,← Finset.mul_sum,r.weight_sum]
  linarith

theorem transfer_step (hi : i ∉ S) (a b : ℝ) (s : I → ℝ) :
    (1-r.transAt a b i)*s i + r.transAt a b i * r.signedTarget s S a b -
      r.signedTarget s (insert i S) a b =
        ∑ j ∈ S, (s i - s j) * r.transfer a b i S j := by
  rw [r.weighted, r.weighted, Finset.sum_insert hi]
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,r.transfer_sum hi]
  have he : ∑ j ∈ S, s j * r.transfer a b i S j =
      ∑ j ∈ S, r.weight (insert i S) a b j * s j -
        r.transAt a b i * ∑ j ∈ S, r.weight S a b j * s j := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold transfer; ring
  rw [he]
  ring

def discounted (t : I → ℝ) (f : I → Finset I → I → ℝ) : List I → ℝ
  | [] => 0
  | i :: v => (∑ j ∈ v.toFinset, f i v.toFinset j) + t i * discounted t f v

theorem transfer_exact (a b : ℝ) (s : I → ℝ) (l : List I) (hl : l.Nodup) :
    bias (r.transAt a b) s l - r.signedTarget s l.toFinset a b =
      discounted (r.transAt a b) (fun i U j => (s i - s j) * r.transfer a b i U j) l := by
  induction l with
  | nil => simp [bias,discounted,weighted]
  | cons i v ih =>
    obtain ⟨hi,hv⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ v.toFinset := by simpa using hi
    rw [discounted, ← ih hv,bias,List.toFinset_cons,← r.transfer_step hi']
    ring

def optimistic (a b : ℝ) (s : I → ℝ) (i : I) (U : Finset I) (j : I) :=
  max ((s i - s j) * r.invMass a b i j)
    ((s i - s j) * (tr (r.total (U.erase j)) a b * r.invMass a b i j))

theorem transfer_le (hab : a ≤ b) (s : I → ℝ) (hi : i ∉ S) (hj : j ∈ S) :
    (s i - s j) * r.transfer a b i S j ≤ r.optimistic a b s i S j := by
  have he := r.transfer_range hab hi hj
  unfold optimistic
  rcases le_total 0 (s i - s j) with hs|hs
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left he.2 hs)
  · exact le_max_of_le_right (mul_le_mul_of_nonpos_left he.1 hs)

theorem discounted_mono (t : I → ℝ) {f g : I → Finset I → I → ℝ}
    (ht : ∀ i, 0 ≤ t i) (h : ∀ i S j, i ∉ S → j ∈ S → f i S j ≤ g i S j)
    {l : List I} (hl : l.Nodup) : discounted t f l ≤ discounted t g l := by
  induction l with
  | nil => exact le_rfl
  | cons i v ih =>
    obtain ⟨hi,hv⟩ := List.nodup_cons.mp hl
    rw [discounted,discounted]
    exact add_le_add (Finset.sum_le_sum fun j hj => h i _ j (by simpa using hi) hj)
      (mul_le_mul_of_nonneg_left (ih hv) (ht i))

def invBound (a b : ℝ) (s : I → ℝ) (l : List I) :=
  discounted (r.transAt a b) (r.optimistic a b s) l

theorem inversion_upper (hab : a ≤ b) (s : I → ℝ) {l : List I} (hl : IsOrder S l) :
    bias (r.transAt a b) s l - r.signedTarget s S a b ≤ r.invBound a b s l := by
  rw [← hl.2,r.transfer_exact a b s l hl.1]
  exact discounted_mono _ (fun i => (r.trans_unit hab i).1)
    (fun i _ _ hi hj => r.transfer_le hab s hi hj) hl.1

theorem inversion_interval (hab : a ≤ b) (s : I → ℝ) {l : List I} (hl : IsOrder S l) :
    let d := bias (r.transAt a b) s l - r.signedTarget s S a b
    (-r.invBound a b (-s) l) ≤ d ∧ d ≤ r.invBound a b s l := by
  refine ⟨?_,r.inversion_upper hab s hl⟩
  have h := r.inversion_upper hab (-s) hl
  have hneg : ∀ u, bias (r.transAt a b) (-s) u = -bias (r.transAt a b) s u := by
    intro u
    induction u with
    | nil => simp [bias]
    | cons i v ih => simp only [bias, Pi.neg_apply,ih]; ring
  have e : r.signedTarget (-s) S a b = -r.signedTarget s S a b := by
    simp [weighted,Finset.sum_neg_distrib]
  rw [hneg,e] at h
  linarith

theorem channel_interval (hab : a ≤ b) (k : K) {l : List I} (hl : IsOrder S l) :
    let s := fun i => r.color i k
    let d := (r.layers hab).render l k - r.target S a b k
    (-r.invBound a b (-s) l) ≤ d ∧ d ≤ r.invBound a b s l := by
  let s := fun i => r.color i k
  have he : (r.layers hab).render l k = bias (r.transAt a b) s l := by
    clear hl
    induction l with
    | nil => rfl
    | cons i v ih =>
      rw [Model.render_cons,Model.over,ih,bias]
      simp [s,layers,transAt]
  dsimp only
  rw [he]
  exact r.inversion_interval hab s hl

end OrderedLayers.Ray

