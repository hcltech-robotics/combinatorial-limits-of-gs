import OrderedLayers.Inversions

/-!
# A certified pair estimate with cubic unresolved width

The estimates for the two signs bound the signed layer error. Their
distance is at most D*δ³/3, where δ is the total optical depth and D is
the score span. The inputs are pairwise integrals and isolated masses.
This width is not an upper bound on the layer error itself.
-/

noncomputable section
namespace OrderedLayers
open Tones

theorem absorption_le_depth (f : ℝ → ℝ) (a b : ℝ) :
    1-tr f a b ≤ depth f a b := by
  unfold tr
  linarith [Real.add_one_le_exp (-depth f a b)]

namespace Ray
variable {I K : Type} [DecidableEq I] (r : Ray I K) {S : Finset I} {i j : I}
  {a b D : ℝ}

omit [DecidableEq I] in
theorem label_channel (hi : i ∈ S) : Channel (r.total S) (r.density i) :=
  ⟨r.total_cont S,r.cont i,r.pos i,fun x =>
    Finset.single_le_sum (f := fun j => r.density j x) (fun j _ => r.pos j x) hi⟩

omit [DecidableEq I] in
theorem weight_enclosure {h : ℝ} (P : Cut (r.total S) h a b) (hi : i ∈ S) :
    P.lo (r.density i) ≤ r.weight S a b i ∧ r.weight S a b i ≤ P.hi (r.density i) :=
  P.enclosed (r.label_channel hi)

theorem inv_enclosure (hne : i ≠ j) {h : ℝ} (P : Cut (r.total {i,j}) h a b) :
    let c := r.transAt a b i * (1-r.transAt a b j)
    P.lo (r.density j)-c ≤ r.invMass a b i j ∧ r.invMass a b i j ≤ P.hi (r.density j)-c := by
  have he := r.weight_enclosure P (i := j) (by simp)
  rw [r.inv_identity hne]
  dsimp only
  constructor <;> linarith

theorem local_width (hab : a ≤ b) (s : I → ℝ) (i : I) (S : Finset I) (j : I) :
    r.optimistic a b s i S j + r.optimistic a b (-s) i S j =
    |s i-s j| * ((1-tr (r.total (S.erase j)) a b)*r.invMass a b i j) := by
  have le1 := tr_le_one (r.total_pos (S.erase j)) hab
  have hp := r.inv_nonneg hab i j
  have small := mul_le_of_le_one_left hp le1
  simp only [optimistic,Pi.neg_apply,show -s i - -s j = -(s i-s j) by ring,neg_mul]
  rcases le_total 0 (s i-s j) with hi | hi
  · have h := mul_le_mul_of_nonneg_left small hi
    rw [max_eq_left h,max_eq_right (neg_le_neg h),abs_of_nonneg hi]
    ring
  · have h := mul_le_mul_of_nonpos_left small hi
    rw [max_eq_right h,max_eq_left (neg_le_neg h),abs_of_nonpos hi]
    ring

theorem local_cubic (hab : a ≤ b) (s : I → ℝ) (hi : i ∉ S) (hj : j ∈ S)
    (hs : |s i - s j| ≤ D) :
    r.optimistic a b s i S j + r.optimistic a b (-s) i S j ≤
      D * depth (r.density i) a b * depth (r.total S) a b * depth (r.density j) a b := by
  have hu : 1 - tr (r.total (S.erase j)) a b ≤ depth (r.total S) a b := by
    refine (absorption_le_depth _ _ _).trans ?_
    rw [r.total_depth,r.total_depth]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun k _ _ => depth_nonneg (r.pos k) hab)
  have hn := sub_nonneg.mpr (tr_le_one (r.total_pos (S.erase j)) hab)
  have hp := sub_nonneg.mpr (r.trans_unit hab j).2
  have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
  have hm := mul_le_mul (absorption_le_depth (r.density i) a b)
    (absorption_le_depth (r.density j) a b) hp (depth_nonneg (r.pos i) hab)
  have hb := mul_le_mul hu ((r.inv_upper hab hne).trans hm) (r.inv_nonneg hab i j)
    (depth_nonneg (r.total_pos _) hab)
  rw [r.local_width hab]
  exact (mul_le_mul hs hb (mul_nonneg hn (r.inv_nonneg hab i j))
    ((abs_nonneg _).trans hs)).trans (le_of_eq (by ring))

theorem head_cubic (hab : a ≤ b) (s : I → ℝ) (hi : i ∉ S)
    (hs : ∀ j ∈ S, |s i-s j| ≤ D) :
    (∑ j ∈ S, r.optimistic a b s i S j) + (∑ j ∈ S, r.optimistic a b (-s) i S j) ≤
      D * depth (r.density i) a b * (depth (r.total S) a b)^2 := by
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun j hj => r.local_cubic hab s hi hj (hs j hj))).trans ?_
  rw [← Finset.mul_sum, ← r.total_depth]
  exact le_of_eq (by ring)

/-- With exact pairwise integrals, the interval contracts cubically
as the total optical depth vanishes. -/
theorem cubic (hab : a ≤ b) (s : I → ℝ) {l : List I} (hl : IsOrder S l)
    (hd : 0 ≤ D) (hs : ∀ i ∈ S, ∀ j ∈ S, |s i - s j| ≤ D) :
    r.invBound a b s l + r.invBound a b (-s) l ≤ D * (depth (r.total S) a b)^3/3 := by
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := hl.2.symm
    simp [he,invBound,discounted,total_depth]
  | cons i v ih =>
    have hn : i ∉ v.toFinset := by simpa using (List.nodup_cons.mp hl.1).1
    have he : S = insert i v.toFinset := by rw [← hl.2,List.toFinset_cons]
    subst S
    have hv : IsOrder v.toFinset v := ⟨(List.nodup_cons.mp hl.1).2,rfl⟩
    have ht := ih hv (fun j hj k hk =>
      hs j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    have h := r.head_cubic hab s hn (fun j hj =>
      hs i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj))
    have h0 := depth_nonneg (r.pos i) hab
    have h1 := depth_nonneg (r.total_pos v.toFinset) hab
    have h2 := (mul_le_mul_of_nonneg_left ht (r.trans_unit hab i).1).trans
      (mul_le_of_le_one_left (by positivity) (r.trans_unit hab i).2)
    have he' : depth (r.total (insert i v.toFinset)) a b =
        depth (r.density i) a b + depth (r.total v.toFinset) a b := by
      rw [r.total_depth,Finset.sum_insert hn,← r.total_depth]
    simp only [invBound,discounted,he'] at h2 ⊢
    have h3 : 0 ≤ D*(depth (r.density i) a b)^3 := by positivity
    have h4 : 0 ≤ D*(depth (r.density i) a b)^2*depth (r.total v.toFinset) a b := by positivity
    linarith only [h,h2,h3,h4]

theorem channel_cubic (hab : a ≤ b) (k : K) {l : List I} (hl : IsOrder S l) :
    let s := fun i => r.color i k
    let estimate := (r.invBound a b s l - r.invBound a b (-s) l)/2
    |((r.layers hab).render l k - r.target S a b k) - estimate| ≤
        (depth (r.total S) a b)^3/6 := by
  intro s est
  have hs : ∀ i ∈ S, ∀ j ∈ S, |s i-s j| ≤ 1 := by
    intro i _ j _
    unfold s
    rw [abs_le]
    constructor <;> linarith [(r.unit i k).1, (r.unit i k).2, (r.unit j k).1, (r.unit j k).2]
  have h := r.cubic hab s hl (by norm_num) hs
  obtain ⟨hu,hv⟩ := r.channel_interval hab k hl
  unfold est s at *
  rw [abs_le]
  constructor <;> linarith

end Ray
end OrderedLayers

