import OrderedLayers.Universal

/-!
# Allowing the palette to choose the order

A finite union of proper linear zero sets misses points arbitrarily
near any given normalized palette. Here the proof stays within the
closed color cube by taking small convex mixtures. The universal order
criterion therefore also controls adaptive choices of the order.
-/

noncomputable section
namespace OrderedLayers

variable {I J K : Type}

def Palette (s : I → ℝ) := ∀ i, s i ∈ Set.Icc (0:ℝ) 1
def blend (s u : I → ℝ) (t : ℝ) : I → ℝ := fun i => (1-t)*s i + t*u i

theorem blend_unit {s u : I → ℝ} {t : ℝ} (hs : Palette s) (hu : Palette u)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) : Palette (blend s u t) := by
  intro i
  have h0 := sub_nonneg.mpr ht.2.le
  exact ⟨add_nonneg (mul_nonneg h0 (hs i).1) (mul_nonneg ht.1.le (hu i).1),
    (add_le_add (mul_le_of_le_one_right h0 (hs i).2)
      (mul_le_of_le_one_right ht.1.le (hu i).2)).trans (by linarith)⟩

theorem blend_close {s u : I → ℝ} {t : ℝ} (hs : Palette s) (hu : Palette u)
    (ht : 0 < t) (i : I) : |blend s u t i-s i| ≤ t := by
  have he : blend s u t i - s i = t*(u i-s i) := by unfold blend; ring
  rw [he,abs_mul,abs_of_pos ht]
  apply mul_le_of_le_one_right ht.le
  rw [abs_le]
  constructor <;> linarith [(hs i).1,(hs i).2,(hu i).1,(hu i).2]

theorem avoid_finitely (F : J → (I → ℝ) → ℝ)
    (aff : ∀ j s u t, F j (blend s u t) = (1-t)*F j s + t*F j u)
    (A : Finset J) (proper : ∀ j ∈ A, ∃ u, Palette u ∧ F j u ≠ 0)
    (s : I → ℝ) (hs : Palette s) {ε : ℝ} (he : 0 < ε) :
    ∃ v, Palette v ∧ (∀ i, |v i-s i| < ε) ∧ ∀ j ∈ A, F j v ≠ 0 := by
  classical
  induction A using Finset.induction_on generalizing ε with
  | empty => exact ⟨s,hs,by simpa using (fun _i : I => he),by simp⟩
  | @insert j A _ ih =>
    obtain ⟨y,hy,dist,ok⟩ := ih (fun l hl => proper l (Finset.mem_insert_of_mem hl)) (half_pos he)
    obtain ⟨u,hu,hj⟩ := proper j (Finset.mem_insert_self _ _)
    let forbidden := fun l => F l y / (F l y - F l u)
    have hm : 0 < min 1 (ε/2) := lt_min one_pos (half_pos he)
    obtain ⟨t,ht,havoid⟩ := (Set.Ioo_infinite hm).exists_notMem_finset
      ((insert j A).image forbidden)
    obtain ⟨ht1,ht2⟩ := lt_min_iff.mp ht.2
    refine ⟨blend y u t,blend_unit hy hu ⟨ht.1,ht1⟩,?_,?_⟩
    · intro i
      have h := abs_sub_le (blend y u t i) (y i) (s i)
      linarith [blend_close hy hu ht.1 i,dist i]
    · intro l hl hz
      rw [aff] at hz
      have hne : F l y - F l u ≠ 0 := by
        intro eq
        have e := sub_eq_zero.mp eq
        rw [e] at hz
        have h0 : F l u = 0 := by linarith
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · exact hj h0
        · exact ok l hl' (e.trans h0)
      apply havoid
      refine Finset.mem_image.mpr ⟨l,hl,?_⟩
      unfold forbidden
      rw [div_eq_iff hne]
      linarith

namespace Ray
open Tones
variable (r : Ray I K) {a b : ℝ} {S : Finset I}

def miss (S : Finset I) (a b : ℝ) (l : List I) (s : I → ℝ) :=
  bias (r.transAt a b) s l - r.signedTarget s S a b

theorem miss_affine (S : Finset I) (a b : ℝ) (l : List I) (s u : I → ℝ) (t : ℝ) :
    r.miss S a b l (blend s u t) = (1-t)*r.miss S a b l s + t*r.miss S a b l u := by
  have h1 : bias (r.transAt a b) (blend s u t) l =
      (1-t)*bias (r.transAt a b) s l + t*bias (r.transAt a b) u l := by
    induction l with
    | nil => simp [bias]
    | cons i v ih =>
      rw [bias,ih,bias,bias]
      unfold blend
      ring
  have h2 : r.signedTarget (blend s u t) S a b =
      (1-t)*r.signedTarget s S a b + t*r.signedTarget u S a b := by
    rw [r.weighted,r.weighted,r.weighted,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold blend; ring
  unfold miss
  rw [h1,h2]
  ring

variable [DecidableEq I]

/-- In every neighborhood of every palette there is one with a strict,
uniform error gap across all orders, unless there is a universal order. -/
theorem dense_failure (hu : ¬ ∃ l, IsOrder S l ∧ r.universal a b S l)
    (s : I → ℝ) (hs : Palette s) {ε : ℝ} (he : 0 < ε) :
    ∃ v, Palette v ∧ (∀ i, |v i-s i| < ε) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ l, IsOrder S l → η ≤ |r.miss S a b l v| := by
  let A := S.toList.permutations.toFinset
  have ho : IsOrder S S.toList := ⟨S.nodup_toList,S.toList_toFinset⟩
  have mem : ∀ l, l ∈ A ↔ IsOrder S l := by
    intro l
    rw [order_perm ho]
    exact List.mem_toFinset.trans List.mem_permutations
  have proper : ∀ l ∈ A, ∃ s, Palette s ∧ r.miss S a b l s ≠ 0 := by
    intro l hl
    by_contra! bad
    apply hu
    exact ⟨l,(mem l).mp hl,fun s hs => sub_eq_zero.mp (bad s hs)⟩
  obtain ⟨v,hv,close,nonzero⟩ :=
    avoid_finitely (r.miss S a b) (r.miss_affine S a b) A proper s hs he
  obtain ⟨l,hl,hmin⟩ := A.exists_min_image (fun l => |r.miss S a b l v|) ⟨_,(mem _).mpr ho⟩
  exact ⟨v,hv,close,_,abs_pos.mpr (nonzero l hl),fun l hl => hmin l ((mem l).mpr hl)⟩

/-- The apparently weaker statement with an order chosen after seeing
the colors is equivalent to the existence of one order for all colors. -/
theorem adaptive_iff (S : Finset I) (a b : ℝ) :
    (∀ s : I → ℝ, Palette s → ∃ l, IsOrder S l ∧
        bias (r.transAt a b) s l = r.signedTarget s S a b) ↔
      ∃ l, IsOrder S l ∧ r.universal a b S l := by
  constructor
  · intro adapt
    by_contra hu
    obtain ⟨v,hv,_,η,hη,hgap⟩ :=
      r.dense_failure hu (fun _ => 0) (by intro i; simp) one_pos
    obtain ⟨l,hl,he⟩ := adapt v hv
    have h := hgap l hl
    rw [miss,he,sub_self,abs_zero] at h
    exact hη.not_ge h
  · rintro ⟨l,hl,h⟩ s hs
    exact ⟨l,hl,h s hs⟩

theorem adaptive_iff_cuts (hab : a ≤ b) (hp : ∀ i ∈ S, r.transAt a b i < 1) :
    (∀ s : I → ℝ, Palette s → ∃ l, IsOrder S l ∧
        bias (r.transAt a b) s l = r.signedTarget s S a b) ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r.separatedAt a b i j ∨ r.separatedAt a b j i :=
  (r.adaptive_iff S a b).trans (r.universal_exists_iff hab hp)

omit [DecidableEq I] in
def recolor [DecidableEq K] (k : K) (s : I → ℝ) (hs : Palette s) : Ray I K where
  density := r.density
  color i j := if j = k then s i else r.color i j
  cont := r.cont
  pos := r.pos
  unit i j := by split; exact hs i; exact r.unit i j

omit [DecidableEq I] in
theorem recolor_identity [DecidableEq K] (k : K) (s : I → ℝ) (hs : Palette s)
    (S : Finset I) (hab : a ≤ b) (l : List I) :
    let u := r.recolor k s hs
    (u.layers hab).render l k - u.target S a b k = r.miss S a b l s := by
  intro u
  have he : u.source S k = r.signedSource s S := by
    ext x
    simp [source,signedSource,u,recolor]
  have hw : (u.layers hab).render l k = bias (r.transAt a b) s l := by
    induction l with
    | nil => rfl
    | cons i v ih =>
      rw [Model.render_cons,Model.over,ih,bias]
      simp [u,layers,recolor,transAt]
  rw [hw,target,he]
  rfl

theorem positive_dense [DecidableEq K] (k : K) (hab : a < b) (hn : 1 < S.card)
    (hp : ∀ i ∈ S, ∀ x, 0 < r.density i x) {ε : ℝ} (he : 0 < ε) :
    ∃ v, Palette v ∧ (∀ i, |v i-r.color i k| < ε) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ hv : Palette v,
        let u := r.recolor k v hv
        ¬ Feasible (u.layers hab.le) S (u.target S a b) (η/2) := by
  obtain ⟨v,hv,dist,η,hη,hgap⟩ := r.dense_failure (r.positive_no_universal hab hn hp)
    (fun i => r.color i k) (fun i => r.unit i k) he
  refine ⟨v,hv,dist,η,hη,?_⟩
  intro hv' u
  rintro ⟨l,hl,hc⟩
  have h := hc k
  unfold u at h
  rw [r.recolor_identity k v hv' S hab.le l] at h
  linarith [hgap l hl]

end Ray
end OrderedLayers

