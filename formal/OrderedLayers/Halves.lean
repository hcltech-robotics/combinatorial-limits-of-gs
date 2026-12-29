import OrderedLayers.Contrast

/-!
# Exact meet-in-the-middle for joint colours

Every cut after k labels gives a front subset U, a front colour, and
a point of the scaled suffix set. Testing containment in a closed
orthogonal box avoids forming the Cartesian product of the two rows.
Opacity may vary by channel. This is an exact real-arithmetic reduction.
-/

noncomputable section
namespace OrderedLayers
variable {I K : Type} [DecidableEq I] {S U : Finset I} {k : ℕ} {l p q : List I}

theorem cut_order (hl : IsOrder S (p ++ q)) :
    p.toFinset ⊆ S ∧ IsOrder p.toFinset p ∧ IsOrder (S \ p.toFinset) q := by
  obtain ⟨ha,hb,hc⟩ := List.nodup_append.mp hl.1
  have he : p.toFinset ∪ q.toFinset = S := List.toFinset_append.symm.trans hl.2
  refine ⟨he ▸ Finset.subset_union_left,⟨ha,rfl⟩,hb,?_⟩
  rw [← he]
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_union,List.mem_toFinset]
  exact ⟨fun h => ⟨Or.inr h,fun h' => hc i h' i h rfl⟩,
    fun h => h.1.resolve_left h.2⟩

theorem join_order (hs : U ⊆ S) (hp : IsOrder U p) (hq : IsOrder (S \ U) q) :
    IsOrder S (p ++ q) := by
  refine ⟨List.nodup_append.mpr ⟨hp.1,hq.1,?_⟩,?_⟩
  · intro i hi j hj he
    subst j
    have h₁ : i ∈ U := hp.2 ▸ List.mem_toFinset.mpr hi
    have h₂ : i ∈ S \ U := hq.2 ▸ List.mem_toFinset.mpr hj
    exact (Finset.mem_sdiff.mp h₂).2 h₁
  · rw [List.toFinset_append,hp.2,hq.2,Finset.union_sdiff_of_subset hs]

theorem split_order (hl : IsOrder S l) (hk : k ≤ S.card) :
    ∃ U ∈ S.powersetCard k, ∃ p q, IsOrder U p ∧ IsOrder (S \ U) q ∧ p ++ q = l := by
  have e := List.take_append_drop k l
  obtain ⟨h₁,h₂,h₃⟩ := cut_order (S := S) (p := l.take k) (q := l.drop k) (e.symm ▸ hl)
  refine ⟨_,Finset.mem_powersetCard.mpr ⟨h₁,?_⟩,_,_,h₂,h₃,e⟩
  rw [List.toFinset_card_of_nodup h₂.1,List.length_take,hl.length_eq,min_eq_left hk]

namespace Model
variable (m : Model I K)

def channelPass (U : Finset I) (j : K) := ∏ i ∈ U, (1-m.a i j)

theorem join_color (hp : IsOrder U p) (q : List I) (j : K) :
    m.render (p ++ q) j = m.render p j + m.channelPass U j * m.render q j := by
  induction p generalizing U with
  | nil =>
    have hu : U = ∅ := hp.2.symm
    simp [channelPass,hu]
  | cons i p ih =>
    obtain ⟨hi,ht⟩ := cons_iff.mp hp
    have he : m.channelPass U j = (1-m.a i j) * m.channelPass (U.erase i) j :=
      (Finset.mul_prod_erase _ (fun i => 1-m.a i j) hi).symm
    rw [List.cons_append,render_cons,render_cons,he]
    simp only [over,ih ht]
    ring

open Classical in
def colors (U : Finset I) : Finset (K → ℝ) := row m.over 0 U

open Classical in
def tails (S U : Finset I) : Finset (K → ℝ) :=
  (m.colors (S \ U)).image (fun x j => m.channelPass U j * x j)

def boxHit (S U : Finset I) (v : K → ℝ) (e : ℝ) (x : K → ℝ) :=
  ∃ y ∈ m.tails S U, ∀ j, v j - e - x j ≤ y j ∧ y j ≤ v j + e - x j

theorem colors_iff (U : Finset I) (x : K → ℝ) :
    x ∈ m.colors U ↔ ∃ p, IsOrder U p ∧ m.render p = x := by
  classical
  exact row_iff m.over 0 U x

theorem tails_iff (S U : Finset I) (y : K → ℝ) :
    y ∈ m.tails S U ↔ ∃ q, IsOrder (S \ U) q ∧
      (fun j => m.channelPass U j * m.render q j) = y := by
  classical
  rw [tails,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨q,hq,rfl⟩ := (m.colors_iff _ _).mp hx
    exact ⟨q,hq,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,(m.colors_iff _ _).mpr ⟨q,hq,rfl⟩,rfl⟩

theorem meet_iff (hk : k ≤ S.card) (v : K → ℝ) (e : ℝ) :
    Feasible m S v e ↔
      ∃ U ∈ S.powersetCard k, ∃ x ∈ m.colors U, m.boxHit S U v e x := by
  constructor
  · rintro ⟨l,hl,hc⟩
    obtain ⟨U,hu,p,q,hp,hq,rfl⟩ := split_order hl hk
    refine ⟨U,hu,_,(m.colors_iff _ _).mpr ⟨p,hp,rfl⟩,
      _,(m.tails_iff _ _ _).mpr ⟨q,hq,rfl⟩,fun j => ?_⟩
    have hh := abs_le.mp (hc j)
    rw [m.join_color hp] at hh
    constructor <;> linarith only [hh]
  · rintro ⟨U,hu,x,hx,y,hy,h⟩
    obtain ⟨p,hp,rfl⟩ := (m.colors_iff _ _).mp hx
    obtain ⟨q,hq,rfl⟩ := (m.tails_iff _ _ _).mp hy
    refine ⟨_,join_order (Finset.mem_powersetCard.mp hu).1 hp hq,fun j => ?_⟩
    rw [m.join_color hp,abs_le]
    have hh := h j
    dsimp only at hh
    constructor <;> linarith only [hh]

theorem all_miss_iff (hk : k ≤ S.card) (v : K → ℝ) (e : ℝ) :
    (¬ Feasible m S v e) ↔
      ∀ U ∈ S.powersetCard k, ∀ x ∈ m.colors U, ¬m.boxHit S U v e x := by
  rw [m.meet_iff hk]
  simp

theorem count_colors (U : Finset I) : (m.colors U).card ≤ U.card.factorial := by
  classical
  have hs : m.colors U ⊆ U.toList.permutations.toFinset.image m.render := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := (m.colors_iff _ _).mp hx
    have ho : IsOrder U U.toList := ⟨U.nodup_toList,U.toList_toFinset⟩
    exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr
      (List.mem_permutations.mpr ((order_perm ho).mp hp)),rfl⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans
    ((List.toFinset_card_le _).trans ?_))
  rw [List.length_permutations,Finset.length_toList]

theorem count_tables (S : Finset I) (k : ℕ) :
    (∑ U ∈ S.powersetCard k, ((m.colors U).card + (m.tails S U).card)) ≤
      S.card.choose k * (k.factorial + (S.card-k).factorial) := by
  classical
  rw [← Finset.card_powersetCard k S,← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro U hu
  obtain ⟨hs,he⟩ := Finset.mem_powersetCard.mp hu
  apply add_le_add
  · rw [← he]
    exact m.count_colors U
  · unfold tails
    refine Finset.card_image_le.trans ((m.count_colors _).trans ?_)
    rw [Finset.card_sdiff_of_subset hs,he]

end Model
end OrderedLayers

