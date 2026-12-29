import OrderedLayers.Dyadic

/-!
# Matching finite sets of integer keys

At height h each point has (h+1)^d possible dyadic products. A query
has at most (2(h+1))^d candidates. One common key is necessary and
sufficient, including equality on a face of the query box.
-/

noncomputable section
namespace OrderedLayers.Dyadic
open Classical
variable {K : Type} [Fintype K]

abbrev Level (K : Type) (h : ℕ) := K → Fin (h+1)
abbrev Key (K : Type) (h : ℕ) := Level K h × (K → ℕ)
abbrev Choice (K : Type) (h : ℕ) := Level K h × (K → Bool)

variable (Y : Finset (K → ℝ)) {h : ℕ}

def pointKey (y : K → ℝ) (k : Level K h) : Key K h :=
  (k,fun j => below Y j (y j) / 2^(k j).val)

def queryKey (l u : K → ℝ) (a : Choice K h) : Key K h :=
  (a.1,fun j => edge (below Y j (l j)) (upto Y j (u j)) (a.1 j).val (a.2 j))

def good (l u : K → ℝ) (a : Choice K h) :=
  ∀ j, inside (below Y j (l j)) (upto Y j (u j)) (a.1 j).val ((queryKey Y l u a).2 j)

def pointKeys (h : ℕ) : Finset (Key K h) :=
  Y.biUnion fun y => Finset.univ.image (pointKey Y y)

def queryKeys (h : ℕ) (l u : K → ℝ) : Finset (Key K h) :=
  (Finset.univ.filter (good Y l u)).image (queryKey Y l u)

theorem query_iff (hh : Y.card ≤ 2^h) (l u : K → ℝ) :
    (∃ y ∈ Y, ∀ j, l j ≤ y j ∧ y j ≤ u j) ↔
      ∃ z ∈ pointKeys Y h, z ∈ queryKeys Y h l u := by
  classical
  constructor
  · rintro ⟨y,hy,hb⟩
    have hc (j : K) := (rank_iff Y hy j (l j) (u j)).mpr (hb j)
    have hm (j : K) : upto Y j (u j) ≤ 2^h := (Finset.card_filter_le _ _).trans hh
    choose k s he using fun j => cover (hc j).1 (hc j).2 (hm j)
    have hkey : pointKey Y y k = queryKey Y l u (k,s) :=
      Prod.ext rfl (funext fun j => (he j).1)
    refine ⟨_,Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image.mpr
      ⟨k,Finset.mem_univ _,rfl⟩⟩,?_⟩
    exact Finset.mem_image.mpr ⟨(k,s),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun j => (he j).2⟩,hkey.symm⟩
  · rintro ⟨z,hp,hq⟩
    obtain ⟨y,hy,hy'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨⟨k',s⟩,ha,he⟩ := Finset.mem_image.mp hq
    have hkk : k' = k := congrArg Prod.fst he
    subst k'
    have hg : good Y l u (k,s) := (Finset.mem_filter.mp ha).2
    refine ⟨y,hy,fun j => (rank_iff Y hy _ _ _).mp ?_⟩
    exact sound (congrFun (congrArg Prod.snd he.symm) j) (hg j)

theorem level_count (h : ℕ) : Fintype.card (Level K h) = (h+1)^Fintype.card K := by
  classical
  simp [Level]

theorem choice_count (h : ℕ) : Fintype.card (Choice K h) = (2*(h+1))^Fintype.card K := by
  classical
  simp only [Choice,Fintype.card_prod,level_count,Fintype.card_fun,Fintype.card_bool,mul_pow]
  rw [mul_comm]

theorem point_count (h : ℕ) :
    (pointKeys Y h).card ≤ Y.card * (h+1)^Fintype.card K := by
  classical
  unfold pointKeys
  refine Finset.card_biUnion_le.trans ?_
  rw [← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro y _
  exact Finset.card_image_le.trans (le_of_eq (by rw [Finset.card_univ,level_count]))

theorem query_count (h : ℕ) (l u : K → ℝ) :
    (queryKeys Y h l u).card ≤ (2*(h+1))^Fintype.card K := by
  classical
  unfold queryKeys
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
    (le_of_eq (by rw [Finset.card_univ,choice_count])))

end OrderedLayers.Dyadic

