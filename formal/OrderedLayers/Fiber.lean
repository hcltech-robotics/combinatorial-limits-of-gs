import OrderedLayers.Realize
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Reducing the number of pieces at fixed observed color

Choose a feasible point with this color having the most tight inequalities.
Its tight rows together with the color measurements must be injective on
the original coordinates. Otherwise a line in their common kernel reaches
an additional tight inequality. The number of tight rows then pays for
all but at most one extra piece per channel in the realization theorem.
-/

noncomputable section
namespace OrderedLayers.Split

variable {I K : Type}

def observe (c : I → K → ℝ) (S : Finset I) (w : I → ℝ) : K → ℝ :=
  ∑ i ∈ S, w i • c i

variable {S : Finset I} {t w d : I → ℝ} {c : I → K → ℝ}

theorem W_move (w d : I → ℝ) (u : ℝ) (A : Finset I) :
    W (w + u • d) A = W w A + u * W d A := by
  simp [W, Finset.sum_add_distrib, Finset.mul_sum]

theorem observe_move (c : I → K → ℝ) (S : Finset I) (w d : I → ℝ) (u : ℝ) :
    observe c S (w + u • d) = observe c S w + u • observe c S d := by
  simp only [observe, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- Move until at least one new inequality becomes tight. -/
theorem Base.move (h : Base S t w) (hz : ∀ A ∈ tight S t w, W d A = 0)
    (hd : ∃ i ∈ S, 0 < d i) :
    ∃ u : ℝ, Base S t (w + u • d) ∧ tight S t w ⊂ tight S t (w + u • d) := by
  classical
  obtain ⟨i,hi,hdi⟩ := hd
  let P := S.powerset.filter fun A => 0 < W d A
  let ratio := fun A => (1 - T t A - W w A) / W d A
  have mem : ∀ A, A ∈ P ↔ A ⊆ S ∧ 0 < W d A := fun A => by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
  have ne : P.Nonempty := ⟨{i},(mem _).mpr ⟨Finset.singleton_subset_iff.mpr hi,
    by simpa using hdi⟩⟩
  obtain ⟨U,hu,hmin⟩ := P.exists_min_image ratio ne
  obtain ⟨hs,hp⟩ := (mem _).mp hu
  have un : U.Nonempty := by
    by_contra hh
    simp [Finset.not_nonempty_iff_eq_empty.mp hh] at hp
  have hu' : U ∉ tight S t w := fun ht => hp.ne' (hz U ht)
  have lt : W w U < 1 - T t U :=
    lt_of_le_of_ne (h.cap _ hs) (fun e => hu' (mem_tight.mpr ⟨hs,un,e⟩))
  have hpos : 0 < ratio U := div_pos (sub_pos.mpr lt) hp
  have zero : ∀ A ∈ tight S t w, W (w + ratio U • d) A = W w A := by
    intro A ha
    rw [W_move, hz A ha, mul_zero, add_zero]
  refine ⟨ratio U, ⟨h.unit, ?_, ?_⟩, ?_, ?_⟩
  · intro A ha
    rw [W_move]
    by_cases ha' : 0 < W d A
    · have e := (le_div_iff₀ ha').mp (hmin A ((mem _).mpr ⟨ha,ha'⟩))
      linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos.le
        (le_of_not_gt ha'))).trans (h.cap _ ha)
  · rw [zero _ (h.self ⟨i,hi⟩), h.full]
  · intro A ha
    obtain ⟨sa,na,ea⟩ := mem_tight.mp ha
    exact mem_tight.mpr ⟨sa,na,(zero A ha).trans ea⟩
  · intro back
    apply hu'
    apply back
    refine mem_tight.mpr ⟨hs,un,?_⟩
    rw [W_move, show ratio U = _ from rfl, div_mul_cancel₀ _ hp.ne']
    ring

theorem Base.maximal (h : Base S t w) (c : I → K → ℝ) :
    ∃ v, Base S t v ∧ observe c S v = observe c S w ∧
      ∀ z, Base S t z → observe c S z = observe c S v →
        (tight S t z).card ≤ (tight S t v).card := by
  classical
  let F := S.powerset.powerset.filter fun A =>
    ∃ v, Base S t v ∧ observe c S v = observe c S w ∧ tight S t v = A
  have mem : ∀ v, Base S t v → observe c S v = observe c S w → tight S t v ∈ F := by
    intro v hv he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      v,hv,he,rfl⟩
  obtain ⟨A,ha,hm⟩ := F.exists_max_image Finset.card ⟨_,mem w h rfl⟩
  obtain ⟨v,hv,he,rfl⟩ := (Finset.mem_filter.mp ha).2
  exact ⟨v,hv,he,fun z hz he' => hm _ (mem z hz (he'.trans he))⟩

variable [DecidableEq I]

def liftVec (S : Finset I) (v : ↥S → ℝ) (i : I) : ℝ :=
  if hi : i ∈ S then v ⟨i,hi⟩ else 0

theorem liftVec_add (S : Finset I) (x y : ↥S → ℝ) :
    liftVec S (x+y) = liftVec S x + liftVec S y := by
  ext i
  by_cases hi : i ∈ S <;> simp [liftVec,hi]

theorem liftVec_smul (S : Finset I) (u : ℝ) (x : ↥S → ℝ) :
    liftVec S (u • x) = u • liftVec S x := by
  ext i
  by_cases hi : i ∈ S <;> simp [liftVec,hi]

def measurements (c : I → K → ℝ) (S : Finset I) (H : Finset (Finset I)) :
    (↥S → ℝ) →ₗ[ℝ] ((↥H → ℝ) × (K → ℝ)) where
  toFun x := (fun A => W (liftVec S x) A.val, observe c S (liftVec S x))
  map_add' x y := by
    rw [liftVec_add]
    apply Prod.ext
    · ext A
      simp [W, Finset.sum_add_distrib]
    · simp [observe, add_smul, Finset.sum_add_distrib]
  map_smul' u x := by
    rw [liftVec_smul]
    apply Prod.ext
    · ext A
      simp [W, Finset.mul_sum]
    · simp [observe, mul_smul, Finset.smul_sum]

theorem Base.independent (h : Base S t w)
    (hm : ∀ z, Base S t z → observe c S z = observe c S w →
        (tight S t z).card ≤ (tight S t w).card) :
    Function.Injective (measurements c S (tight S t w)) := by
  let M := measurements c S (tight S t w)
  have small : ∀ x, M x = 0 → ∀ i : ↥S, x i ≤ 0 := by
    intro x hx i
    by_contra! hpos
    have hz : ∀ A ∈ tight S t w, W (liftVec S x) A = 0 := by
      intro A ha
      exact congrFun (congrArg Prod.fst hx) ⟨A,ha⟩
    have hc : observe c S (liftVec S x) = 0 := congrArg Prod.snd hx
    have hd : 0 < liftVec S x i.val := by simpa [liftVec, i.property] using hpos
    obtain ⟨u,hb,he⟩ := h.move hz ⟨i.val,i.property,hd⟩
    have same := observe_move c S w (liftVec S x) u
    rw [hc,smul_zero,add_zero] at same
    exact (Finset.card_lt_card he).not_ge (hm _ hb same)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  ext i
  have e : M (-x) = 0 := by rw [map_neg, show M x = 0 from hx, neg_zero]
  exact le_antisymm (small x hx i) (neg_nonpos.mp (small (-x) e i))

variable [Fintype K]

theorem Base.dimension (h : Base S t w)
    (hm : ∀ z, Base S t z → observe c S z = observe c S w →
        (tight S t z).card ≤ (tight S t w).card) :
    S.card ≤ (tight S t w).card + Fintype.card K := by
  have he := LinearMap.finrank_le_finrank_of_injective (h.independent hm)
  simpa only [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe] using he

/-- At fixed color, adding at most one extra piece per measured component suffices. -/
theorem Base.color_pieces (h : Base S t w) (c : I → K → ℝ) :
    ∃ v L, Base S t v ∧ Realizes S t v L ∧ paint c L = observe c S w ∧
      L.length ≤ S.card + Fintype.card K := by
  obtain ⟨v,hv,hcol,hm⟩ := h.maximal c
  obtain ⟨L,hr,hn⟩ := hv.realize
  have he := hv.dimension hm
  exact ⟨v,L,hv,hr,(hr.painted c).trans hcol,by omega⟩

end OrderedLayers.Split

