import OrderedLayers.Refutation

/-!
# Proofs from optical-depth cells, without an exact target integral

A ray that fails at closed tolerance admits both a finite cut and a finite
tree refuting its enlarged color box. The converse is exact. Nodes use
only the isolated transmissions, palette and interval endpoints.
-/

noncomputable section
namespace OrderedLayers.Ray
open Split

variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
  (r : Ray I K) {a b h : ℝ}

def band (a b : ℝ) (lo hi : K → ℝ) : Problem I K where
  t := r.transAt a b
  c := r.color
  low := lo
  high := hi

omit [Fintype K] in
theorem band_iff (hab : a ≤ b) (hp : ∀ i, 0 < depth (r.density i) a b) (lo hi : K → ℝ) :
    (r.band a b lo hi).accepts ↔
    ∃ l, IsOrder Finset.univ l ∧
      ∀ k, lo k ≤ (r.layers hab).render l k ∧ (r.layers hab).render l k ≤ hi k := by
  have hu := (of_ray r Finset.univ hab (fun i _ => hp i)).unit
  have ht := fun i hi => (hu i hi).2
  unfold Problem.accepts band
  dsimp only
  constructor
  · rintro ⟨w,hp',he⟩
    obtain ⟨L,hl,hn⟩ := hp'.realize hu
    obtain ⟨ho,hc⟩ := (of_realizes hl).unsplit hab ht hn
    refine ⟨L.map Prod.fst,ho,?_⟩
    rw [← hc,hl.painted]
    exact he
  · rintro ⟨l,ho,he⟩
    obtain ⟨L,hl,hn,hc⟩ := r.order_stack hab ht ho
    have hd := (hl.unsplit hab ht hn.le).1.1
    have h' := hl.as_realization
    refine ⟨_,h'.packed hu (fun i _ => List.nodup_iff_count_le_one.mp hd i),?_⟩
    rw [← hc,h'.painted] at he
    exact he

def cellQuery (P : Cut (r.total Finset.univ) h a b) (ε : ℝ) :=
  r.band a b (fun k => P.lo (r.source Finset.univ k) - ε)
    (fun k => P.hi (r.source Finset.univ k) + ε)

theorem cell_sound (hab : a ≤ b) (hp : ∀ i, 0 < depth (r.density i) a b)
    (P : Cut (r.total Finset.univ) h a b) (ε : ℝ)
    (proof : Problem.Tree I K) (hc : (r.cellQuery P ε).checks ∅ proof) :
    ¬Feasible (r.layers hab) Finset.univ (r.target Finset.univ a b) ε := by
  have hn := (Problem.reject_iff (r.cellQuery P ε) (fun i => (r.trans_unit hab i).2)).mp ⟨proof,hc⟩
  rintro ⟨l,ho,he⟩
  apply hn
  rw [cellQuery,r.band_iff hab hp]
  refine ⟨l,ho,fun k => ?_⟩
  obtain ⟨hl,hu⟩ := P.enclosed (r.channel Finset.univ k)
  have hd := abs_le.mp (he k)
  unfold target at hd
  constructor <;> linarith

variable [Nonempty K]

theorem cell_complete (hab : a ≤ b) (hp : ∀ i, 0 < depth (r.density i) a b)
    (P : Cut (r.total Finset.univ) h a b) (ε : ℝ)
    (gap : ε + h/4 * (1-tr (r.total Finset.univ) a b) < r.optimalError Finset.univ hab) :
    ∃ proof, (r.cellQuery P ε).checks ∅ proof := by
  rw [Problem.reject_iff _ (fun i => (r.trans_unit hab i).2),cellQuery,r.band_iff hab hp]
  rintro ⟨l,ho,he⟩
  apply gap.not_ge
  apply best_le_iff.mpr
  refine ⟨l,ho,fun k => ?_⟩
  obtain ⟨hl,hu⟩ := P.enclosed (r.channel Finset.univ k)
  have hd := P.width (r.channel Finset.univ k)
  specialize he k
  unfold target
  rw [abs_le]
  constructor <;> linarith

theorem cell_refutation_iff (hab : a ≤ b) (hp : ∀ i, 0 < depth (r.density i) a b) (ε : ℝ) :
    (¬Feasible (r.layers hab) Finset.univ (r.target Finset.univ a b) ε) ↔
    ∃ h : ℝ, 0 < h ∧ ∃ (P : Cut (r.total Finset.univ) h a b) (proof : Problem.Tree I K),
      (r.cellQuery P ε).checks ∅ proof := by
  constructor
  · intro hn
    rw [← best_le_iff,not_le] at hn
    let d := r.optimalError Finset.univ hab - ε
    have hd : 0 < d := sub_pos.mpr hn
    obtain ⟨P⟩ := Cut.exists_cut (r.total_cont Finset.univ) hd hab
    refine ⟨d,hd,P,r.cell_complete hab hp P ε ?_⟩
    have ht : d/4 * (1-tr (r.total Finset.univ) a b) ≤ d/4 :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ (tr_pos _ _ _).le)
    unfold d at hd ht
    linarith
  · rintro ⟨_,_,P,proof,hc⟩
    exact r.cell_sound hab hp P ε proof hc

end OrderedLayers.Ray
