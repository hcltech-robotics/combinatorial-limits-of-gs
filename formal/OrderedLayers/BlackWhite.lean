import OrderedLayers.Balance
import OrderedLayers.Weights
import OrderedLayers.Gaussian

/-!
# A tolerance decision with a target forced by the Gaussian integral

All labels have one common normalized Gaussian shape and rational opacity
expressions. White weights specify their opacities. The sole black label
has the same optical mass as all the white ones together. A complete
order is adequate at the stated tolerance exactly when the integer
weights allow an equal partition. The bit-size analysis is in the note.
-/

noncomputable section
namespace OrderedLayers.Balance.Data
open Gaussian Tones

variable {I : Type} [DecidableEq I] (D : Data I) {a b : ℝ}

def labels := insert D.black D.white
def alpha (i : I) := if i ∈ D.white then D.z i else 1-D.T

theorem alpha_unit (i : I) : D.alpha i ∈ Set.Ioo (0:ℝ) 1 := by
  unfold alpha
  split
  · exact D.z_unit ‹_›
  · exact ⟨sub_pos.mpr D.T_unit.2,sub_lt_self _ D.T_unit.1⟩

def scene (g : Shape) (hab : a < b) : Ray I (Fin 3) where
  density i := calibrated g a b (D.alpha i)
  color i _ := if i = D.black then 0 else 1
  cont _ := calibrated_cont _ _ _ _
  pos i := calibrated_nonneg g hab ⟨(D.alpha_unit i).1.le,(D.alpha_unit i).2⟩
  unit _ _ := by split <;> simp

variable (g : Shape) (hab : a < b)

theorem black_trans : (D.scene g hab).transAt a b D.black = D.T := by
  have ht : D.alpha D.black = 1-D.T := if_neg D.fresh
  change tr (calibrated g a b (D.alpha D.black)) a b = _
  rw [calibrated_transmission _ hab (D.alpha_unit _).2,ht,sub_sub_cancel]

theorem white_trans {i : I} (hi : i ∈ D.white) :
    (D.scene g hab).transAt a b i = 1 - D.z i := by
  have ht : D.alpha i = D.z i := if_pos hi
  change tr (calibrated g a b (D.alpha i)) a b = _
  rw [calibrated_transmission _ hab (D.alpha_unit _).2,ht]

theorem pass_U {U : Finset I} (hu : U ⊆ D.white) :
    ∏ i ∈ U, (D.scene g hab).transAt a b i = D.P U :=
  Finset.prod_congr rfl fun _ hi => D.white_trans g hab (hu hi)

theorem pass_all : tr ((D.scene g hab).total D.labels) a b = D.T^2 := by
  rw [tr,Ray.total_depth,← Finset.sum_neg_distrib,Real.exp_sum]
  change ∏ i ∈ D.labels, (D.scene g hab).transAt a b i = _
  rw [labels, Finset.prod_insert D.fresh,D.black_trans g hab,
    D.pass_U g hab (Finset.Subset.refl _),sq]
  rfl

theorem coincide (x : ℝ) :
    ∑ i ∈ D.white, (D.scene g hab).density i x = (D.scene g hab).density D.black x := by
  have hz : ∑ i ∈ D.white, Real.log (1-D.alpha i) = Real.log (1-D.alpha D.black) := by
    have e : 1-D.alpha D.black = D.T := by simp [alpha,D.fresh]
    rw [e,T,P,Real.log_prod _ _ (fun i hi => (sub_pos.mpr (D.z_unit hi).2).ne')]
    exact Finset.sum_congr rfl fun i hi => by simp [alpha,hi]
  change ∑ i ∈ D.white, calibrated g a b (D.alpha i) x = calibrated g a b (D.alpha D.black) x
  simp only [calibrated,← Finset.sum_mul,← Finset.sum_div,Finset.sum_neg_distrib,hz]

theorem forced_target (k : Fin 3) :
    (D.scene g hab).target D.labels a b k = (1-D.T^2)/2 := by
  let r := D.scene g hab
  have he : ∀ x, r.source D.labels k x = r.total D.labels x * (1/2) := by
    intro x
    have hc : r.color D.black k = 0 := by simp [r,scene]
    have hw : ∑ i ∈ D.white, r.density i x * r.color i k = r.density D.black x := by
      rw [← show ∑ i ∈ D.white, r.density i x = _ from D.coincide g hab x]
      apply Finset.sum_congr rfl
      intro i hi
      have hn : i ≠ D.black := fun e => D.fresh (e ▸ hi)
      simp [r,scene,hn]
    rw [Ray.source,Ray.total,labels,Finset.sum_insert D.fresh,Finset.sum_insert D.fresh,
      hw,hc,mul_zero,zero_add,show ∑ i ∈ D.white, r.density i x = _ from D.coincide g hab x]
    ring
  change radiance (r.total D.labels) (r.source D.labels k) a b = _
  rw [constant_mix (r.total_cont _) _ _ _ he,
    show tr (r.total D.labels) a b = D.T^2 from D.pass_all g hab]
  ring

theorem splitOrder {l : List I} (hl : IsOrder D.labels l) :
    ∃ u v, l = u ++ D.black :: v := by
  apply List.append_of_mem
  rw [← List.mem_toFinset,hl.2,labels]
  exact Finset.mem_insert_self _ _

theorem prior {u v : List I} (hl : IsOrder D.labels (u ++ D.black :: v)) :
    u.toFinset ⊆ D.white := by
  have ho : IsOrder D.labels (D.black :: (u++v)) := (order_perm hl).mpr List.perm_middle.symm
  have he := (cons_iff.mp ho).2.2
  rw [labels,Finset.erase_insert D.fresh] at he
  intro i hi
  rw [← he,List.mem_toFinset,List.mem_append]
  exact Or.inl (List.mem_toFinset.mp hi)

theorem place {U : Finset I} (hu : U ⊆ D.white) :
    IsOrder D.labels (U.toList ++ D.black :: (D.white \ U).toList) := by
  suffices h : IsOrder D.labels (D.black :: (U.toList ++ (D.white \ U).toList)) from
    (order_perm h).mpr List.perm_middle
  rw [cons_iff, labels,Finset.erase_insert D.fresh]
  refine ⟨Finset.mem_insert_self _ _, List.nodup_append.mpr
    ⟨U.nodup_toList,(D.white \ U).nodup_toList,?_⟩,?_⟩
  · intro i hi j hj he
    subst j
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).2 (Finset.mem_toList.mp hi)
  · rw [List.toFinset_append, Finset.toList_toFinset, Finset.toList_toFinset, Finset.union_comm,
      Finset.sdiff_union_of_subset hu]

theorem black_gain {u v : List I} (hl : IsOrder D.labels (u ++ D.black :: v)) :
    (D.scene g hab).layerWeight a b (u ++ D.black :: v) D.black =
      D.P u.toFinset * (1-D.T) := by
  let r := D.scene g hab
  have hu : D.black ∉ u := fun hi => D.fresh (D.prior hl (List.mem_toFinset.mpr hi))
  have h0 := r.weight_absent hu a b
  have h1 := r.weight_first hl.1.of_append_right a b
  have hp : prod (r.transAt a b) u = D.P u.toFinset := by
    rw [prod,← List.prod_toFinset _ hl.1.of_append_left]
    exact D.pass_U g hab (D.prior hl)
  unfold Ray.layerWeight at *
  change bias (r.transAt a b) (fun j => if D.black = j then 1 else 0) (u ++ D.black :: v) = _
  rw [bias_append,h0,zero_add,hp,h1,show r.transAt a b D.black = D.T from D.black_trans g hab]

theorem error {u v : List I} (hl : IsOrder D.labels (u ++ D.black :: v)) (k : Fin 3) :
    |((D.scene g hab).layers hab.le).render (u ++ D.black :: v) k -
      (D.scene g hab).target D.labels a b k| = D.discrepancy u.toFinset := by
  let r := D.scene g hab
  let s : I → ℝ := fun j => if D.black = j then 1 else 0
  have hc : ∀ i c, r.color i c = 1 + (-1) * s i := by
    intro i c
    by_cases he : D.black = i
    · subst i
      simp [s,r,scene]
    · simp [s,r,scene,he,Ne.symm he]
  have hb : bias (r.transAt a b) s (u ++ D.black :: v) = D.P u.toFinset * (1-D.T) :=
    D.black_gain g hab hl
  rw [D.forced_target g hab k]
  change |(r.layers hab.le).render (u ++ D.black :: v) k - _| = _
  rw [r.affine_layers s hab.le (fun _ => 1) (fun _ => -1) hc, r.trans_product hl,
    show tr (r.total D.labels) a b = _ from D.pass_all g hab,hb,discrepancy]
  have he : (1-D.T^2)*1 + (-1)*(D.P u.toFinset*(1-D.T)) - (1-D.T^2)/2 =
      -(1-D.T) * (D.P u.toFinset - (1+D.T)/2) := by ring
  rw [he,abs_mul,abs_neg,abs_of_pos (sub_pos.mpr D.T_unit.2)]

theorem yes (hy : D.partition) :
    (D.scene g hab).optimalError D.labels hab.le ≤ D.scale / 16 := by
  obtain ⟨U,hu,hb⟩ := hy
  rw [Ray.optimalError,best_le_iff]
  refine ⟨_,D.place hu,fun k => ?_⟩
  rw [D.error g hab (D.place hu),Finset.toList_toFinset]
  exact D.good hu hb

theorem no (hn : ¬ D.partition) :
    7 * D.scale / 16 ≤ (D.scene g hab).optimalError D.labels hab.le := by
  let r := D.scene g hab
  have hf : Feasible (r.layers hab.le) D.labels (r.target D.labels a b)
      (r.optimalError D.labels hab.le) := (best_le_iff ..).mp le_rfl
  obtain ⟨l,hl,hc⟩ := hf
  obtain ⟨u,v,rfl⟩ := D.splitOrder hl
  have hp := D.prior hl
  have hb : ¬ D.balanced u.toFinset := fun h => hn ⟨_,hp,h⟩
  have he := hc 0
  unfold r at he
  rw [D.error g hab hl] at he
  exact (D.bad hp hb).trans he

/-- One direction is a witness with slack. The opposite direction is a
uniform exclusion for every ordering. The scale is strictly positive. -/
theorem partition_iff :
    Feasible ((D.scene g hab).layers hab.le) D.labels ((D.scene g hab).target D.labels a b)
      (D.scale / 4) ↔ D.partition := by
  rw [← best_le_iff]
  change (D.scene g hab).optimalError D.labels hab.le ≤ _ ↔ _
  constructor
  · intro he
    by_contra hn
    linarith [D.no g hab hn,D.scale_pos]
  · intro hy
    linarith [D.yes g hab hy,D.scale_pos]

end OrderedLayers.Balance.Data

