import OrderedLayers.Witnesses

/-!
# Exact error frontier along the opacity axis

For any finite nondegenerate segment and any common Gaussian shape, each
piece budget has a necessary and attainable tolerance. All parts of the
theorem quantify over one shared stack for the RGB components.
-/

noncomputable section
namespace OrderedLayers.Simplex
open Split Gaussian Spectrum

variable {a b q : ℝ} {L : Stack Label} (g : Shape) (hab : a < b)
  (hq : q ∈ Set.Ioo (0:ℝ) 1)

theorem fits_iff :
    (tetra g hab (Set.Ioo_subset_Ioc_self hq)).StackAt Finset.univ a b L ↔ fits q L := by
  let hq' : q ∈ Set.Ioc (0:ℝ) 1 := ⟨hq.1,hq.2.le⟩
  let r := tetra g hab hq'
  have ht : tr (r.total Finset.univ) a b = q^4 := by
    have he : ∀ i : Label, tr (r.density i) a b = q := isolated g hab hq'
    rw [tr, r.total_depth, ← Finset.sum_neg_distrib, Real.exp_sum]
    change ∏ i : Label, tr (r.density i) a b = _
    simp [he, Label]
  constructor
  · intro h
    exact ⟨fun p hp => (h.valid p hp).2,h.pass.trans ht,
      fun i => (h.labels i (Finset.mem_univ _)).trans (isolated g hab hq' i)⟩
  · intro h
    exact ⟨fun p hp => ⟨Finset.mem_univ _,h.1 p hp⟩,h.2.1.trans ht.symm,
      fun i _ => (h.2.2 i).trans (isolated g hab hq' i).symm⟩

theorem pieces_color (k : Fin 3) :
    paint (tetra g hab (Set.Ioo_subset_Ioc_self hq)).color L k = gains L k.castSucc := by
  rw [paint_by_gain _ (S := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp [Finset.sum_apply, tetra, gains]

theorem within_iff (n : ℕ) (e : ℝ) :
    (tetra g hab (Set.Ioo_subset_Ioc_self hq)).within Finset.univ a b n e ↔
      ∃ L, fits q L ∧ L.length ≤ n ∧ Observed q e (gains L) := by
  simp only [Ray.within, fits_iff g hab hq, Close, pieces_color g hab hq, integrated, Observed]

theorem budget_threshold (n : ℕ) (e e₀ : ℝ)
    (lower : ∀ {L}, fits q L → Observed q e (gains L) → L.length ≤ n → e₀ ≤ e)
    (len : L.length ≤ n) (witness : fits q L ∧ Observed q e₀ (gains L)) :
    (tetra g hab (Set.Ioo_subset_Ioc_self hq)).within Finset.univ a b n e ↔ e₀ ≤ e := by
  rw [within_iff g hab hq]
  constructor
  · rintro ⟨_,h,hn,obs⟩
    exact lower h obs hn
  · intro he
    exact ⟨_,witness.1,len,fun k => (witness.2 k).trans he⟩

theorem frontier (e : ℝ) :
    let r := tetra g hab (Set.Ioo_subset_Ioc_self hq)
    (r.within Finset.univ a b 4 e ↔ mean q - fourth q ≤ e) ∧
    (r.within Finset.univ a b 5 e ↔ five q ≤ e) ∧
    (r.within Finset.univ a b 6 e ↔ six q ≤ e) ∧
    (r.within Finset.univ a b 7 e ↔ 0 ≤ e) := by
  intro r
  refine ⟨?_, budget_threshold g hab hq 5 _ _ (five_lower hq) (by exact le_refl 5)
      ⟨fit5 hq, five_upper hq⟩,
    budget_threshold g hab hq 6 _ _ (six_lower hq) (by exact le_refl 6)
      ⟨fit6 hq, six_upper hq⟩,
    budget_threshold g hab hq 7 _ _ (fun _ obs _ => (abs_nonneg _).trans (obs 0))
      (by exact le_refl 7) ⟨fit7 hq, seven_upper hq⟩⟩
  have hp : ∀ i ∈ (Finset.univ : Finset Label), r.transAt a b i < 1 := by
    intro i _
    unfold r
    rw [isolated]
    exact hq.2
  change r.within Finset.univ a b (Finset.univ : Finset Label).card e ↔ _
  rw [r.within_unsplit hab.le hp, ← best_le_iff]
  exact physical_one g hab (Set.Ioo_subset_Ioc_self hq) e

theorem seven_necessary (L : Stack Label)
    (h : (tetra g hab (Set.Ioo_subset_Ioc_self hq)).StackAt Finset.univ a b L)
    (hc : paint (tetra g hab (Set.Ioo_subset_Ioc_self hq)).color L =
      (tetra g hab (Set.Ioo_subset_Ioc_self hq)).target Finset.univ a b) :
    7 ≤ L.length := by
  by_contra! bad
  have he := (frontier g hab hq 0).2.2.1.mp
    ⟨L,h,by omega,fun k => by rw [hc,sub_self,abs_zero]⟩
  have h0 := hq.1
  have h1 := hq.2
  have hm : 0 < mean q := div_pos
    (sub_pos.mpr (pow_lt_one₀ h0.le h1 (by decide))) (by norm_num)
  rw [six, sub_nonpos, div_le_iff₀ (by positivity)] at he
  linarith [mul_lt_of_lt_one_right hm h1]

theorem piece_thresholds (e : ℝ) :
    let h : (1/4:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
    let r := tetra g hab h
    (r.within Finset.univ a b 4 e ↔ 243/1024 ≤ e) ∧
    (r.within Finset.univ a b 5 e ↔ 6885/37888 ≤ e) ∧
    (r.within Finset.univ a b 6 e ↔ 765/13312 ≤ e) ∧
    (r.within Finset.univ a b 7 e ↔ 0 ≤ e) := by
  have h : (1/4:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have he := frontier g hab h e
  norm_num [five, six, mean, fourth] at he
  exact he

end OrderedLayers.Simplex

