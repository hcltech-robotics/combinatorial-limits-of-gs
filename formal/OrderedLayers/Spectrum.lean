import OrderedLayers.Unsplit
import OrderedLayers.SimplexRay

/-!
# Lower bounds for four coincident labels at every nonzero opacity below one

The first three labels emit the three primary colors. The fourth emits
black. Any five pieces leave at least three singleton labels. Their gains
are separated by factors of at least 1/q, including when black is first.
Six pieces leave two singleton labels. Both arguments allow arbitrary
positive real optical masses in every piece.
-/

noncomputable section
namespace OrderedLayers.Simplex.Spectrum
open Split

variable {q e : ℝ} {L : Stack Label}

def fits (q : ℝ) (L : Stack Label) :=
  UnitPieces L ∧ through L = q^4 ∧ ∀ i : Label, remain i L = q

def gains (L : Stack Label) : Full := fun i => gain i L

def five (q : ℝ) := 4*mean q/(2+q+q^2) - mean q
def six (q : ℝ) := 4*mean q/(3+q) - mean q

theorem fits.sum (h : fits q L) : ∑ i, gains L i = 4 * mean q := by
  unfold gains
  rw [sum_gain (S := Finset.univ) (L := L) (fun _ _ => Finset.mem_univ _), h.2.1, mean]
  ring

theorem fits.count (h : fits q L) (hq : q < 1) :
    8 ≤ L.length + (singles Finset.univ L).card := by
  have he := count_singles (S := Finset.univ) (L := L) (fun _ _ => Finset.mem_univ _)
    (fun i _ => by rw [h.2.2 i]; exact hq)
  simpa [Label] using he

theorem fits.sep (h : fits q L) (hq : q < 1) {i j : Label} (hne : i ≠ j)
    (hi : i ∈ singles Finset.univ L) (hj : j ∈ singles Finset.univ L) :
    gains L j ≤ q * gains L i ∨ gains L i ≤ q * gains L j :=
  equal_separated hq h.1 hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    (h.2.2 i) (h.2.2 j)

theorem fits.hidden (h : fits q L) (obs : Observed q e (gains L)) :
    mean q - 3*e ≤ gains L (Fin.last 3) ∧ gains L (Fin.last 3) ≤ mean q + 3*e := by
  have he := h.sum
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_three] at he
  have h0 := abs_le.mp (obs 0)
  have h1 := abs_le.mp (obs 1)
  have h2 := abs_le.mp (obs 2)
  constructor <;> linarith

theorem fits.any_label (h : fits q L) (obs : Observed q e (gains L)) (i : Label) :
    mean q - 3*e ≤ gains L i ∧ gains L i ≤ mean q + 3*e := by
  by_cases he : i = Fin.last 3
  · rw [he]
    exact h.hidden obs
  have hi := obs.visible he
  have hn := (abs_nonneg _).trans (obs 0)
  constructor <;> linarith

theorem fits.pair (h : fits q L) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (obs : Observed q e (gains L)) {i j : Label}
    (hne : i ≠ j) (gap : gains L j ≤ q * gains L i) : six q ≤ e := by
  have h0 := hq.1
  have h1 := hq.2
  rw [six, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  by_cases he : i = Fin.last 3
  · have hj := (obs.visible (hne.symm.trans_eq he)).1
    have hi := mul_le_mul_of_nonneg_left (h.any_label obs i).2 h0.le
    have hp := mul_nonneg (sub_nonneg.mpr h1.le) ((abs_nonneg _).trans (obs 0))
    linarith
  · have hi := mul_le_mul_of_nonneg_left (obs.visible he).2 h0.le
    have hj := (h.any_label obs j).1
    linarith

theorem six_lower (hq : q ∈ Set.Ioo (0:ℝ) 1) (h : fits q L)
    (obs : Observed q e (gains L)) (hn : L.length ≤ 6) :
    six q ≤ e := by
  have hc := h.count hq.2
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (show 1 < (singles Finset.univ L).card by omega)
  rcases h.sep hq.2 hne hi hj with gap|gap
  · exact h.pair hq obs hne gap
  · exact h.pair hq obs hne.symm gap

theorem rest_two (h : fits q L) (obs : Observed q e (gains L)) {j k : Label}
    (hjk : j ≠ k) (hk : k = Fin.last 3) :
    4 * mean q - gains L k - gains L j ≤ 2 * (mean q + e) := by
  let U := (Finset.univ.erase k).erase j
  have jm : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk,Finset.mem_univ _⟩
  have bound : ∑ s ∈ U, gains L s ≤ ∑ _s ∈ U, (mean q + e) := by
    apply Finset.sum_le_sum
    intro s hs
    have hs' := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    exact (obs.visible (hs'.trans_eq hk)).2
  have card : U.card = 2 := by
    rw [Finset.card_erase_of_mem jm,Finset.card_erase_of_mem (Finset.mem_univ k)]
    rfl
  rw [Finset.sum_const,card,two_nsmul] at bound
  unfold U at bound
  rw [Finset.sum_erase_eq_sub jm,Finset.sum_erase_eq_sub (Finset.mem_univ k),h.sum] at bound
  linarith

theorem rest_one (h : fits q L) (obs : Observed q e (gains L))
    {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : i = Fin.last 3) :
    mean q - e ≤ 4 * mean q - gains L i - gains L j - gains L k := by
  let U := ((Finset.univ.erase i).erase j).erase k
  have jm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have km : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr
    ⟨hjk.symm,Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ _⟩⟩
  have bound : ∑ _s ∈ U, (mean q - e) ≤ ∑ s ∈ U, gains L s := by
    apply Finset.sum_le_sum
    intro s hs
    have hs' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).1
    exact (obs.visible (hs'.trans_eq hi)).1
  have card : U.card = 1 := by
    rw [Finset.card_erase_of_mem km, Finset.card_erase_of_mem jm,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    rfl
  rw [Finset.sum_const,card,one_nsmul] at bound
  unfold U at bound
  rw [Finset.sum_erase_eq_sub km,Finset.sum_erase_eq_sub jm,
    Finset.sum_erase_eq_sub (Finset.mem_univ i),h.sum] at bound
  exact bound

theorem fits.triple (h : fits q L) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (obs : Observed q e (gains L)) {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (gap₁ : gains L j ≤ q*gains L i) (gap₂ : gains L k ≤ q*gains L j) :
    five q ≤ e := by
  have h0 := hq.1
  have h1 := hq.2
  have hn := (abs_nonneg _).trans (obs 0)
  have hm : 0 ≤ mean q := div_nonneg
    (sub_nonneg.mpr (pow_le_one₀ h0.le h1.le)) (by norm_num)
  have hgap := mul_le_mul_of_nonneg_left gap₁ h0.le
  rw [five, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  by_cases hk : k = Fin.last 3
  · have rest := rest_two h obs hjk hk
    have hi := (obs.visible (hik.trans_eq hk)).2
    have p := mul_le_mul_of_nonneg_left hi h0.le
    have p' := mul_le_mul_of_nonneg_left hi (sq_nonneg q)
    linarith
  have hk' := (obs.visible hk).1
  by_cases hi : i = Fin.last 3
  · have rest := rest_one h obs hij hik hjk hi
    have hrest := mul_le_mul_of_nonneg_left rest (sq_nonneg q)
    have hα := mul_le_mul_of_nonneg_left (hk'.trans gap₂) h0.le
    have hβ := mul_le_mul_of_nonneg_left hk' (sq_nonneg q)
    have hδ := mul_nonneg (mul_nonneg h0.le (sq_nonneg (q-1))) (add_nonneg hn hm)
    apply le_of_mul_le_mul_left _ (show 0 < 1 + q by positivity)
    linarith only [hgap,gap₂,hk',hrest,hα,hβ,hδ]
  · have hu := mul_le_mul_of_nonneg_left (obs.visible hi).2 (sq_nonneg q)
    have hp := mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr h1.le)) (add_nonneg hn hm)
    linarith

theorem five_lower (hq : q ∈ Set.Ioo (0:ℝ) 1) (h : fits q L)
    (obs : Observed q e (gains L)) (hn : L.length ≤ 5) :
    five q ≤ e := by
  let F := singles Finset.univ L
  have hc : 8 ≤ L.length + F.card := h.count hq.2
  obtain ⟨i,hi,hmax⟩ := F.exists_max_image (gains L) (Finset.card_pos.mp (by omega))
  have h2 : 1 < (F.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j,jm,k,km,hjk⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hji,hj⟩ := Finset.mem_erase.mp jm
  obtain ⟨hki,hk⟩ := Finset.mem_erase.mp km
  have small : ∀ s ∈ F, s ≠ i → gains L s ≤ q*gains L i := by
    intro s hs hne
    rcases h.sep hq.2 hne hs hi with g|g
    · have hm := mul_le_mul_of_nonneg_left (hmax s hs) hq.1.le
      exact (hmax s hs).trans (g.trans hm)
    · exact g
  rcases h.sep hq.2 hjk hj hk with g|g
  · exact h.triple hq obs hji.symm hki.symm hjk (small j hj hji) g
  · exact h.triple hq obs hki.symm hji.symm hjk.symm (small k hk hki) g

end OrderedLayers.Simplex.Spectrum

