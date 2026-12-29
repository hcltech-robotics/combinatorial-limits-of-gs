import OrderedLayers.Packing

/-!
# Relation to the Gaussian multiple-access channel

This is an algebraic correspondence with the rate-splitting literature,
not a new coding theorem. Let noise power N = T(S), user power P_i = w_i,
and exp(2 R_i) = 1/t_i for rates measured in nats. The subset capacity
bound is N (1/T(U) - 1) ≤ W(U). The noise-plus-interference level of i
is its transmission interval's lower endpoint. See Rimoldi & Urbanke
(1996) and Mao et al., arXiv:1608.03663, Fig. 1 and Eq. 10.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {S U : Finset I} {t w : I → ℝ}

theorem mac_subset (hu : ∀ k ∈ S, 0 < t k ∧ t k < 1) (hs : U ⊆ S)
    (hf : W w S = 1-T t S) :
    T t S * (1 / T t U - 1) ≤ W w U ↔ W w (S \ U) ≤ 1-T t (S \ U) := by
  have hp : 0 < T t U := Finset.prod_pos fun i hi => (hu i (hs hi)).1
  have e : T t S * (1 / T t U - 1) = T t (S \ U) - T t S := by
    rw [mul_sub,mul_one,← tdiff t hs,mul_assoc,mul_one_div,div_self hp.ne',mul_one]
  rw [e]
  have h := wdiff w hs
  constructor <;> intro <;> linarith

theorem mac_iff (hu : ∀ k ∈ S, 0 < t k ∧ t k < 1) (hf : W w S = 1-T t S) :
    Base S t w ↔ ∀ U ⊆ S, T t S * (1 / T t U - 1) ≤ W w U := by
  constructor
  · intro h U hs
    exact (mac_subset hu hs hf).mpr (h.cap _ Finset.sdiff_subset)
  · intro h
    refine ⟨hu,?_,hf⟩
    intro U hs
    have he := (mac_subset hu (show S \ U ⊆ S from Finset.sdiff_subset) hf).mp
      (h _ Finset.sdiff_subset)
    rwa [Finset.sdiff_sdiff_eq_self hs] at he

omit [DecidableEq I] in
theorem mac_interval (P t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) :
    P / (1/t-1) = t * (P/(1-t)) ∧ P / (1/t-1) + P = P/(1-t) := by
  have hp := h.1
  have hq := sub_pos.mpr h.2
  rw [div_sub_one hp.ne', div_div_eq_mul_div]
  constructor <;> field_simp
  ring

end OrderedLayers.Split
