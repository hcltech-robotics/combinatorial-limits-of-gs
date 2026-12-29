import OrderedLayers.Robust

/-!
# Rational witnesses on the feasible side

A witness consists only of one rational gain per label. A strict
success can therefore be certified without any real order data.
-/

namespace OrderedLayers.RationalProblem
open Split

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] (p : RationalProblem I K)

def affirm (w : I → ℚ) : Bool :=
  decide ((∀ i, 0 ≤ w i ∧ w i ≤ 1-p.t i) ∧
    (∑ i, w i) = 1 - ∏ i, p.t i ∧
    (∀ i j, i ≠ j → w j * (1-p.t i) ≤ p.t i * w i * (1-p.t j) ∨
        w i * (1-p.t j) ≤ p.t j * w j * (1-p.t i)) ∧
    (∀ k, p.low k ≤ ∑ i, w i * p.c i k) ∧
    (∀ k, ∑ i, w i * p.c i k ≤ p.high k))

theorem affirm_iff (w : I → ℚ) :
    p.affirm w = true ↔ Packed Finset.univ p.real.t (fun i => (w i:ℝ)) ∧
      (∀ k, p.real.low k ≤ observe p.real.c Finset.univ (fun i => (w i:ℝ)) k ∧
        observe p.real.c Finset.univ (fun i => (w i:ℝ)) k ≤ p.real.high k) := by
  simp only [affirm,decide_eq_true_eq,Packed,Apart,Finset.mem_univ,forall_true_left,
    before,W,T,real,observe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · rintro ⟨hb,he,ha,hl,hh⟩
    refine ⟨⟨fun i => ?_,?_,fun i j hn => ?_⟩,fun k => ⟨?_,?_⟩⟩
    · exact_mod_cast hb i
    · exact_mod_cast he
    · exact_mod_cast ha i j hn
    · exact_mod_cast hl k
    · exact_mod_cast hh k
  · rintro ⟨⟨hb,he,ha⟩,hc⟩
    refine ⟨fun i => ?_,?_,fun i j hn => ?_,fun k => ?_,fun k => ?_⟩
    · exact_mod_cast hb i
    · exact_mod_cast he
    · exact_mod_cast ha i j hn
    · exact_mod_cast (hc k).1
    · exact_mod_cast (hc k).2

omit [Fintype I] [Fintype K] in
theorem gain_rat (L : Stack I) (h : ∀ a ∈ L, a.2 = p.real.t a.1) (i : I) :
    ∃ q : ℚ, (q:ℝ) = gain i L := by
  induction L with
  | nil => exact ⟨0,by simp [gain]⟩
  | cons a L ih =>
    obtain ⟨j,t⟩ := a
    have e : t = (p.t j:ℝ) := h (j,t) (by simp)
    obtain ⟨q,hq⟩ := ih (fun b hb => h b (by simp [hb]))
    exact ⟨(if i = j then 1-p.t j else 0) + p.t j*q, by
      simp only [gain,e,Rat.cast_add,Rat.cast_mul,apply_ite Rat.cast,Rat.cast_sub,
        Rat.cast_zero,Rat.cast_one,hq]⟩

theorem affirmation_iff (h : p.Valid) :
    (∃ w, p.affirm w = true) ↔ p.real.accepts := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_,(p.affirm_iff w).mp hw⟩
  · rintro ⟨v,hp,hv⟩
    obtain ⟨L,hl,hn⟩ := hp.realize (fun i _ => h.trans i)
    have ho := order_of_short (S := Finset.univ) (L := L)
      (fun a ha => (hl.valid a ha).1)
      (fun i hi => (hl.labels i hi).trans_lt (h.trans i).2) hn
    have hy : ∀ a ∈ L, a.2 = p.real.t a.1 :=
      fun a ha => (single_trans ho.1 a ha).trans (hl.labels _ (Finset.mem_univ _))
    choose w hw using p.gain_rat L hy
    have e : (fun i => (w i:ℝ)) = v :=
      funext fun i => (hw i).trans (hl.weights i (Finset.mem_univ _))
    refine ⟨w,(p.affirm_iff w).mpr ?_⟩
    rw [e]
    exact ⟨hp,hv⟩

end OrderedLayers.RationalProblem

