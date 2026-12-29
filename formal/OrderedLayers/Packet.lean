import OrderedLayers.Transport

/-!
# Rational evidence for elementary functions

A packet supplies rational centres and three uniform bounds on [0,1].
The bounds control magnitude, Lipschitz variation, and evaluation error
at precision n ≥ 1. The semantic predicate is independent of the data.
-/

namespace OrderedLayers
open Set

structure Packet where
  cap : ℚ
  slope : ℚ
  loss : ℚ
  atQ : ℕ → ℚ → ℚ

namespace Packet

structure Cert (p : Packet) (f : ℝ → ℝ) : Prop where
  cap0 : 0 ≤ (p.cap : ℝ)
  slope0 : 0 ≤ (p.slope : ℝ)
  loss0 : 0 ≤ (p.loss : ℝ)
  cont : Continuous f
  bound : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ p.cap
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    |f x - f y| ≤ p.slope * |x-y|
  close : ∀ n : ℕ, 0 < n → ∀ x ∈ Icc (0:ℚ) 1,
    (n:ℝ) * |(p.atQ n x : ℝ) - f x| ≤ p.loss

variable {p q : Packet} {f g : ℝ → ℝ}

theorem real_unit {x : ℚ} (hx : x ∈ Icc (0:ℚ) 1) : (x:ℝ) ∈ Icc (0:ℝ) 1 := by
  exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩

theorem Cert.nominal (h : p.Cert f) {n : ℕ} (hn : 0 < n)
    {x : ℚ} (hx : x ∈ Icc (0:ℚ) 1) : |(p.atQ n x : ℝ)| ≤ (p.cap:ℝ) + p.loss := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := (le_mul_of_one_le_left (abs_nonneg _) h1).trans (h.close n hn x hx)
  linarith only [abs_sub_abs_le_abs_sub (p.atQ n x:ℝ) (f x),h.bound x (real_unit hx),h2]

def const (z : ℚ) : Packet := ⟨|z|,0,0,fun _ _ => z⟩
def var : Packet := ⟨1,1,0,fun _ x => x⟩

theorem cert_const (z : ℚ) : (const z).Cert (fun _ => (z:ℝ)) := by
  refine ⟨?_,?_,?_,continuous_const,?_,?_,?_⟩ <;> simp [const]

theorem cert_var : var.Cert id := by
  refine ⟨?_,?_,?_,continuous_id,?_,?_,?_⟩
  · norm_num [var]
  · norm_num [var]
  · norm_num [var]
  · intro x hx
    simpa [var,abs_of_nonneg hx.1] using hx.2
  · simp [var]
  · simp [var]

def add (p q : Packet) : Packet where
  cap := p.cap + q.cap
  slope := p.slope + q.slope
  loss := p.loss + q.loss
  atQ n x := p.atQ n x + q.atQ n x

theorem Cert.add (hp : p.Cert f) (hq : q.Cert g) :
    (p.add q).Cert (fun x => f x + g x) := by
  refine ⟨?_,?_,?_,hp.cont.add hq.cont,?_,?_,?_⟩
  · simpa [Packet.add] using add_nonneg hp.cap0 hq.cap0
  · simpa [Packet.add] using add_nonneg hp.slope0 hq.slope0
  · simpa [Packet.add] using add_nonneg hp.loss0 hq.loss0
  · intro x hx
    simpa [Packet.add] using (abs_add_le (f x) (g x)).trans
      (add_le_add (hp.bound x hx) (hq.bound x hx))
  · intro x hx y hy
    simp only [Packet.add,Rat.cast_add,add_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hp.lip x hx y hy) (hq.lip x hx y hy))
  · intro n hn x hx
    simp only [Packet.add,Rat.cast_add,add_sub_add_comm]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (hp.close n hn x hx) (hq.close n hn x hx)

def mul (p q : Packet) : Packet where
  cap := p.cap * q.cap
  slope := p.cap * q.slope + p.slope * q.cap
  loss := (p.cap+p.loss)*q.loss + p.loss*q.cap
  atQ n x := p.atQ n x * q.atQ n x

theorem prod_diff (a b c d : ℝ) :
    |a*b - c*d| ≤ |a| * |b-d| + |a-c| * |d| := by
  rw [show a*b - c*d = a*(b-d)+(a-c)*d by ring]
  simpa only [abs_mul] using abs_add_le (a*(b-d)) ((a-c)*d)

theorem Cert.mul (hp : p.Cert f) (hq : q.Cert g) :
    (p.mul q).Cert (fun x => f x * g x) := by
  refine ⟨?_,?_,?_,hp.cont.mul hq.cont,?_,?_,?_⟩
  · simpa [Packet.mul] using mul_nonneg hp.cap0 hq.cap0
  · simpa [Packet.mul] using add_nonneg (mul_nonneg hp.cap0 hq.slope0)
      (mul_nonneg hp.slope0 hq.cap0)
  · simpa [Packet.mul] using add_nonneg (mul_nonneg (add_nonneg hp.cap0 hp.loss0) hq.loss0)
      (mul_nonneg hp.loss0 hq.cap0)
  · intro x hx
    simp only [Packet.mul,Rat.cast_mul,abs_mul]
    exact mul_le_mul (hp.bound x hx) (hq.bound x hx) (abs_nonneg _) hp.cap0
  · intro x hx y hy
    simp only [Packet.mul,Rat.cast_add,Rat.cast_mul]
    refine (prod_diff _ _ _ _).trans ?_
    have h := add_le_add
      (mul_le_mul (hp.bound x hx) (hq.lip x hx y hy) (abs_nonneg _) hp.cap0)
      (mul_le_mul (hp.lip x hx y hy) (hq.bound y hy) (abs_nonneg _)
        (mul_nonneg hp.slope0 (abs_nonneg _)))
    refine h.trans (le_of_eq ?_)
    ring
  · intro n hn x hx
    simp only [Packet.mul,Rat.cast_add,Rat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (prod_diff _ _ _ _) (Nat.cast_nonneg _)).trans ?_
    have h := add_le_add
      (mul_le_mul (hp.nominal hn hx) (hq.close n hn x hx)
        (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (add_nonneg hp.cap0 hp.loss0))
      (mul_le_mul (hp.close n hn x hx) (hq.bound x (real_unit hx)) (abs_nonneg _) hp.loss0)
    refine le_trans (le_of_eq ?_) h
    ring

def sum {I : Type} (S : Finset I) (u : I → Packet) : Packet where
  cap := ∑ i ∈ S, (u i).cap
  slope := ∑ i ∈ S, (u i).slope
  loss := ∑ i ∈ S, (u i).loss
  atQ n x := ∑ i ∈ S, (u i).atQ n x

theorem cert_sum {I : Type} {u : I → Packet} {v : I → ℝ → ℝ} {S : Finset I}
    (h : ∀ i ∈ S, (u i).Cert (v i)) :
    (sum S u).Cert (fun x => ∑ i ∈ S, v i x) := by
  refine ⟨?_,?_,?_,continuous_finset_sum S (fun i hi => (h i hi).cont),?_,?_,?_⟩
  · simp only [sum,Rat.cast_sum]
    exact Finset.sum_nonneg (fun i hi => (h i hi).cap0)
  · simp only [sum,Rat.cast_sum]
    exact Finset.sum_nonneg (fun i hi => (h i hi).slope0)
  · simp only [sum,Rat.cast_sum]
    exact Finset.sum_nonneg (fun i hi => (h i hi).loss0)
  · intro x hx
    simp only [sum,Rat.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi =>
      (h i hi).bound x hx))
  · intro x hx y hy
    simp only [sum,Rat.cast_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi =>
      (h i hi).lip x hx y hy))
  · intro n hn x hx
    simp only [sum,Rat.cast_sum,← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => (h i hi).close n hn x hx)

end Packet
end OrderedLayers

