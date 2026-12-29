import OrderedLayers.OneFork

/-!
# Two-leaf refutations with imperfect colour separation

A channel reads a label to within γ when the label scores at least
1−γ and every other label scores at most γ. A joint contraction estimate
charges γ times total absorption only once.
-/

noncomputable section
namespace OrderedLayers
open Split
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
  {i j : I} {u v : K} {γ a b ε : ℝ}

def NearRead (c : I → K → ℝ) (u : K) (i : I) (γ : ℝ) :=
  1-γ ≤ c i u ∧ ∀ j, j ≠ i → c j u ≤ γ

namespace Ray
variable (r : Ray I K)

omit [Fintype K] in
theorem reading (hr : NearRead r.color u i γ) {w : I → ℝ} (hw : ∀ k, 0 ≤ w k) :
    (1-γ)*w i ≤ observe r.color Finset.univ w u ∧
      observe r.color Finset.univ w u ≤ (1-γ)*w i + γ*W w Finset.univ := by
  have h₀ (k : I) :
      (if k = i then 1-γ else 0) ≤ r.color k u ∧
        r.color k u ≤ (if k = i then 1-γ else 0)+γ := by
    by_cases hk : k = i
    · subst k
      simpa using And.intro hr.1 (r.unit i u).2
    · simp only [if_neg hk,zero_add]
      exact ⟨(r.unit k u).1,hr.2 k hk⟩
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_left (h₀ k).1 (hw k))
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_left (h₀ k).2 (hw k))
  simp only [observe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,W]
  simpa [mul_add,mul_ite,Finset.sum_add_distrib,Finset.mul_sum,mul_comm] using And.intro h₁ h₂

omit [Fintype K] in
theorem fitted_gain (h : Base Finset.univ (r.transAt a b) (r.weight Finset.univ a b))
    (hr : NearRead r.color u i γ) {x : I → ℝ} (hx : (r.query a b ε).Fits x) :
    |(1-γ)*(x i-r.weight Finset.univ a b i)| ≤
      ε + γ*(1-T (r.transAt a b) Finset.univ) := by
  have hn : ∀ k, 0 ≤ r.weight Finset.univ a b k := by
    intro k
    have hk := Finset.mem_univ k
    rw [← h.top_length hk]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (h.top_pos hk).le (h.unit k hk).2.le)
  have ht := r.reading hr hn
  have hh := r.reading hr (fun k => (hx.1 k).1)
  have hc := hx.2.2 u
  simp only [query,r.target_vector] at hc
  rw [h.full] at ht
  rw [hx.2.1] at hh
  simp only [query] at hh
  unfold observe at ht hh hc
  rw [abs_le]
  constructor <;> linarith only [ht,hh,hc]

omit [Fintype K] in
theorem deny_direction
    (h : Base Finset.univ (r.transAt a b) (r.weight Finset.univ a b))
    (hg : γ ≤ 1) (hu : NearRead r.color u i γ) (hv : NearRead r.color v j γ)
    (gap : let t := r.transAt a b
           let w := r.weight Finset.univ a b
           (1-t i*t j)*(ε+γ*(1-T t Finset.univ)) <
             (1-γ)*((1-t i)*w j - t i*(1-t j)*w i)) :
    ¬((r.query a b ε).system {(i,j)}).feasible := by
  intro hf
  obtain ⟨x,hx,hd⟩ := ((r.query a b ε).feasible_iff _).mp hf
  have hi := h.unit i (Finset.mem_univ _)
  have hj := h.unit j (Finset.mem_univ _)
  have x₀ := mul_le_mul_of_nonneg_left (abs_le.mp (r.fitted_gain h hu hx)).2
    (mul_nonneg hi.1.le (sub_nonneg.mpr hj.2.le))
  have x₁ := mul_le_mul_of_nonneg_left (abs_le.mp (r.fitted_gain h hv hx)).1
    (sub_nonneg.mpr hi.2.le)
  have ho : before (r.transAt a b) x i j := hd (i,j) (by simp)
  unfold before at ho
  have x₂ := mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hg)
  dsimp only at gap
  linarith only [x₀,x₁,x₂,gap]

theorem spill_refutation (hab : a ≤ b) (hp : ∀ k, 0 < depth (r.density k) a b)
    (hne : i ≠ j) (hg : γ ≤ 1)
    (hu : NearRead r.color u i γ) (hv : NearRead r.color v j γ)
    (gap : let t := r.transAt a b
           let w := r.weight Finset.univ a b
           (1-t i*t j)*(ε+γ*(1-T t Finset.univ)) <
             (1-γ)*((1-t i)*w j - t i*(1-t j)*w i))
    (rev : let t := r.transAt a b
           let w := r.weight Finset.univ a b
           (1-t j*t i)*(ε+γ*(1-T t Finset.univ)) <
             (1-γ)*((1-t j)*w i - t j*(1-t i)*w j)) :
    ∃ q s, (r.query a b ε).checks ∅ (.fork i j (.leaf q) (.leaf s)) := by
  have h := of_ray r Finset.univ hab (fun k _ => hp k)
  have h0 (k : I) : 0 ≤ 1-(r.query a b ε).t k :=
    sub_nonneg.mpr (r.trans_unit hab k).2
  obtain ⟨q,hq⟩ := ((r.query a b ε).system {(i,j)}).complete h0
    (r.deny_direction h hg hu hv gap)
  obtain ⟨s,hs⟩ := ((r.query a b ε).system {(j,i)}).complete h0
    (r.deny_direction h hg hv hu rev)
  exact ⟨q,s,hne,hq,hs⟩

end Ray
end OrderedLayers

