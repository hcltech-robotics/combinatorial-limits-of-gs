import OrderedLayers.Gaussian

/-!
# The four-color simplex

Three primary colors and black have identical profiles. Cumulative products
are geometric. Black is treated as an extra coordinate for mass accounting
only. The error is measured in ordinary RGB.
-/

noncomputable section
namespace OrderedLayers.Simplex

abbrev Label := Fin 4
abbrev RGB := Fin 3 → ℝ
abbrev Full := Label → ℝ
abbrev Valid (l : List Label) := IsOrder Finset.univ l

def first (q : ℝ) := 1-q
def second (q : ℝ) := q*(1-q)
def third (q : ℝ) := q^2*(1-q)
def fourth (q : ℝ) := q^3*(1-q)
def mean (q : ℝ) := (1-q^4)/4

def mass (q : ℝ) : List Label → Full
  | [] => 0
  | i :: l => fun k => (if i = k then 1-q else 0) + q * mass q l k

theorem four_labels {l : List Label} (h : Valid l) :
    ∃ i j k r : Label, l = [i,j,k,r] := by
  have len : l.length = 4 := by simpa using h.length_eq
  match l with
  | [] => simp at len
  | [_] => simp at len
  | [_,_] => simp at len
  | [_,_,_] => simp at len
  | [i,j,k,r] => exact ⟨i,j,k,r,rfl⟩
  | _::_::_::_::_::_ => simp at len

theorem sum_mass (q : ℝ) (l : List Label) :
    ∑ k, mass q l k = 1-q^l.length := by
  induction l with
  | nil => simp [mass]
  | cons i l ih =>
    rw [mass, Finset.sum_add_distrib, ← Finset.mul_sum, ih, List.length_cons, pow_succ]
    simp
    ring

theorem sum_four (q : ℝ) {l : List Label} (h : Valid l) :
    ∑ k, mass q l k = 4 * mean q := by
  rw [sum_mass, h.length_eq]
  simp only [Finset.card_univ, Fintype.card_fin, mean]
  ring

theorem rank_order {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    fourth q ≤ third q ∧ third q ≤ second q ∧ second q ≤ first q ∧
    2*mean q ≤ first q + fourth q := by
  have hp := sub_nonneg.mpr hq.2
  have hu := hq.1
  unfold fourth third second first mean
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hq.2) hp
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu hq.2) hp
  · exact mul_le_of_le_one_left hp hq.2
  · have h0 : 0 ≤ (1-q)^3*(1+q) := by positivity
    linarith

theorem positions (q : ℝ) {i j k r : Label} (h : Valid [i,j,k,r]) :
    mass q [i,j,k,r] i = first q ∧ mass q [i,j,k,r] j = second q ∧
    mass q [i,j,k,r] k = third q ∧ mass q [i,j,k,r] r = fourth q := by
  have hn := h.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨hij, hik, hir⟩, ⟨hjk, hjr⟩, hkr, _⟩ := hn
  simp [mass, hij, hik, hir, hjk, hjr, hkr, Ne.symm hij, Ne.symm hik, Ne.symm hir,
    Ne.symm hjk, Ne.symm hjr, Ne.symm hkr, first, second, third, fourth]
  ring_nf
  simp

theorem extremes {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {l : List Label} (h : Valid l) :
    ∃ i j, i ≠ j ∧ mass q l i = first q ∧ mass q l j = fourth q ∧
    (∀ k, fourth q ≤ mass q l k) ∧ (∀ k, k ≠ i → mass q l k ≤ second q) := by
  obtain ⟨i, j, k, r, rfl⟩ := four_labels h
  obtain ⟨hi, hj, hk, hr⟩ := positions q h
  obtain ⟨h1,h2,h3,_⟩ := rank_order hq
  have hm : ∀ x : Label, x = i ∨ x = j ∨ x = k ∨ x = r := by
    intro x
    have hx : x ∈ ([i,j,k,r] : List Label).toFinset := h.2.symm ▸ Finset.mem_univ _
    simpa using hx
  have hir : i ≠ r := by
    intro he
    exact (List.nodup_cons.mp h.1).1 (by simp [he])
  refine ⟨i, r, hir, hi, hr, ?_, ?_⟩
  · intro x
    rcases hm x with rfl|rfl|rfl|rfl <;> linarith
  · intro x hx
    rcases hm x with rfl|rfl|rfl|rfl <;> first | contradiction | linarith

def Observed (q e : ℝ) (x : Full) := ∀ k : Fin 3, |x k.castSucc - mean q| ≤ e

theorem Observed.visible {q e : ℝ} {x : Full} (h : Observed q e x) {i : Label}
    (hi : i ≠ Fin.last 3) : mean q - e ≤ x i ∧ x i ≤ mean q + e := by
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
  obtain ⟨hl, hr⟩ := abs_le.mp (h k)
  constructor <;> linarith

theorem one_lower {q e : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {l : List Label}
    (h : Valid l) (obs : Observed q e (mass q l)) :
    mean q - fourth q ≤ e := by
  obtain ⟨i,j,hij,hi,hj,_⟩ := extremes hq h
  by_cases he : j = Fin.last 3
  · have h' := obs.visible (hij.trans_eq he)
    linarith [(rank_order hq).2.2.2]
  · linarith [(obs.visible he).1]

theorem pair_mass {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {l : List Label}
    (h : Valid l) (U : Finset Label) (hc : U.card = 2)
    {i : Label} (hi : mass q l i = first q) (hU : i ∈ U) :
    first q + fourth q ≤ ∑ j ∈ U, mass q l j := by
  obtain ⟨_, _, _, _, _, hm, _⟩ := extremes hq h
  have g := (U.erase i).card_nsmul_le_sum (mass q l) (fourth q) (fun j _ => hm j)
  rw [Finset.card_erase_of_mem hU, hc, Finset.sum_erase_eq_sub hU, hi] at g
  norm_num at g
  linarith

def mix (x y : Full) (u v : ℝ) : Full := fun i => u*x i + v*y i

theorem two_lower {q e u v : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) {l l' : List Label}
    (hl : Valid l) (hl' : Valid l') (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (obs : Observed q e (mix (mass q l) (mass q l') u v)) :
    (first q + fourth q)/2 - mean q ≤ e := by
  let X := mix (mass q l) (mass q l') u v
  obtain ⟨i, _, _, hi, _⟩ := extremes hq hl
  obtain ⟨j, _, _, hj, _⟩ := extremes hq hl'
  have hp : (insert i ({j} : Finset Label)).card ≤ 2 := by
    simpa using Finset.card_insert_le i ({j} : Finset Label)
  obtain ⟨U, hsub, _, hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ _) hp (by decide)
  have hx : first q + fourth q ≤ ∑ k ∈ U, X k := by
    have h1 := pair_mass hq hl U hc hi (hsub (by simp))
    have h2 := pair_mass hq hl' U hc hj (hsub (by simp))
    simp only [X, mix, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact le_trans (by rw [← add_mul, hs, one_mul])
      (add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv))
  by_cases hB : Fin.last 3 ∈ U
  · have hv' : ∀ k ∈ Uᶜ, mean q - e ≤ X k := by
      intro k hk
      exact (obs.visible (by intro he; exact (Finset.mem_compl.mp hk) (he.symm ▸ hB))).1
    have ht := Uᶜ.card_nsmul_le_sum X _ hv'
    have hc' : Uᶜ.card = 2 := by simp [Finset.card_compl, hc, Label]
    rw [hc', two_nsmul] at ht
    have hsum := U.sum_compl_add_sum X
    have hall : ∑ k, X k = 4 * mean q := by
      simp only [X, mix, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_four q hl, sum_four q hl', ← add_mul, hs, one_mul]
    linarith
  · have hv' : ∀ k ∈ U, X k ≤ mean q + e := by
      intro k hk
      exact (obs.visible (by intro he; exact hB (he ▸ hk))).2
    have ht := U.sum_le_card_nsmul X _ hv'
    rw [hc, two_nsmul] at ht
    linarith

/-- Three (possibly repeated) orders, with arbitrary nonnegative blend weights. -/
def mix3 (x y z : Full) (u v w : ℝ) : Full := fun i => u*x i + v*y i + w*z i

theorem three_lower {q e u v w : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    {l l' l'' : List Label} (hl : Valid l) (hl' : Valid l') (hl'' : Valid l'')
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w=1)
    (obs : Observed q e (mix3 (mass q l) (mass q l') (mass q l'') u v w)) :
    (mean q - second q)/3 ≤ e := by
  let X := mix3 (mass q l) (mass q l') (mass q l'') u v w
  obtain ⟨i, _, _, _, _, _, hi⟩ := extremes hq hl
  obtain ⟨j, _, _, _, _, _, hj⟩ := extremes hq hl'
  obtain ⟨k, _, _, _, _, _, hk⟩ := extremes hq hl''
  have hp : ({i,j,k} : Finset Label).card < (Finset.univ : Finset Label).card := by
    have h1 := Finset.card_insert_le i ({j,k} : Finset Label)
    have h2 := Finset.card_insert_le j ({k} : Finset Label)
    rw [Finset.card_singleton] at h2
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hp
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  have hX : X d ≤ second q := by
    have h1 := mul_le_mul_of_nonneg_left (hi d hd.1) hu
    have h2 := mul_le_mul_of_nonneg_left (hj d hd.2.1) hv
    have h3 := mul_le_mul_of_nonneg_left (hk d hd.2.2) hw
    exact (add_le_add (add_le_add h1 h2) h3).trans (by rw [← add_mul, ← add_mul, hs, one_mul])
  by_cases he : d = Fin.last 3
  · rw [he] at hX
    have hall : ∑ k, X k = 4 * mean q := by
      simp only [X, mix3, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_four q hl, sum_four q hl', sum_four q hl'', ← add_mul, hs, one_mul]
    rw [Fin.sum_univ_castSucc] at hall
    have hsum : ∑ k : Fin 3, X k.castSucc ≤ ∑ _k : Fin 3, (mean q + e) := by
      apply Finset.sum_le_sum
      intro k _
      have hh : X k.castSucc - mean q ≤ e := (abs_le.mp (obs k)).2
      linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    norm_num at hsum
    linarith only [hX, hall, hsum]
  · have ht : mean q - e ≤ X d := (obs.visible he).1
    have hnon := (abs_nonneg _).trans (obs 0)
    linarith

theorem total (q : ℝ) : first q + second q + third q + fourth q = 4*mean q := by
  unfold first second third fourth mean
  ring

def One (q e : ℝ) := ∃ l, Valid l ∧ Observed q e (mass q l)
def Two (q e : ℝ) :=
  ∃ l r u v, Valid l ∧ Valid r ∧ 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧
    Observed q e (mix (mass q l) (mass q r) u v)
def Three (q e : ℝ) :=
  ∃ l r t u v w, Valid l ∧ Valid r ∧ Valid t ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧
    Observed q e (mix3 (mass q l) (mass q r) (mass q t) u v w)

theorem one_iff {q e : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    One q e ↔ mean q - fourth q ≤ e := by
  constructor
  · rintro ⟨l, hl, h⟩
    exact one_lower hq hl h
  intro h
  have hvalid : Valid [3,0,1,2] := by constructor <;> decide
  refine ⟨[3,0,1,2], hvalid, ?_⟩
  obtain ⟨_, hb, hc, hd⟩ := positions q hvalid
  obtain ⟨h1,h2,h3,_⟩ := rank_order hq
  have h4 := total q
  intro k
  rw [abs_le]
  fin_cases k
  · change -(e) ≤ mass q [3,0,1,2] 0 - mean q ∧ mass q [3,0,1,2] 0 - mean q ≤ e
    constructor <;> linarith
  · change -(e) ≤ mass q [3,0,1,2] 1 - mean q ∧ mass q [3,0,1,2] 1 - mean q ≤ e
    constructor <;> linarith
  · change -(e) ≤ mass q [3,0,1,2] 2 - mean q ∧ mass q [3,0,1,2] 2 - mean q ≤ e
    constructor <;> linarith

theorem two_iff {q e : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Two q e ↔ (first q + fourth q)/2 - mean q ≤ e := by
  constructor
  · rintro ⟨l, r, u, v, hl, hr, hu, hv, hs, h⟩
    exact two_lower hq hl hr hu hv hs h
  intro h
  have hL : Valid [3,1,2,0] := by constructor <;> decide
  have hR : Valid [0,2,1,3] := by constructor <;> decide
  refine ⟨_, _, 1/2, 1/2, hL, hR, by norm_num, by norm_num, by norm_num, ?_⟩
  obtain ⟨_, b, c, d⟩ := positions q hL
  obtain ⟨a', b', c', _⟩ := positions q hR
  have h4 := total q
  have h5 := (rank_order hq).2.2.2
  intro k
  rw [abs_le]
  fin_cases k <;> simp only [mix] <;> constructor <;> linarith!

theorem three_iff {q e : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (hc : second q ≤ mean q) :
    Three q e ↔ (mean q - second q)/3 ≤ e := by
  constructor
  · rintro ⟨l, r, t, u, v, w, hl, hr, ht, hu, hv, hw, hs, h⟩
    exact three_lower hq hl hr ht hu hv hw hs h
  intro h
  have hL : Valid [0,3,1,2] := by constructor <;> decide
  have hR : Valid [1,3,2,0] := by constructor <;> decide
  have hT : Valid [2,3,0,1] := by constructor <;> decide
  refine ⟨_, _, _, 1/3, 1/3, 1/3, hL, hR, hT, by norm_num, by norm_num,
          by norm_num, by norm_num, ?_⟩
  obtain ⟨a, _, c, d⟩ := positions q hL
  obtain ⟨a', _, c', d'⟩ := positions q hR
  obtain ⟨a'', _, c'', d''⟩ := positions q hT
  have h4 := total q
  intro k
  rw [abs_le]
  fin_cases k <;> simp only [mix3] <;> constructor <;> linarith!

theorem four_exact (q : ℝ) :
    ∃ l r t z, Valid l ∧ Valid r ∧ Valid t ∧ Valid z ∧
      ∀ k : Fin 3, (mass q l k.castSucc + mass q r k.castSucc +
        mass q t k.castSucc + mass q z k.castSucc)/4 = mean q := by
  have hL : Valid [0,1,2,3] := by constructor <;> decide
  have hR : Valid [1,2,3,0] := by constructor <;> decide
  have hT : Valid [2,3,0,1] := by constructor <;> decide
  have hZ : Valid [3,0,1,2] := by constructor <;> decide
  refine ⟨_, _, _, _, hL, hR, hT, hZ, ?_⟩
  obtain ⟨a, b, c, _⟩ := positions q hL
  obtain ⟨a', b', _, d'⟩ := positions q hR
  obtain ⟨a'', _, c'', d''⟩ := positions q hT
  obtain ⟨_, b₀, c₀, d₀⟩ := positions q hZ
  have h := total q
  intro k
  fin_cases k <;> linarith!

end OrderedLayers.Simplex

