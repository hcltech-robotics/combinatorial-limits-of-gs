import OrderedLayers.SeparatingCut

/-!
# Which orders work independently of the palette?

A directed pair has zero inversion mass exactly when some cut leaves all
the optical mass of the first on the near side and all that of the
second on the far side. A whole order works for every scalar palette
exactly when every earlier-later pair admits such a cut.
-/

noncomputable section
namespace OrderedLayers.Ray
open Tones
variable {I K : Type} (r : Ray I K)
  {a b : ℝ} {i j : I} {S : Finset I} {l : List I}

def separatedAt (a b : ℝ) (i j : I) :=
  ∃ x ∈ Set.Icc a b, r.transAt a x i = r.transAt a b i ∧ r.transAt a x j = 1

def universal (a b : ℝ) (S : Finset I) (l : List I) :=
  ∀ s : I → ℝ, (∀ i, s i ∈ Set.Icc (0:ℝ) 1) →
    bias (r.transAt a b) s l = r.signedTarget s S a b

theorem at_start (a : ℝ) (i : I) : r.transAt a a i = 1 := by simp [transAt,tr,depth]

variable [DecidableEq I]

theorem zero_iff_cut (hab : a ≤ b) (hne : i ≠ j) :
    r.invMass a b i j = 0 ↔ r.separatedAt a b i j := by
  constructor
  · intro h
    let f := fun x => (r.transAt a x i-r.transAt a b i) - (1-r.transAt a x j)
    have cf : Continuous f := ((tr_cont (r.cont i) a).sub continuous_const).sub
      (continuous_const.sub (tr_cont (r.cont j) a))
    have h0 : 0 ∈ Set.Icc (f b) (f a) := by
      unfold f
      rw [r.at_start,r.at_start]
      constructor <;> linarith [(r.trans_unit hab j).2, (r.trans_unit hab i).2]
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hab cf.continuousOn h0
    refine ⟨x,hx,?_⟩
    have hc := r.cut_lower hne hx.1 hx.2
    unfold f at he
    have hz : (1-r.transAt a x j)^2 ≤ 0 := by
      rw [sub_eq_zero.mp he,h] at hc
      simpa [pow_two] using hc
    have eq := sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))
    constructor <;> linarith
  · rintro ⟨x,hx,hi,hj⟩
    have hc := r.cut_upper hne hx.1 hx.2
    rw [hi,hj] at hc
    exact le_antisymm (by simpa using hc) (r.inv_nonneg hab i j)

theorem transfer_nonnegative (hab : a ≤ b) (hi : i ∉ S) (hj : j ∈ S) :
    0 ≤ r.transfer a b i S j :=
  (mul_nonneg (tr_pos _ _ _).le (r.inv_nonneg hab i j)).trans (r.transfer_range hab hi hj).1

theorem zero_transfer (hab : a ≤ b) (hi : i ∉ S) (hj : j ∈ S) :
    r.transfer a b i S j = 0 ↔ r.separatedAt a b i j := by
  rw [← r.zero_iff_cut hab (show i ≠ j from fun e => hi (e.symm ▸ hj))]
  have he := r.transfer_range hab hi hj
  constructor
  · intro hz
    have hu := he.1.trans hz.le
    have hh := (mul_nonneg (tr_pos (r.total (S.erase j)) a b).le (r.inv_nonneg hab i j))
    exact (mul_eq_zero.mp (le_antisymm hu hh)).resolve_left (tr_pos _ _ _).ne'
  · intro hz
    exact le_antisymm (he.2.trans hz.le) (r.transfer_nonnegative hab hi hj)

theorem head_forced (hab : a ≤ b) (hi : i ∉ S) (hl : IsOrder S l)
    (h : r.universal a b (insert i S) (i::l)) :
    ∀ j ∈ S, r.transfer a b i S j = 0 := by
  let s : I → ℝ := fun j => if i = j then 1 else 0
  have hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1 := by intro j; unfold s; split <;> simp
  have hw := h s hs
  have hn : (i::l).Nodup := (cons_iff.mpr ⟨Finset.mem_insert_self _ _,
    by rw [Finset.erase_insert hi]; exact hl⟩ : IsOrder (insert i S) (i::l)).1
  have h1 : bias (r.transAt a b) s (i::l) = 1-r.transAt a b i := r.weight_first hn a b
  have h2 : r.signedTarget s (insert i S) a b = r.weight (insert i S) a b i := by
    simp [r.weighted,s,mul_ite]
  rw [h1,h2] at hw
  apply (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => r.transfer_nonnegative hab hi hj)).mp
  rw [r.transfer_sum hi]
  exact sub_eq_zero.mpr hw

theorem universal_iff (hab : a ≤ b) (hl : IsOrder S l) :
    r.universal a b S l ↔ l.Pairwise (r.separatedAt a b) := by
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := hl.2.symm
    simp [universal,he,bias,weighted]
  | cons i v ih =>
    have hn : i ∉ v.toFinset := by simpa using (List.nodup_cons.mp hl.1).1
    have he : S = insert i v.toFinset := by rw [← hl.2,List.toFinset_cons]
    subst S
    have hv : IsOrder v.toFinset v := ⟨(List.nodup_cons.mp hl.1).2,rfl⟩
    have eq : (∀ j ∈ v.toFinset, r.transfer a b i v.toFinset j = 0) →
        ∀ s, bias (r.transAt a b) s (i::v) - r.signedTarget s (insert i v.toFinset) a b =
          r.transAt a b i * (bias (r.transAt a b) s v - r.signedTarget s v.toFinset a b) := by
      intro hz s
      have step := r.transfer_step hn a b s
      rw [Finset.sum_eq_zero (fun j hj => by rw [hz j hj,mul_zero])] at step
      rw [bias]
      linarith
    rw [List.pairwise_cons,← ih hv]
    constructor
    · intro hu
      have hz := r.head_forced hab hn hv hu
      refine ⟨fun j hj => (r.zero_transfer hab hn (List.mem_toFinset.mpr hj)).mp
        (hz j (List.mem_toFinset.mpr hj)), ?_⟩
      intro s hs
      have step := eq hz s
      rw [hu s hs,sub_self] at step
      exact sub_eq_zero.mp ((mul_eq_zero.mp step.symm).resolve_left (tr_pos _ _ _).ne')
    · rintro ⟨hu,hv'⟩ s hs
      have hz : ∀ j ∈ v.toFinset, r.transfer a b i v.toFinset j = 0 :=
        fun j hj => (r.zero_transfer hab hn hj).mpr (hu j (List.mem_toFinset.mp hj))
      have step := eq hz s
      rw [hv' s hs,sub_self,mul_zero] at step
      exact sub_eq_zero.mp step

omit [DecidableEq I] in
theorem half_point (hab : a ≤ b) (i : I) :
    ∃ y, r.transAt a y i = (1+r.transAt a b i)/2 := by
  have cf : Continuous (fun y => r.transAt a y i) := tr_cont (r.cont i) a
  have ht : (1+r.transAt a b i)/2 ∈ Set.Icc (r.transAt a b i) (r.transAt a a i) := by
    rw [r.at_start]
    constructor <;> linarith [(r.trans_unit hab i).2]
  obtain ⟨y,_,he⟩ := intermediate_value_Icc' hab cf.continuousOn ht
  exact ⟨y,he⟩

omit [DecidableEq I] in
theorem earlier (h : r.separatedAt a b i j)
    (hi : r.transAt a b i < 1) (hj : r.transAt a b j < 1) {m : I → ℝ}
    (hm : ∀ k, r.transAt a (m k) k = (1+r.transAt a b k)/2) : m i < m j := by
  obtain ⟨x,_,hp,hq⟩ := h
  have hx : m i < x := by
    by_contra! bad
    linarith [r.pass_prefix i (a := a) bad,hm i]
  have hy : x < m j := by
    by_contra! bad
    linarith [r.pass_prefix j (a := a) bad,hm j]
  exact hx.trans hy

omit [DecidableEq I] in
theorem pair_or {R : I → I → Prop} (h : l.Pairwise R)
    (hi : i ∈ l) (hj : j ∈ l) (hne : i ≠ j) : R i j ∨ R j i := by
  induction l with
  | nil => simp at hi
  | cons k v ih =>
    obtain ⟨hk,hv⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hi with rfl | him
    · exact Or.inl (hk j ((List.mem_cons.mp hj).resolve_left hne.symm))
    rcases List.mem_cons.mp hj with rfl | hjm
    · exact Or.inr (hk i him)
    exact ih hv him hjm

theorem pairwise_exists (hab : a ≤ b)
    (hp : ∀ i ∈ S, r.transAt a b i < 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r.separatedAt a b i j ∨ r.separatedAt a b j i) :
    ∃ l, IsOrder S l ∧ l.Pairwise (r.separatedAt a b) := by
  choose m hm using r.half_point hab
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|ne
    · subst S
      exact ⟨[],⟨by simp,by simp⟩,by simp⟩
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image m ne
    have sub := Finset.erase_subset i S
    obtain ⟨l,hl,hpair⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hp j (sub hj)) (fun j hj k hk => hs j (sub hj) k (sub hk))
    refine ⟨i::l,cons_iff.mpr ⟨hi,hl⟩,List.pairwise_cons.mpr ⟨?_,hpair⟩⟩
    intro j hj
    have hm' : j ∈ S.erase i := by rw [← hl.2]; exact List.mem_toFinset.mpr hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hm'
    apply (hs i hi j hj' hne.symm).resolve_right
    exact fun h => (r.earlier h (hp j hj') (hp i hi) hm).not_ge (hmin j hj')

theorem universal_exists_iff (hab : a ≤ b) (hp : ∀ i ∈ S, r.transAt a b i < 1) :
    (∃ l, IsOrder S l ∧ r.universal a b S l) ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r.separatedAt a b i j ∨ r.separatedAt a b j i := by
  constructor
  · rintro ⟨l,hl,h⟩ i hi j hj he
    rw [← hl.2] at hi hj
    exact pair_or ((r.universal_iff hab hl).mp h) (List.mem_toFinset.mp hi)
      (List.mem_toFinset.mp hj) he
  · intro h
    obtain ⟨l,hl,hp'⟩ := r.pairwise_exists hab hp h
    exact ⟨l,hl,(r.universal_iff hab hl).mpr hp'⟩

theorem positive_no_universal (hab : a < b) (hn : 1 < S.card)
    (hp : ∀ i ∈ S, ∀ x, 0 < r.density i x) :
    ¬ ∃ l, IsOrder S l ∧ r.universal a b S l := by
  rintro ⟨l,hl,hu⟩
  cases l with
  | nil => have := hl.length_eq; simp at this; omega
  | cons i v =>
    have hi := (cons_iff.mp hl).1
    obtain ⟨x,ha,hb⟩ := exists_between hab
    have h := (r.twoCell_pos ha hb hn hp hi).trans_le (r.twoCell_le ha.le hb.le hi)
    let s : I → ℝ := fun j => if i = j then 1 else 0
    have he := hu s (by intro j; unfold s; split <;> simp)
    have hw : r.signedTarget s S a b = r.weight S a b i := by simp [weighted,s,mul_ite,hi]
    have hf : bias (r.transAt a b) s (i::v) = 1-r.transAt a b i := r.weight_first hl.1 a b
    exact (sub_pos.mp h).ne' (hf.symm.trans (he.trans hw))

end OrderedLayers.Ray

