import OrderedLayers.Support

/-!
# Capacity inequalities and the decomposition at a tight set

The work here is finite dimensional. A feasible weight vector has total
mass 1-T(S) and gives every subset U at most 1-T(U), where T is the
product of the isolated transmissions. Nonempty tight sets form a chain.
-/

noncomputable section
namespace OrderedLayers.Split

variable {I : Type}

def T (t : I → ℝ) (S : Finset I) := ∏ i ∈ S, t i
def W (w : I → ℝ) (S : Finset I) := ∑ i ∈ S, w i

structure Base (S : Finset I) (t w : I → ℝ) : Prop where
  unit : ∀ i ∈ S, 0 < t i ∧ t i < 1
  cap : ∀ U ⊆ S, W w U ≤ 1 - T t U
  full : W w S = 1 - T t S

variable {S U V : Finset I} {t w : I → ℝ}

@[simp] theorem T_empty (t : I → ℝ) : T t ∅ = 1 := by simp [T]
@[simp] theorem W_empty (w : I → ℝ) : W w ∅ = 0 := by simp [W]
@[simp] theorem T_one (t : I → ℝ) (i : I) : T t {i} = t i := by simp [T]
@[simp] theorem W_one (w : I → ℝ) (i : I) : W w {i} = w i := by simp [W]

theorem Base.tpos (h : Base S t w) (hu : U ⊆ S) : 0 < T t U :=
  Finset.prod_pos fun i hi => (h.unit i (hu hi)).1

theorem Base.tlt (h : Base S t w) (hu : U ⊆ S) (ne : U.Nonempty) : T t U < 1 := by
  simpa [T] using Finset.prod_lt_prod_of_nonempty (g := fun _ => (1:ℝ))
    (fun i hi => (h.unit i (hu hi)).1) (fun i hi => (h.unit i (hu hi)).2) ne

def tight (S : Finset I) (t w : I → ℝ) :=
  S.powerset.filter fun U => U.Nonempty ∧ W w U = 1 - T t U

theorem mem_tight : U ∈ tight S t w ↔ U ⊆ S ∧ U.Nonempty ∧ W w U = 1 - T t U := by
  simp only [tight, Finset.mem_filter, Finset.mem_powerset]

theorem Base.self (h : Base S t w) (ne : S.Nonempty) : S ∈ tight S t w :=
  mem_tight.mpr ⟨Finset.Subset.refl _, ne, h.full⟩

variable [DecidableEq I]

theorem tdiff (t : I → ℝ) (hu : U ⊆ S) : T t (S \ U) * T t U = T t S :=
  Finset.prod_sdiff hu

theorem wdiff (w : I → ℝ) (hu : U ⊆ S) : W w (S \ U) + W w U = W w S :=
  Finset.sum_sdiff hu

theorem Base.decreases (h : Base S t w) (hv : V ⊆ S) (hu : U ⊂ V) :
    T t V < T t U := by
  rw [← tdiff t hu.1]
  exact mul_lt_of_lt_one_left (h.tpos (hu.1.trans hv))
    (h.tlt (Finset.sdiff_subset.trans hv) (Finset.sdiff_nonempty.mpr hu.2))

theorem Base.nested (h : Base S t w) (hx : U ∈ tight S t w) (hy : V ∈ tight S t w) :
    U ⊆ V ∨ V ⊆ U := by
  obtain ⟨hu, _, eu⟩ := mem_tight.mp hx
  obtain ⟨hv, _, ev⟩ := mem_tight.mp hy
  by_contra! bad
  have hlt : T t (U ∩ V) > T t U := h.decreases hu
    ⟨Finset.inter_subset_left, fun e => bad.1 (e.trans Finset.inter_subset_right)⟩
  have he : T t V = T t (V \ U) * T t (U ∩ V) := by
    have e : V \ (U ∩ V) = V \ U := by ext; simp
    rw [← tdiff t (show U ∩ V ⊆ V from Finset.inter_subset_right), e]
  have hd := h.tlt (show V \ U ⊆ S from Finset.sdiff_subset.trans hv)
    (Finset.sdiff_nonempty.mpr bad.2)
  have strict := mul_lt_mul_of_pos_right hlt (sub_pos.mpr hd)
  have ww := Finset.sum_union_inter (s₁ := U) (s₂ := V) (f := w)
  change W w (U ∪ V) + W w (U ∩ V) = W w U + W w V at ww
  have tu : T t (U ∪ V) = T t (V \ U) * T t U := by
    have e : (U ∪ V) \ U = V \ U := by ext; simp; tauto
    rw [← tdiff t (show U ⊆ U ∪ V from Finset.subset_union_left), e]
  have u := h.cap _ (Finset.union_subset hu hv)
  have v := h.cap _ (Finset.inter_subset_left.trans hu : U ∩ V ⊆ S)
  rw [tu] at u
  rw [he] at ev
  linarith

def after (t w : I → ℝ) (U : Finset I) (i : I) := w i / T t U

omit [DecidableEq I] in
theorem w_after (t w : I → ℝ) (U V : Finset I) :
    W (after t w U) V = W w V / T t U := by
  simp only [W, after, Finset.sum_div]

omit [DecidableEq I] in
theorem Base.left (h : Base S t w) (hx : U ∈ tight S t w) : Base U t w := by
  obtain ⟨hu, _, e⟩ := mem_tight.mp hx
  exact ⟨fun i hi => h.unit i (hu hi), fun A ha => h.cap A (ha.trans hu), e⟩

theorem Base.right (h : Base S t w) (hx : U ∈ tight S t w) :
    Base (S \ U) t (after t w U) := by
  obtain ⟨hu, _, e⟩ := mem_tight.mp hx
  have hp := h.tpos hu
  refine ⟨fun i hi => h.unit i (Finset.mem_sdiff.mp hi).1, ?_, ?_⟩
  · intro A ha
    have hd : Disjoint A U := Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp (ha hi)).2
    have cap := h.cap (A ∪ U) (Finset.union_subset (ha.trans Finset.sdiff_subset) hu)
    have hw : W w (A ∪ U) = W w A + W w U := Finset.sum_union hd
    have ht : T t (A ∪ U) = T t A * T t U := Finset.prod_union hd
    rw [w_after, div_le_iff₀ hp]
    rw [hw, ht, e] at cap
    linarith
  · rw [w_after, div_eq_iff hp.ne']
    linarith [wdiff w hu, h.full, tdiff t hu]

theorem Base.tight_count (h : Base S t w) (hx : U ∈ tight S t w) :
    (tight S t w).card ≤ (tight U t w).card + (tight (S \ U) t (after t w U)).card := by
  obtain ⟨hu, _, e⟩ := mem_tight.mp hx
  let B := tight (S \ U) t (after t w U)
  have hh : tight S t w ⊆ tight U t w ∪ B.image (fun A => A ∪ U) := by
    intro V hy
    obtain ⟨hv, ne, ev⟩ := mem_tight.mp hy
    by_cases he : V ⊆ U
    · exact Finset.mem_union_left _ (mem_tight.mpr ⟨he, ne, ev⟩)
    have sub := (h.nested hx hy).resolve_right he
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨V \ U, ?_, Finset.sdiff_union_of_subset sub⟩
    apply mem_tight.mpr
    refine ⟨fun i hi => Finset.mem_sdiff.mpr
      ⟨hv (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩,
      Finset.sdiff_nonempty.mpr he, ?_⟩
    rw [w_after, div_eq_iff (h.tpos hu).ne']
    linarith [wdiff w sub, tdiff t sub]
  exact (Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

omit [DecidableEq I] in
theorem of_ray {K : Type} (r : Ray I K) (S : Finset I) {a b : ℝ} (hab : a ≤ b)
    (hp : ∀ i ∈ S, 0 < depth (r.density i) a b) :
    Base S (r.transAt a b) (r.weight S a b) := by
  have ht : ∀ U : Finset I, T (r.transAt a b) U = tr (r.total U) a b := by
    intro U
    rw [tr, r.total_depth, ← Finset.sum_neg_distrib, Real.exp_sum]
    rfl
  refine ⟨fun i hi => ⟨tr_pos _ _ _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hp i hi))⟩,
    ?_, ?_⟩
  · intro U hu
    rw [ht, ← r.weight_sum]
    exact Finset.sum_le_sum fun i _ => r.weight_antitone hu hab i
  · rw [ht]
    exact r.weight_sum S a b

end OrderedLayers.Split

