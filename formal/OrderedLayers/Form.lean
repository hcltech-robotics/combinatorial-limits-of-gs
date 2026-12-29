import OrderedLayers.Recut

/-!
# Optical pieces realizing each of the three recuts

We temporarily allow a piece to transmit one. These placeholders are
removed before constructing the final stack.
-/

noncomputable section
namespace OrderedLayers.Split
variable {I : Type} [DecidableEq I] {i j : I}
  {a b p q B x : ℝ} {L R : Stack I}

theorem freq_append (i : I) (L R : Stack I) : freq i (L++R) = freq i L + freq i R := by
  simp [freq,List.count_append]

structure Form (i j : I) (a b p q B x : ℝ) (L R : Stack I) : Prop where
  valid : ∀ y ∈ L++R, (y.1 = i ∨ y.1 = j) ∧ y.2 ∈ Set.Ioc (0:ℝ) 1
  front : through L = p
  back : through R = q
  rem_i : remain i L * remain i R = a
  rem_j : remain j L * remain j R = b
  gain_i : gain i L + p * B * gain i R = x
  cnt_i : freq i L + freq i R ≤ 2
  cnt_j : freq j L + freq j R ≤ 2

omit [DecidableEq I] in
theorem ratio_unit {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x/y ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨div_pos hx (hx.trans_le hxy),(div_le_one (hx.trans_le hxy)).mpr hxy⟩

omit [DecidableEq I] in
theorem ratio_exact {x y : ℝ} (hx : 0 < x) (hxy : x*y = a*b) : y = a*b/x :=
  (eq_div_iff hx.ne').mpr ((mul_comm y x).trans hxy)

theorem single_form (hne : i ≠ j) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (h : Share a b (1-a*b) x) :
    ∃ L R, Form i j a b (a*b) 1 B x L R ∧ freq j L + freq j R ≤ 1 := by
  obtain ⟨z,hz,he⟩ := one_recut ha hb h
  have hz0 := ha.1.trans_le hz.1
  have hz' : z ∈ Set.Ioc (0:ℝ) 1 := ⟨hz0,hz.2⟩
  have hb' : b ∈ Set.Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  refine ⟨[(i,z),(j,b),(i,a/z)],[],⟨?_,?_,rfl,?_,?_,?_,?_,?_⟩,?_⟩
  · simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl)
    · exact ⟨Or.inl rfl,hz'⟩
    · exact ⟨Or.inr rfl,hb'⟩
    · exact ⟨Or.inl rfl,ratio_unit ha.1 hz.1⟩
  · simp only [through_cons,through_nil]
    field_simp
  · simp [hne,mul_div_cancel₀ _ hz0.ne']
  · simp [hne.symm]
  · simp [gain,hne,← he]
    field_simp
  · simp [hne]
  · simp [hne.symm]
  · simp [hne.symm]

theorem pair_form (hne : i ≠ j) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1)
    (hB : B ∈ Set.Icc (0:ℝ) 1) (hab : p*q = a*b)
    (h : Share a b (joint a b p B) x) :
    ∃ L R, Form i j a b p q B x L R := by
  have hp' := hp.1
  have hb' := hb.1
  have hlow : a*b ≤ p := by rw [← hab]; exact mul_le_of_le_one_right hp.1.le hq.2
  cases recut ha hb ⟨hlow,hp.2⟩ hB h with
  | mid z ha' hz hzp hzb he =>
    have hz0 := ha.1.trans_le ha'
    refine ⟨[(i,z),(j,p/z)],[(j,b*z/p),(i,a/z)],?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
      rintro y (rfl|rfl|rfl|rfl)
      · exact ⟨Or.inl rfl,hz0,hz⟩
      · exact ⟨Or.inr rfl,ratio_unit hp.1 hzp⟩
      · exact ⟨Or.inr rfl,ratio_unit (mul_pos hb.1 hz0) hzb⟩
      · exact ⟨Or.inl rfl,ratio_unit ha.1 ha'⟩
    · simp [mul_div_cancel₀ _ hz0.ne']
    · simp only [through_cons,through_nil,mul_one,ratio_exact hp.1 hab]
      field_simp
    · simp [hne,mul_div_cancel₀ _ hz0.ne']
    · simp [hne.symm]
      field_simp
    · simp [gain,hne,← he,middle]
      field_simp
    · simp [hne]
    · simp [hne.symm]
  | upper s ha' hb'' hs he =>
    have hs0 := hb.1.trans_le hb''
    refine ⟨[(i,p)],[(j,s),(i,a/p),(j,b/s)],?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
      rintro y (rfl|rfl|rfl|rfl)
      · exact ⟨Or.inl rfl,hp⟩
      · exact ⟨Or.inr rfl,hs0,hs⟩
      · exact ⟨Or.inl rfl,ratio_unit ha.1 ha'⟩
      · exact ⟨Or.inr rfl,ratio_unit hb.1 hb''⟩
    · simp
    · simp only [through_cons,through_nil,mul_one,ratio_exact hp.1 hab]
      field_simp
    · simp [hne,mul_div_cancel₀ _ hp'.ne']
    · simp [hne.symm,mul_div_cancel₀ _ hs0.ne']
    · simp [gain,hne,← he,high]
      field_simp
    · simp [hne]
    · simp [hne.symm]
  | lower s hpb hb'' hs he =>
    have hs0 := hb.1.trans_le hb''
    refine ⟨[(j,s),(i,p/b),(j,b/s)],[(i,q)],?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
      rintro y (rfl|rfl|rfl|rfl)
      · exact ⟨Or.inr rfl,hs0,hs⟩
      · exact ⟨Or.inl rfl,ratio_unit hp.1 hpb⟩
      · exact ⟨Or.inr rfl,ratio_unit hb.1 hb''⟩
      · exact ⟨Or.inl rfl,hq⟩
    · simp only [through_cons,through_nil]
      field_simp
    · simp
    · simp [hne,ratio_exact hp.1 hab]
      field_simp
    · simp [hne.symm,mul_div_cancel₀ _ hs0.ne']
    · simp [gain,hne,← he,low]
      linarith only [congrArg (B * ·) hab]
    · simp [hne]
    · simp [hne.symm]

end OrderedLayers.Split

