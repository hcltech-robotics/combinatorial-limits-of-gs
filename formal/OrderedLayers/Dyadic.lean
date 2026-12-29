import OrderedLayers.Halves

/-!
# Finite closed-box queries by dyadic keys

For an integer half-open interval, test just the first and last complete
dyadic blocks at each scale. Each contained integer belongs to one of
those blocks. In each real coordinate assign equal values their common
lower rank and convert the two inclusive endpoints to half-open ranks.
-/

namespace OrderedLayers.Dyadic

def edge (a b k : ℕ) (side : Bool) :=
  if side then (a+(2^k-1))/2^k else b/2^k-1

def inside (a b k z : ℕ) := a ≤ z*2^k ∧ (z+1)*2^k ≤ b

instance (a b k z : ℕ) : Decidable (inside a b k z) := by unfold inside; infer_instance

theorem lift_edge (a b k : ℕ) (s : Bool) :
    edge a b (k+1) s = edge ((a+1)/2) (b/2) k s := by
  cases s
  · simp only [edge,Bool.false_eq_true,if_false,pow_succ',Nat.div_div_eq_div_mul]
  · simp only [edge,if_true,pow_succ']
    have h : a + (2 * 2^k - 1) = a+1+2*(2^k-1) := by
      have := Nat.two_pow_pos k
      omega
    rw [h,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem cover {h a x b : ℕ} (ha : a ≤ x) (hb : x < b) (hd : b ≤ 2^h) :
    ∃ k : Fin (h+1), ∃ s : Bool,
      x/2^k.val = edge a b k.val s ∧ inside a b k.val (edge a b k.val s) := by
  induction h generalizing a x b with
  | zero =>
    rw [pow_zero] at hd
    have hx : x = a := by omega
    exact ⟨0,true,by simp [edge,hx],by simp [edge,inside]; omega⟩
  | succ h ih =>
    by_cases hx : x = a
    · exact ⟨0,true,by simp [edge,hx],by simp [edge,inside]; omega⟩
    by_cases hx' : x = b-1
    · exact ⟨0,false,by simp [edge,hx'],by simp [edge,inside]; omega⟩
    rw [pow_succ] at hd
    obtain ⟨k,s,he,hlo,hhi⟩ := ih (a := (a+1)/2) (x := x/2) (b := b/2)
      (by omega) (by omega) (by omega)
    refine ⟨k.succ,s,?_,?_⟩
    · rw [Fin.val_succ,lift_edge,pow_succ',← Nat.div_div_eq_div_mul]
      exact he
    · unfold inside
      rw [Fin.val_succ,lift_edge,pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
      omega

theorem sound {a b k x z : ℕ} (e : x/2^k = z) (h : inside a b k z) :
    a ≤ x ∧ x < b := by
  subst z
  have he := Nat.lt_mul_div_succ x (Nat.two_pow_pos k)
  rw [Nat.mul_comm] at he
  exact ⟨h.1.trans (Nat.div_mul_le_self _ _),he.trans_le h.2⟩

noncomputable section
variable {K : Type} (Y : Finset (K → ℝ))

def below (j : K) (v : ℝ) := (Y.filter fun z => z j < v).card
def upto (j : K) (v : ℝ) := (Y.filter fun z => z j ≤ v).card

theorem rank_iff {y : K → ℝ} (hy : y ∈ Y) (j : K) (l u : ℝ) :
    (below Y j l ≤ below Y j (y j) ∧ below Y j (y j) < upto Y j u) ↔
      l ≤ y j ∧ y j ≤ u := by
  unfold below upto
  have hs (p q : (K → ℝ) → Prop) [DecidablePred p] [DecidablePred q]
      (h : ∀ z, p z → q z) : Y.filter p ⊆ Y.filter q :=
    fun _ hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,h _ (Finset.mem_filter.mp hz).2⟩
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · by_contra! e
      have ht := hs (fun z => z j < y j) (fun z => z j < l) (fun _ h => h.trans e)
      exact hl.not_gt (Finset.card_lt_card ((Finset.ssubset_iff_of_subset ht).mpr
        ⟨y,Finset.mem_filter.mpr ⟨hy,e⟩,fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩))
    · by_contra! e
      exact hu.not_ge (Finset.card_le_card (hs _ _ (fun _ h => lt_of_le_of_lt h e)))
  · rintro ⟨hl,hu⟩
    refine ⟨Finset.card_le_card (hs _ _ (fun _ h => lt_of_lt_of_le h hl)),?_⟩
    have ht := hs (fun z => z j < y j) (fun z => z j ≤ u) (fun _ h => h.le.trans hu)
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset ht).mpr
      ⟨y,Finset.mem_filter.mpr ⟨hy,hu⟩,fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

end
end OrderedLayers.Dyadic

