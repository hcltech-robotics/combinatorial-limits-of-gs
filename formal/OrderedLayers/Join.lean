import OrderedLayers.Keys

/-!
# All-orders failure by disjoint integer key sets

The proof concerns exact comparisons and record counts. A sorted merge
of the two sets for each subset avoids comparing all pairs of half
orders. The asymptotic cost of sorting and computing ranks is on paper.
-/

noncomputable section
namespace OrderedLayers
open Dyadic Classical

namespace Model
variable {I K : Type} [DecidableEq I] [Fintype K] (m : Model I K)
    {S U : Finset I} {k h : ℕ}

def leftKeys (S U : Finset I) (h : ℕ) (v : K → ℝ) (e : ℝ) : Finset (Key K h) :=
  (m.colors U).biUnion fun x =>
    queryKeys (m.tails S U) h (fun j => v j - e - x j) (fun j => v j + e - x j)

def rightKeys (S U : Finset I) (h : ℕ) : Finset (Key K h) :=
  pointKeys (m.tails S U) h

def records (S : Finset I) (k h : ℕ) (v : K → ℝ) (e : ℝ) :=
  ∑ U ∈ S.powersetCard k, ((m.leftKeys S U h v e).card + (m.rightKeys S U h).card)

omit [Fintype K] in
theorem count_tails (hs : U ⊆ S) :
    (m.tails S U).card ≤ (S.card-U.card).factorial := by
  unfold tails
  refine Finset.card_image_le.trans ((m.count_colors _).trans ?_)
  rw [Finset.card_sdiff_of_subset hs]

theorem possible_iff_key (hk : k ≤ S.card)
    (hh : (S.card-k).factorial ≤ 2^h) (v : K → ℝ) (e : ℝ) :
    Feasible m S v e ↔ ∃ U ∈ S.powersetCard k,
      ∃ z ∈ m.rightKeys S U h, z ∈ m.leftKeys S U h v e := by
  rw [m.meet_iff hk]
  refine exists_congr fun U => and_congr_right fun hu => ?_
  obtain ⟨hs,he⟩ := Finset.mem_powersetCard.mp hu
  have hy : (m.tails S U).card ≤ 2^h := (m.count_tails hs).trans (by rwa [he])
  have hit (x : K → ℝ) := query_iff _ hy (fun j => v j - e - x j) (fun j => v j + e - x j)
  constructor
  · rintro ⟨x,hx,hg⟩
    obtain ⟨z,hz,hb⟩ := (hit x).mp hg
    exact ⟨z,hz,Finset.mem_biUnion.mpr ⟨x,hx,hb⟩⟩
  · rintro ⟨z,hz,hb⟩
    obtain ⟨x,hx,hg⟩ := Finset.mem_biUnion.mp hb
    exact ⟨x,hx,(hit x).mpr ⟨z,hz,hg⟩⟩

theorem failure_iff_disjoint (hk : k ≤ S.card)
    (hh : (S.card-k).factorial ≤ 2^h) (v : K → ℝ) (e : ℝ) :
    (¬Feasible m S v e) ↔ ∀ U ∈ S.powersetCard k,
      Disjoint (m.rightKeys S U h) (m.leftKeys S U h v e) := by
  rw [m.possible_iff_key hk hh]
  simp [Finset.disjoint_left]

theorem left_count (S U : Finset I) (h : ℕ) (v : K → ℝ) (e : ℝ) :
    (m.leftKeys S U h v e).card ≤ U.card.factorial * (2*(h+1))^Fintype.card K := by
  unfold leftKeys
  refine Finset.card_biUnion_le.trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (m.count_colors U))
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun _ _ => query_count _ _ _ _)

theorem right_count (hs : U ⊆ S) (h : ℕ) :
    (m.rightKeys S U h).card ≤ (S.card-U.card).factorial * (h+1)^Fintype.card K :=
  (point_count _ _).trans (Nat.mul_le_mul_right _ (m.count_tails hs))

theorem record_count (S : Finset I) (k h : ℕ) (v : K → ℝ) (e : ℝ) :
    m.records S k h v e ≤ S.card.choose k *
      (k.factorial * (2*(h+1))^Fintype.card K +
        (S.card-k).factorial * (h+1)^Fintype.card K) := by
  rw [records,← Finset.card_powersetCard k S,← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro U hu
  obtain ⟨hs,he⟩ := Finset.mem_powersetCard.mp hu
  rw [← he]
  exact add_le_add (m.left_count _ _ _ _ _) (m.right_count hs _)

theorem balanced_count (hk : k ≤ S.card-k) (h : ℕ) (v : K → ℝ) (e : ℝ) :
    m.records S k h v e * k.factorial ≤ S.card.factorial *
      ((2*(h+1))^Fintype.card K + (h+1)^Fintype.card K) := by
  have hle : k ≤ S.card := by omega
  refine (Nat.mul_le_mul_right _ (m.record_count _ _ _ _ _)).trans ?_
  have hstep := Nat.mul_le_mul_right ((2*(h+1))^Fintype.card K) (Nat.factorial_le hk)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hstep
    ((S.card-k).factorial * (h+1)^Fintype.card K)))).trans ?_
  rw [← Nat.choose_mul_factorial_mul_factorial hle]
  exact le_of_eq (by ring)

/-- Exact even on the boundary. For d fixed coordinates the number of
keys is bounded by n! / floor(n/2)! times a polylogarithm in n!.
This statement has a common order across all channels. -/
theorem balanced (S : Finset I) (v : K → ℝ) (e : ℝ) :
    let k := S.card / 2
    let h := Nat.clog 2 (S.card-k).factorial
    ((¬ Feasible m S v e) ↔ ∀ U ∈ S.powersetCard k,
      Disjoint (m.rightKeys S U h) (m.leftKeys S U h v e)) ∧
    m.records S k h v e * k.factorial ≤ S.card.factorial *
      ((2*(h+1))^Fintype.card K + (h+1)^Fintype.card K) := by
  dsimp only
  exact ⟨m.failure_iff_disjoint (Nat.div_le_self _ _) (Nat.le_pow_clog (by decide) _) _ _,
    m.balanced_count (by omega) _ _ _⟩

end Model
end OrderedLayers

