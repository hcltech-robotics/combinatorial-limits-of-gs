import OrderedLayers.Wide
import OrderedLayers.Demo

/-!
# A purely rational sufficient test and a four-profile witness

The test reads shapes, amplitudes and colours. No optical integral,
target colour, sort order, or bound on the number of labels is supplied.
-/

namespace OrderedLayers.Gaussian

namespace Profile

def screen (g : Profile) : Bool :=
  decide (4 ≤ g.peak ∧ g.peak ≤ 5 ∧ 0 ≤ g.mu ∧ g.mu ≤ 1 ∧ 1 ≤ g.sigma)

theorem screen_iff (g : Profile) : g.screen = true ↔ g.Wide := by simp [screen,Wide]

end Profile

namespace Input
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (p : Input I K)

def reads (i : I) (u : K) : Bool :=
  decide (99/100 ≤ p.color i u ∧ ∀ k, k ≠ i → p.color k u ≤ 1/100)

def screen (i j : I) (u v : K) : Bool :=
  decide (i ≠ j) && (p.profile i).screen && (p.profile j).screen &&
    decide ((∑ k ∈ Finset.univ \ {i,j}, (p.profile k).peak) ≤ 1/2) &&
    p.reads i u && p.reads j v

omit [Fintype K] in
theorem reads_sound {i : I} {u : K} (h : p.reads i u = true) :
    NearRead p.ray.color u i (1/100) := by
  rw [reads,decide_eq_true_eq] at h
  simp only [NearRead,ray]
  constructor
  · have hh := (Rat.cast_le (K := ℝ)).mpr h.1
    norm_num at hh ⊢
    linarith
  · intro k hk
    have hh := (Rat.cast_le (K := ℝ)).mpr (h.2 k hk)
    simpa using hh

theorem screen_floor [Nonempty K] {i j : I} {u v : K} (h : p.screen i j u v = true) :
    83/1600 ≤ p.optimum := by
  simp only [screen,Bool.and_eq_true,decide_eq_true_eq,Profile.screen_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hne,hi⟩,hj⟩,ht⟩,hu⟩,hv⟩
  exact p.wide_floor hne hi hj ht (p.reads_sound hu) (p.reads_sound hv)

end Input

namespace WideDemo

def profile (i : Fin 4) : Profile :=
  if i = 0 then ⟨17/4,1/4,5/4,by norm_num,by norm_num⟩
  else if i = 1 then ⟨9/2,3/4,3/2,by norm_num,by norm_num⟩
  else if i = 2 then ⟨1/5,1/2,1/8,by norm_num,by norm_num⟩
  else ⟨1/4,2/5,1/3,by norm_num,by norm_num⟩

def color (i : Fin 4) (k : Fin 3) : ℚ :=
  if i = 0 then (if k = 0 then 99/100 else if k = 1 then 1/10 else 1/100)
  else if i = 1 then (if k = 0 then 1/100 else if k = 1 then 4/5 else 99/100)
  else if i = 2 then (if k = 1 then 1 else 1/200)
  else if k = 1 then 1/2 else 0

def data : Input (Fin 4) (Fin 3) where
  profile := profile
  color := color
  unit := by decide +kernel

theorem passed : data.screen 0 1 0 2 = true := by decide +kernel

theorem wrong_pair : data.screen 0 2 0 2 = false := by decide +kernel

theorem floor_error : 83/1600 ≤ data.optimum := data.screen_floor passed

theorem excludes : ¬Feasible (data.ray.layers zero_le_one) Finset.univ
    (data.ray.target Finset.univ 0 1) (1/20) := by
  rw [← data.optimum_iff]
  linarith only [floor_error]

theorem finite : ∃ n tree, data.refute (1/20) n tree = true := by
  rw [data.refute_iff]
  norm_num
  linarith only [floor_error]

end WideDemo
end OrderedLayers.Gaussian

namespace OrderedLayers.Demo
/-- At the exact boundary an unsplit rational witness verifies. -/
theorem boundary_fit :
    boundary.affirm (fun i => if i = 0 then 1/2 else 1/4) = true := by decide +kernel

/-- The true pair of contributions is in the box but the two intervals overlap. -/
theorem no_tiling :
    instanceRB.affirm (fun _ => 3/8) = false := by decide +kernel

end OrderedLayers.Demo

