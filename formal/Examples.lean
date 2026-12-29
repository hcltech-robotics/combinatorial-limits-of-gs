import OrderedLayers

/-!
Run with `lake env lean Examples.lean` from the directory with lakefile.toml.
The first six checks should give true, false, true, false, true, false.
-/

open OrderedLayers

#eval Demo.instanceRB.verify ∅ Demo.proofRB
#eval Demo.boundary.verify ∅ Demo.proofRB
#eval Demo.boundary.affirm (fun i => if i = 0 then 1/2 else 1/4)
#eval Demo.instanceRB.affirm (fun _ => 3/8)
#eval Gaussian.WideDemo.data.screen 0 1 0 2
#eval Gaussian.WideDemo.data.screen 0 2 0 2

#check Ray.all_fail_iff
#check Model.balanced
#check Gaussian.Input.all_fail_keys
#check Ray.share_refutation
#check Gaussian.Input.refute_iff
#check Gaussian.Input.attest_iff
#check Gaussian.WideDemo.excludes
#check Ray.optimal_twice
#check Sharp.sharp_for_all
#check Simplex.frontier
#check Balance.Data.rational_instance
