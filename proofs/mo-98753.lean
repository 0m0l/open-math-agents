import OMAStatements.S_mo_98753
import Mathlib
open Set
theorem OMA.solution : type_of% @OMA.S_mo_98753.main := by
  intro E _ _ F u V D ε T δ L hF hu hu' hV hD hres hinit t ht
  have hp (s) : D s (1, ε) = D s (1, 0) + ε • D s (0, 1) := by
    rw [← map_smul, ← map_add]
    simp
  have h := dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => univ) (K := L) (εf := 0) (εg := δ) (δ := 0) (fun s hs => (hF s hs).lipschitzOnWith) hu hu' (fun s _ => by simp) (fun _ _ => mem_univ _) hV (fun s hs => ((hD s hs).comp_hasDerivAt s ((hasDerivAt_id s).prodMk ((hasDerivAt_id s).const_mul ε))).hasDerivWithinAt) (fun s hs => by simpa [dist_eq_norm, hp] using hres s hs) (fun _ _ => mem_univ _) (by simp [hinit]) t ht
  rw [dist_eq_norm] at h
  rcases eq_or_ne L 0 with rfl | hL
  · simpa [gronwallBound] using h
  simpa [gronwallBound, hL, div_mul_eq_mul_div, mul_comm δ] using h
