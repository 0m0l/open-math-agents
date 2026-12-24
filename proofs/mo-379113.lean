import OMAStatements.S_mo_379113
import Mathlib

-- Problem: mo-379113
-- Upstream: https://mathoverflow.net/questions/379113
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_379113.main := by
  intro ξ
  have h (x : ℝ) : ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  refine ⟨h, fun ht => ?_⟩
  have ht' : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (Filter.cocompact ℝ) (nhds 0) := by
    simpa only [h, norm_zero] using ht.norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht')
