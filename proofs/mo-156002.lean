import OMAStatements.S_mo_156002

/-!
Source: https://mathoverflow.net/questions/156002
Credit: @Kay0k1

Random wave heuristic only: a uniform four-phase monochromatic plane wave has zero mean, stationary cosine covariance and constant variance. Not a limit theorem for automorphic eigenfunctions.
-/

open OMA.S_mo_156002

theorem OMA.solution : type_of% @OMA.S_mo_156002.main := by
  intro x y
  refine ⟨by ring, ?_, ?_⟩
  · rw [Real.cos_sub]; ring
  · linear_combination (Real.sin_sq_add_cos_sq x) / 2
