import Mathlib

/-!
Source: https://mathoverflow.net/questions/156002
Credit: @Kay0k1

Random wave heuristic only: a uniform four-phase monochromatic plane wave has zero mean, stationary cosine covariance and constant variance. Not a limit theorem for automorphic eigenfunctions.
-/

namespace OMA.S_mo_156002

theorem main :
  ∀ x y : ℝ,
    (Real.cos x + Real.sin x + -Real.cos x + -Real.sin x) / 4 = 0 ∧
    (Real.cos x * Real.cos y + Real.sin x * Real.sin y +
      (-Real.cos x) * (-Real.cos y) + (-Real.sin x) * (-Real.sin y)) / 4 =
      Real.cos (x-y) / 2 ∧
    (Real.cos x ^ 2 + Real.sin x ^ 2 + (-Real.cos x)^2 + (-Real.sin x)^2) / 4 = 1/2 := by
  sorry

end OMA.S_mo_156002
