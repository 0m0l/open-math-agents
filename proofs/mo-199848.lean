import OMAStatements.S_mo_199848
import Mathlib

/-!
# Affine Travelling-Wave Solution for a 1D Prescribed-Speed Flow

For constants `p, b, s : ℝ`, the affine function `u(t, x) = p * x + b + s * √(1 + p^2) * t`
equals `p * x + b` at `t = 0`, has time derivative `s * √(1 + p^2)`, and has space
derivative `p`.
-/

open OMA.S_mo_199848

/-- `u p b s t x = p * x + b + s * √(1 + p^2) * t` satisfies `u(0, x) = p * x + b`,
`∂_t u = s * √(1 + p^2)`, and `∂_x u = p`. -/
theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨?_, ?_, ?_⟩
  · simp [u]
  · dsimp [u]
    exact ((hasDerivAt_const t (p * x + b)).add
      ((hasDerivAt_id' t).const_mul (s * Real.sqrt (1 + p ^ 2)))).congr_deriv (by ring)
  · dsimp [u]
    exact ((((hasDerivAt_id' x).const_mul p).add_const b).add_const
      (s * Real.sqrt (1 + p ^ 2) * t)).congr_deriv (by ring)
