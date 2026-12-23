import OMAStatements.S_mo_450548
import Mathlib

/-!
`exp 0 = 1`, `exp` is its own derivative, and for `t ≥ 0` we have `|exp t| = exp t ≥ 1 > r`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450548.main := by
  intro r _ hr1
  refine ⟨Real.exp_zero, fun t => Real.hasDerivAt_exp t, fun t ht => ?_⟩
  rw [abs_of_pos (Real.exp_pos t)]
  linarith [Real.one_le_exp ht]
