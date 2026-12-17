import OMAStatements.S_mo_384150
import Mathlib

/-!
This is Taylor's theorem with the Lagrange remainder, available in Mathlib as
`taylor_mean_remainder_lagrange`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384150.main := by
  intro f x x₀ n hx hf hf'
  exact taylor_mean_remainder_lagrange hx hf hf'
