import OMAStatements.S_mo_146434
import Mathlib

/-!
AM-GM for two terms: the square of (x+y)/2 dominates x*y since (x-y)^2 is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146434.main := by
  intro x y hx hy
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (x - y)]
