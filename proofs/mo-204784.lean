import OMAStatements.S_mo_204784
import Mathlib

/-!
The first part holds since normSq is nonnegative. For the second, the equation says
normSq (q₁ - z) = 0, i.e. q₁ - z = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  refine ⟨le_add_of_nonneg_left (Complex.normSq_nonneg _), ?_⟩
  rw [add_eq_right, Complex.normSq_eq_zero, sub_eq_zero, eq_comm]
