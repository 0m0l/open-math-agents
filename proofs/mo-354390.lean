import OMAStatements.S_mo_354390
import Mathlib

-- Previous proof credited @yhay81 (#136196); shortened by @cgaray using Claude Code.

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ hα n
  have := Int.floor_le (α ^ (n + 3))
  have := Int.lt_floor_add_one (α ^ (n + 3))
  have := Int.floor_le (α ^ (n + 2))
  have := Int.lt_floor_add_one (α ^ (n + 2))
  have := Int.floor_le (α ^ (n + 1))
  have := Int.lt_floor_add_one (α ^ (n + 1))
  have := Int.floor_le (α ^ n)
  have := Int.lt_floor_add_one (α ^ n)
  have h : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    linear_combination α ^ n * hα
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨?_, ?_⟩) (sub_self _) <;>
    refine Int.le_of_lt (Int.cast_lt (R := ℝ).1 ?_) <;> push_cast <;> linarith
