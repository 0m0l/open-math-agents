import OMAStatements.S_mo_56400
import Mathlib

/-!
Take L = C + 1. The integral of 1 over (0, L) is L, and C / L < 1 gives the strict inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  have hL : 0 < C + 1 := by linarith
  refine ⟨C + 1, hL, by simp, ?_⟩
  exact mul_lt_of_lt_one_left (Real.sqrt_pos.2 hL) ((div_lt_one hL).2 (by linarith))
