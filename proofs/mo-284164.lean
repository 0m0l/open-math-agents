import OMAStatements.S_mo_284164
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_284164.main := by
  intro n x
  rw [sq, Finset.sum_mul_sum]
