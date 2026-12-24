import OMAStatements.S_mo_262133
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  constructor
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [Finset.sum_const, nsmul_eq_mul, hNne]
  · ring
