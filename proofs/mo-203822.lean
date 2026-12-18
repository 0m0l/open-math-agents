import OMAStatements.S_mo_203822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ hR hσ
  norm_num [integral_id]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · intro h
    have hz : (σ - Real.sqrt 2 / 2) * (σ + Real.sqrt 2 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h' | h'
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> nlinarith
