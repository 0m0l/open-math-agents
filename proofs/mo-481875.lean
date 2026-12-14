import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  have h29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  set t := (5 + Real.sqrt 29) / 2 with ht
  have htpos : 0 < t := by positivity
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
  have e1 : Real.sqrt t ^ (12:ℤ) = t ^ 6 := by
    rw [show (12:ℤ) = ((12:ℕ):ℤ) by rfl, zpow_natCast, show 12 = 2 * 6 by rfl, pow_mul, hs]
  have e2 : Real.sqrt t ^ (-12:ℤ) = (t ^ 6)⁻¹ := by rw [zpow_neg, e1]
  have hq : t ^ 2 = 5 * t + 1 := by rw [ht]; linear_combination (1/4 : ℝ) * h29
  have hinv : t⁻¹ = t - 5 :=
    (eq_inv_of_mul_eq_one_left (show (t - 5) * t = 1 by linear_combination hq)).symm
  have huv : t * (t - 5) = 1 := by linear_combination hq
  have h27 : t ^ 2 + (t - 5) ^ 2 = 27 := by linear_combination 2 * hq
  have h6 : t ^ 6 + (t - 5) ^ 6 = 19602 := by
    have : t ^ 6 + (t - 5) ^ 6 = (t ^ 2 + (t - 5) ^ 2) ^ 3 - 3 * (t * (t - 5)) ^ 2 * (t ^ 2 + (t - 5) ^ 2) := by
      ring
    rw [this, h27, huv]
    norm_num
  rw [e1, e2, ← inv_pow, hinv, h6]
  norm_num
