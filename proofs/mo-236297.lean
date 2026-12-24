import OMAStatements.S_mo_236297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236297.main := by
  intro h
  obtain ⟨n, hn⟩ := h _ irrational_sqrt_two (1 / 10) (by norm_num) (1 / 20) (by norm_num)
  rcases n.eq_zero_or_pos with rfl | hn1
  · norm_num at hn
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hm := Int.floor_le ((n : ℝ) * √2)
  set m := ⌊(n : ℝ) * √2⌋
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
  have hlt := hm.lt_of_ne ((irrational_sqrt_two.natCast_mul (by omega)).ne_int m).symm
  have hint : m ^ 2 + 1 ≤ 2 * (n : ℤ) ^ 2 := by
    have : m ^ 2 < 2 * (n : ℤ) ^ 2 := by exact_mod_cast (show (m : ℝ) ^ 2 < 2 * n ^ 2 by nlinarith)
    omega
  have hintR : (m : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hint
  have hsum : (n : ℝ) * √2 + m ≤ 3 * n := by nlinarith [Real.sqrt_nonneg 2]
  rw [abs_lt, Int.fract] at hn
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hm)]
