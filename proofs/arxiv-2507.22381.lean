import OMAStatements.S_arxiv_2507_22381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω
  intro a
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have ha2 : a ^ 2 = 2 * (n:ℝ) / ω := Real.sq_sqrt (by positivity)
  have key := intervalIntegral.smul_integral_comp_mul_left
    (fun z : ℝ => Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2)) (a := -1) (b := 1) a
  simp only [mul_neg, mul_one] at key
  rw [← key]
  have hpt : ∀ t : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * (a * t) ^ 2) =
      Real.sqrt (2 * (n : ℝ) * ω) * Real.sqrt (1 - t ^ 2) := by
    intro t
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [mul_pow, ha2]
    field_simp
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, smul_eq_mul]
  have hprod : a * Real.sqrt (2 * (n : ℝ) * ω) = 2 * n := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * (n:ℝ) / ω * (2 * n * ω) = (2 * n) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [← mul_assoc, hprod]
  ring
