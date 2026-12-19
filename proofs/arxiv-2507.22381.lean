import OMAStatements.S_arxiv_2507_22381
import Mathlib

open scoped Interval

namespace OMA.P_arxiv_2507_22381

theorem solution_main : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω a
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have ha : a = 0 := by simp [a]
    rw [ha]
    simp
  have hq : 0 < 2 * (n : ℝ) / ω := by positivity
  have hapos : 0 < a := Real.sqrt_pos.mpr hq
  have ha2 : a ^ 2 = 2 * (n : ℝ) / ω := Real.sq_sqrt hq.le
  have hpt : ∀ z : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2)
      = (ω * a) * Real.sqrt (1 - (z / a) ^ 2) := by
    intro z
    have h1 : 2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2 = (ω * a) ^ 2 * (1 - (z / a) ^ 2) := by
      have hne : a ≠ 0 := hapos.ne'
      field_simp
      rw [ha2]
      field_simp
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun u => Real.sqrt (1 - u ^ 2)) hapos.ne']
  rw [neg_div, div_self hapos.ne', integral_sqrt_one_sub_sq, smul_eq_mul]
  have : ω * a * (a * (Real.pi / 2)) = ω * a ^ 2 * Real.pi / 2 := by ring
  rw [this, ha2]
  field_simp

end OMA.P_arxiv_2507_22381

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main :=
  OMA.P_arxiv_2507_22381.solution_main
