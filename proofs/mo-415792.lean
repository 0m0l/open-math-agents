import OMAStatements.S_mo_415792
import Mathlib
open Real
open Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_415792.main := by
  have hS := Stirling.factorial_isEquivalent_stirling
  have h1 : (fun n : ℕ => (n : ℝ) ^ (n - 2)) ~[atTop] (fun n : ℕ => (n : ℝ) ^ (n - 2)) :=
    IsEquivalent.refl
  have h2 := h1.div hS
  refine h2.congr_right ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Pi.div_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e1 : (n : ℝ) ^ (-(5 / 2 : ℝ)) = 1 / ((n : ℝ) ^ 2 * √ n) := by
    rw [rpow_neg hn0.le, sqrt_eq_rpow, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
      rpow_add hn0, rpow_two, inv_eq_one_div]
  have e2 : √ (2 * n * π) = √ (2 * π) * √ n := by
    rw [show 2 * (n : ℝ) * π = 2 * π * n by ring, sqrt_mul (by positivity)]
  have e3 : ((n : ℝ) / exp 1) ^ n = (n : ℝ) ^ n / exp n := by
    rw [div_pow, exp_one_pow]
  have e4 : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hs1 : 0 < √ (2 * π) := sqrt_pos.2 (by positivity)
  have hs2 : 0 < √ (n : ℝ) := sqrt_pos.2 hn0
  have hp : 0 < (n : ℝ) ^ (n - 2) := by positivity
  rw [e1, e2, e3, e4]
  field_simp
