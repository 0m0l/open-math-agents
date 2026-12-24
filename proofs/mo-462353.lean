import OMAStatements.S_mo_462353
import Mathlib
namespace OMA_H_O
open OMA.S_mo_462353
theorem pc (n : ℕ) : periodCoeff n = 1 / ((n.factorial : ℚ) ^ 2) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have h' : (Nat.centralBinom n : ℚ) * n.factorial * n.factorial = ((2 * n).factorial : ℚ) := by
    exact_mod_cast h
  have h1 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((2 * n).factorial : ℚ) ≠ 0 := by exact_mod_cast (2 * n).factorial_ne_zero
  unfold periodCoeff
  rw [div_eq_div_iff h2 (pow_ne_zero 2 h1), ← h']
  ring
theorem th (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (theta f) = PowerSeries.coeff (n + 1) f * ((n : ℚ) + 1) := by
  unfold theta
  rw [PowerSeries.coeff_succ_X_mul]
  exact PowerSeries.coeff_derivative f n
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_462353.main := by
  refine ⟨OMA_H_O.pc, ?_⟩
  ext n
  cases n with
  | zero => 
    rw [OMA.S_mo_462353.theta, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [OMA_H_O.th, OMA_H_O.th, PowerSeries.coeff_succ_X_mul, OMA.S_mo_462353.period,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, OMA_H_O.pc, OMA_H_O.pc, Nat.factorial_succ]
    have h1 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
