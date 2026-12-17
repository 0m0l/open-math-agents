import OMAStatements.S_mo_435891
import Mathlib

-- Problem: The divergent sum $\sum_{n=1}^\infty (-1)^n (n^2)! x^n$
-- Upstream: formal-conjectures statements/mo-435891.lean:0 (declaration OMA.S_mo_435891.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul]
      simp [Nat.factorial_succ]
      ring
  · ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [mul_assoc, show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) by rfl, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale]
      simp
      rw [show (4 : ℚ) ^ m = 2 ^ (m * 2) by rw [pow_mul']; norm_num]
      ring

