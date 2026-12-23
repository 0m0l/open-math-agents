import OMAStatements.S_mo_455306
import Mathlib

-- Problem: mo-455306
-- Upstream: https://mathoverflow.net/questions/455306
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_455306 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_455306.main := by
  constructor
  · intro R inst c x y z
    unfold multFGL
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  intro c
  have h (k : ℕ) : coeff k (derivative ℚ (formalLog c)) = (-c) ^ k := by
    rw [coeff_derivative, formalLog, coeff_mk, if_neg (Nat.succ_ne_zero k),
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]
  refine ⟨h, ?_⟩
  rw [add_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_add, h, coeff_C_mul, coeff_one]
  cases n with
  | zero => rw [coeff_zero_X_mul, if_pos rfl, pow_zero, mul_zero, add_zero]
  | succ k =>
    rw [coeff_succ_X_mul, h, if_neg (Nat.succ_ne_zero k), pow_succ]
    ring
