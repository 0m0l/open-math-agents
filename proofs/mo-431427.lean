import OMAStatements.S_mo_431427
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_431427.main := by
  intro n
  have Q : ∀ m : ℕ, derivative (hermite (m + 1)) = ((m + 1 : ℕ) : ℤ[X]) * hermite m := by
    intro m
    induction m with
    | zero => simp [hermite_one]
    | succ k ih =>
      rw [hermite_succ (k + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
        derivative_mul, derivative_natCast, zero_mul, zero_add, hermite_succ k]
      push_cast
      ring
  rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, Q n,
    derivative_mul, derivative_natCast, zero_mul, zero_add, nsmul_eq_mul]
