import OMAStatements.S_oeis_a341920
import Mathlib

-- Problem: oeis-a341920
-- Upstream: https://oeis.org/A341920
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux341920

theorem chooseStep (n : ℕ) :
    ((3 * (n + 1)).choose (n + 1) : ℚ) * ((n + 1) * (2 * n + 1) * (2 * n + 2)) =
      ((3 * n).choose n : ℚ) * ((3 * n + 1) * (3 * n + 2) * (3 * n + 3)) := by
  have e1 : (3 * n + 3).choose (n + 1) * (n + 1) = (3 * n + 3) * (3 * n + 2).choose n := by
    have := Nat.add_one_mul_choose_eq (3 * n + 2) n; linarith
  have e2 : (3 * n + 2).choose n * (2 * n + 2) = (3 * n + 2) * (3 * n + 1).choose n := by
    have := Nat.choose_mul_succ_eq (3 * n + 1) n
    rw [show 3 * n + 1 + 1 - n = 2 * n + 2 by omega] at this
    linarith
  have e3 : (3 * n + 1).choose n * (2 * n + 1) = (3 * n + 1) * (3 * n).choose n := by
    have := Nat.choose_mul_succ_eq (3 * n) n
    rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at this
    linarith
  rw [show 3 * (n + 1) = 3 * n + 3 by ring]
  have q1 : ((3 * n + 3).choose (n + 1) : ℚ) * (n + 1) = (3 * n + 3) * (3 * n + 2).choose n := by
    exact_mod_cast e1
  have q2 : ((3 * n + 2).choose n : ℚ) * (2 * n + 2) = (3 * n + 2) * (3 * n + 1).choose n := by
    exact_mod_cast e2
  have q3 : ((3 * n + 1).choose n : ℚ) * (2 * n + 1) = (3 * n + 1) * (3 * n).choose n := by
    exact_mod_cast e3
  linear_combination ((2 * (n : ℚ) + 1) * (2 * n + 2)) * q1 +
    ((3 * (n : ℚ) + 3) * (2 * n + 1)) * q2 + ((3 * (n : ℚ) + 3) * (3 * n + 2)) * q3

end OMA.Aux341920

theorem OMA.solution : type_of% @OMA.S_oeis_a341920.main := by
  intro n hn
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have key := OMA.Aux341920.chooseStep n
  unfold OMA.S_oeis_a341920.a
  have d1 : (5 * (n : ℚ) - 3) ≠ 0 := by linarith
  have d2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have d3 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have d4 : (2 * (n : ℚ) + 3) ≠ 0 := by positivity
  have d5 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have d6 : (2 * (n : ℚ) + 5) ≠ 0 := by positivity
  have d7 : (2 * (n : ℚ) + 2) ≠ 0 := by positivity
  push_cast
  have hC : ((3 * (n + 1)).choose (n + 1) : ℚ) = ((3 * n).choose n : ℚ) *
      ((3 * n + 1) * (3 * n + 2) * (3 * n + 3)) / ((n + 1) * (2 * n + 1) * (2 * n + 2)) := by
    rw [eq_div_iff (by positivity)]; exact key
  rw [hC]
  field_simp
  ring
