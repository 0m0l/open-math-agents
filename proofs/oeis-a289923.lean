import OMAStatements.S_oeis_a289923
import Mathlib

-- Shortened from the upstream argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e365addd0889b331ab5b42500d85b3d84f65a8cb/proofs/oeis-a289923.lean

open PowerSeries OMA.S_oeis_a289923

theorem OMA.solution : type_of% @OMA.S_oeis_a289923.main := by
  set P : PowerSeries ℤ := 1 + X^1 * C 2 + X^2 + X^21 + X^22 * C 2 + X^23 with hP
  have q (k) : weight (k + 21) = weight k + 19 := by unfold weight; omega
  have D : denominator * P = 1 - X^10 - X^11 - X^20 := by
    ext n
    simp only [hP, mul_add, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', mul_one, denominator,
      coeff_mk, coeff_one, coeff_X_pow]
    rcases lt_or_ge n 23 with h | h
    · interval_cases n <;> norm_num [weight]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp [pow_succ, q]
      ring
  have E := congrArg (invOfUnit denominator 1 * ·) D
  rw [← mul_assoc,invOfUnit_mul _ _ (by simp [denominator, weight]),one_mul] at E
  intro n
  unfold a
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h := congrArg (coeff n) E
  have c : 0 ≤ coeff n P := by
    simp only [hP, map_add, coeff_mul_C, coeff_one, coeff_X_pow]
    positivity
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow'] at h
  split_ifs at h <;> grind
