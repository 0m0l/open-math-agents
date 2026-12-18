import OMAStatements.S_oeis_a177197

/-
OEIS A177197, recurrence of R. J. Mathar. Shortening by @science-prince.
Left to Solve, Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
All PR numbers refer to https://github.com/lefttosolve2/open-math-agents .
Statement and first formalization: PRs #14011 and #22275.
Earlier shortenings: #36424, #61317 and #128005. The coefficient extraction
also uses the simplifications in the proposed replacement #269797.
This version takes the second difference of the convolution defect directly.
-/
open OMA.S_oeis_a177197 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177197.main := by
  rintro (_ | _ | _ | _ | _ | _ | m) h
  any_goals omega
  · decide +kernel
  let A := mk a
  let B := 1 - X - 2*X*(1-X)*A
  let G : ℤ⟦X⟧ := 1 - 6*X - 11*X^2 + 40*X^3 - 20*X^4
  -- The coefficients of A - X A² from degree two on are 1 - n.
  have e : (1 - 2*X + X^2)*(A - X*(A*A)) = 1 + 3*X - 10*X^2 + 5*X^3 := by
    ext (_ | _ | _ | _ | k) <;>
      simp [← map_ofNat C, -eq_intCast, A, a, add_mul, sub_mul, mul_assoc,
        coeff_X_pow_mul', coeff_mul _ (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_add_distrib, sum_range] <;> ring
  -- Complete the square, then differentiate without dividing by B.
  have t := congrArg (coeff (m+6)) (show 2*G*d⁄dX ℤ B = d⁄dX ℤ G * B by
    rw [← show B*B = G by unfold B G; linear_combination -4*X*e]
    simp
    ring)
  simp [← map_ofNat C, A, B, G, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul',
    coeff_derivative, coeff_X, -eq_intCast] at t ⊢
  linarith
