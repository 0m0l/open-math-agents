import OMAStatements.S_oeis_a177199

/-
A177199, Richard Choulet's sequence and R. J. Mathar's recurrence (OEIS, CC BY-SA 4.0).
https://oeis.org/A177199
Statement and first proof by @jleguina (#14012, #22419), shortened by
@kanato1ili (#32063) and @VashaTS (#50711) in lefttosolve2/open-math-agents.
Source: https://github.com/lefttosolve2/open-math-agents/pull/50711
Shorter proof by @science-prince, adapted from the second-difference proof for
A177200 (#282798), following A177198 (#281969) and @qitanda's square method
for A177200 (#269797). Lean sources under Apache-2.0.
-/

open OMA.S_oeis_a177199 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177199.main := by
  let A := mk a
  let F := 1 + 7*X + X*(A*A) - A
  let B := 1 - X - 2*X*(1-X)*A
  let G : ℤ⟦X⟧ := 1 - 6*X - 19*X^2 + 56*X^3 - 28*X^4
  -- The coefficients of F are 0, 0, 1, 2, ... . Only the second difference at 2 survives.
  have q : F - 2*(X*F) + X^2*F = X^2 := by
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C, -eq_intCast, F, A, a, coeff_X_pow_mul', coeff_mul _ (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range] <;> ring
  -- Completing the square gives G = (1-X)^2 * (1-4*X-28*X^2) + 4*X^3.
  have s : B*B = G := by
    unfold B G
    unfold F at q
    linear_combination 4*X*q
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Take coefficients before expanding B to keep the boundary case n = 5 uniform.
  have h := congrArg (coeff (m+5)) (show 2*G*d⁄dX ℤ B = d⁄dX ℤ G * B by rw [← s]; simp; ring)
  simp [← map_ofNat C, G, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul',
    coeff_derivative, -eq_intCast] at h
  simp [← map_ofNat C, A, B, sub_mul, mul_assoc, coeff_X, -eq_intCast] at h ⊢
  linarith only [h]
