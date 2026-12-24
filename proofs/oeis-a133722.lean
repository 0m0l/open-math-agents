import OMAStatements.S_oeis_a133722

/-!
Proof of Barker's recurrence and generating function for A133722.

Same argument as the merged proof by @ivillar. For c = 0, 1, 2 the coefficient A133713(q + 1, c) is read off
the product, so a(3q+3) = 1, a(3q+2) = binomial(q+1, 2) and
a(3q+1) = binomial(binomial(q+1, 2) + 1, 2) + binomial(q+1, 3). Interpolating in the residue r, a(3q+r+1) is one
polynomial in (q, r) of degree 4 in q, so its fifth difference in q vanishes: that is the recurrence. The
generating function follows by comparing coefficients, the first 16 of them by computation.
-/

namespace OMA.A133722Aux

open Polynomial OMA.S_oeis_a133722

/-- The closed forms of A133713(q + 1, 2 - r) for r = 0, 1, 2. -/
def f (q r : ℕ) : ℕ :=
  if r = 0 then ((q + 1).choose 2 + 1).choose 2 + (q + 1).choose 3 else if r = 1 then (q + 1).choose 2 else 1

theorem aN (q r : ℕ) (hr : r < 3) : a (3 * q + r + 1) = f q r := by
  unfold a T A133713 f
  rw [show (3 * q + r + 1 + 3 - 1) / 3 = q + 1 by omega, show 3 * (q + 1) - (3 * q + r + 1) = 2 - r by omega]
  interval_cases r <;> simp [Finset.Icc_ofNat_ofNat, Finset.prod_insert, Finset.sum_range_succ, coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, coeff_X_pow, coeff_one, coeff_X, show ∀ x : ℕ, x + 2 - 1 = x + 1 by omega] <;>
    omega

/-- Lagrange interpolation in r of the three residue classes: a polynomial in q of degree 4. -/
theorem key (q r : ℕ) (hr : r < 3) : (a (3 * q + r + 1) : ℚ) =
    ((((q : ℚ) + 1) * q / 2 + 1) * ((q + 1) * q / 2) / 2 + (q + 1) * q * (q - 1) / 6) * (1 - r) * (2 - r) / 2 +
      (q + 1) * q / 2 * r * (2 - r) + r * (r - 1) / 2 := by
  have h3 : ((q : ℚ) + 1) * (q * (q - 1) / 2) = ((q + 1).choose 3 : ℕ) * 3 := by
    rw [← Nat.cast_choose_two]
    exact_mod_cast Nat.add_one_mul_choose_eq q 2
  rw [aN q r hr, f]
  interval_cases r
  · simp [Nat.cast_choose_two]
    linear_combination -h3 / 3
  all_goals (simp [Nat.cast_choose_two]; ring)

theorem hrec (n : ℕ) (hn : 16 ≤ n) :
    (a n : ℤ) = 5 * a (n - 3) - 10 * a (n - 6) + 10 * a (n - 9) - 5 * a (n - 12) + a (n - 15) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * (q + 5) + r + 1 :=
    ⟨(n - 16) / 3, (n - 16) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [show 3 * (q + 5) + r + 1 - 3 = 3 * (q + 4) + r + 1 by omega, show 3 * (q + 5) + r + 1 - 6 = 3 * (q + 3) + r + 1 by omega,
    show 3 * (q + 5) + r + 1 - 9 = 3 * (q + 2) + r + 1 by omega,
    show 3 * (q + 5) + r + 1 - 12 = 3 * (q + 1) + r + 1 by omega, show 3 * (q + 5) + r + 1 - 15 = 3 * q + r + 1 by omega]
  qify
  simp only [key _ _ hr]
  push_cast
  ring

end OMA.A133722Aux

open PowerSeries OMA.S_oeis_a133722 OMA.A133722Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a133722.main := by
  refine ⟨hrec, ?_⟩
  ext m
  rw [show ((1 - X) ^ 5 * (1 + X + X ^ 2) ^ 5 : ℤ⟦X⟧) =
      1 - X ^ 3 - X ^ 3 - X ^ 3 - X ^ 3 - X ^ 3 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 +
        X ^ 6 + X ^ 6 + X ^ 6 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 - X ^ 9 -
        X ^ 9 + X ^ 12 + X ^ 12 + X ^ 12 + X ^ 12 + X ^ 12 - X ^ 15 by ring,
    show (X ^ 3 * (1 + X + X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 + 6 * X ^ 6 + X ^ 8 - 4 * X ^ 9 +
        X ^ 12) : ℤ⟦X⟧) =
      X ^ 3 + X ^ 4 + X ^ 5 - X ^ 6 - X ^ 6 - X ^ 6 - X ^ 6 + X ^ 7 + X ^ 7 - X ^ 8 - X ^ 8 + X ^ 9 +
        X ^ 9 + X ^ 9 + X ^ 9 + X ^ 9 + X ^ 9 + X ^ 11 - X ^ 12 - X ^ 12 - X ^ 12 - X ^ 12 + X ^ 15 by ring]
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : m < 16
  · have hb (n : ℕ) : (if n = 0 then (0 : ℤ) else a n) = if n = 0 then 0 else (f ((n - 1) / 3) ((n - 1) % 3) : ℤ) := by
      split_ifs
      · rfl
      · rw [← aN _ _ (Nat.mod_lt _ (by norm_num)), show 3 * ((n - 1) / 3) + (n - 1) % 3 + 1 = n by omega]
    simp only [hb]
    interval_cases m <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 16 := ⟨m - 16, by omega⟩
    have := hrec (k + 16) (by omega)
    simp at this ⊢
    linarith
