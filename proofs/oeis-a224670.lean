import OMAStatements.S_oeis_a224670
import Mathlib

open PowerSeries

namespace IdempotentRows3

open OMA.S_oeis_a224670

set_option maxRecDepth 100000 in
private theorem term_rec (k : ℕ) :
    term (k+6) + 5 * term (k+4) + term (k+1) = 4 * term (k+5) + term (k+3) + 2 * term (k+2) := by
  have h (r : Row) : completions (k+6) r + 5 * completions (k+4) r + completions (k+1) r =
      4 * completions (k+5) r + completions (k+3) r + 2 * completions (k+2) r := by
    induction k generalizing r with
    | zero => revert r; decide +kernel
    | succ k ih =>
      rw [completions.eq_2 (n := k+6), completions.eq_2 (n := k+4), completions.eq_2 (n := k+1),
        completions.eq_2 (n := k+5), completions.eq_2 (n := k+3), completions.eq_2 (n := k+2)]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [ih]
  simp only [term, Finset.mul_sum, ← Finset.sum_add_distrib, h]

set_option maxRecDepth 100000 in
private theorem term_vals :
    term 1 = 25 ∧ term 2 = 50 ∧ term 3 = 76 ∧ term 4 = 123 ∧ term 5 = 191 := by
  decide +kernel

private def G : ℕ → ℤ
  | 0 => 20
  | 1 => 20
  | n+2 => G (n+1) + G n

private theorem F_eq_G (n : ℕ) :
    2 * Real.sqrt 5 * (-(1 - Real.sqrt 5)^(1+n) + (1 + Real.sqrt 5)^(1+n)) / 2^n = G n := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero | one => simp only [G]; field_simp; push_cast; linear_combination 4 * hs
  | more n ih₀ ih₁ =>
    simp only [G]
    push_cast
    rw [← ih₀, ← ih₁, show 1 + (n+2) = (1+n) + 2 by omega, show 1 + (n+1) = (1+n) + 1 by omega,
      pow_add _ (1+n) 2, pow_add _ (1+n) 2, show (1 - Real.sqrt 5)^2 = 2 * (1 - Real.sqrt 5) + 4 by
        linear_combination hs, show (1 + Real.sqrt 5)^2 = 2 * (1 + Real.sqrt 5) + 4 by linear_combination hs]
    field_simp
    ring

private theorem term_closed (n : ℕ) (hn : 0 < n) :
    (term n : ℝ) = -2 + 2 * (1 + n) + (1 + n) * (2 + n) / 2 + G n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h5 : n ≤ 5
    · obtain ⟨t1, t2, t3, t4, t5⟩ := term_vals
      interval_cases n <;> simp [t1, t2, t3, t4, t5, G] <;> norm_num
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n-6, by omega⟩
    have r : (term (m+6) : ℝ) + 5 * term (m+4) + term (m+1) =
        4 * term (m+5) + term (m+3) + 2 * term (m+2) := by exact_mod_cast term_rec m
    have g (k : ℕ) : (G (k+2) : ℝ) = G (k+1) + G k := by simp [G]
    rw [ih (m+5) (by omega) (by omega), ih (m+4) (by omega) (by omega), ih (m+3) (by omega) (by omega),
      ih (m+2) (by omega) (by omega), ih (m+1) (by omega) (by omega)] at r
    push_cast at r ⊢
    linear_combination r - g (m+4) + 3 * g (m+3) - 3 * g (m+2) + g (m+1)

end IdempotentRows3

open OMA.S_oeis_a224670 IdempotentRows3 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224670.main := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := term_vals
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · ext n
    rw [show ((1 - X)^3 * (1 - X - X^2) : ℚ⟦X⟧) = 1 - C 4 * X^1 + C 5 * X^2 - X^3 - C 2 * X^4 + X^5 by
        simp only [map_ofNat]; ring,
      show (X * (25 - 50*X + X^2 + 44*X^3 - 21*X^4) : ℚ⟦X⟧) =
        C 25 * X^1 - C 50 * X^2 + X^3 + C 44 * X^4 - C 21 * X^5 by simp only [map_ofNat]; ring]
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul',
      coeff_mk, series, coeff_X_pow]
    rcases n with _|_|_|_|_|_|n
    iterate 6 norm_num [t1, t2, t3, t4, t5]
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_cancel, add_zero, sub_zero, mul_zero,
      show n+1+1+1+1+1+1-2 = n+4 from rfl, show n+1+1+1+1+1+1-3 = n+3 from rfl,
      show n+1+1+1+1+1+1-4 = n+2 from rfl, show n+1+1+1+1+1+1-5 = n+1 from rfl]
    linear_combination (by exact_mod_cast term_rec n : (term (n+6) : ℚ) + 5 * term (n+4) + term (n+1) =
        4 * term (n+5) + term (n+3) + 2 * term (n+2))
  · rw [term_closed n hn, ← F_eq_G n, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    field_simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n-6, by omega⟩
    show (term (m+6) : ℤ) = 4 * term (m+5) - 5 * term (m+4) + term (m+3) + 2 * term (m+2) - term (m+1)
    have := term_rec m
    omega
