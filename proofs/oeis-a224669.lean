import OMAStatements.S_oeis_a224669
import Mathlib

open PowerSeries

namespace IdempotentRows

open OMA.S_oeis_a224669

private theorem term_rec (k : ℕ) : term (k+4)+term (k+1) = 2*term (k+3) := by
  have h (r : Row) : completions (k+4) r + completions (k+1) r = 2 * completions (k+3) r := by
    induction k generalizing r with
    | zero => revert r; decide
    | succ k ih =>
      rw [completions.eq_2 (n := k+4), completions.eq_2 (n := k+1), completions.eq_2 (n := k+3),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [ih]
  simp only [term, ← Finset.sum_add_distrib, Finset.mul_sum, h]

private theorem terms : term 1 = 12 ∧ term 2 = 25 ∧ term 3 = 41 := by decide

private noncomputable def closed (n : ℕ) : ℝ :=
  -4 + (((1-Real.sqrt 5)/2)^n*(-19+13*Real.sqrt 5) +
        ((1+Real.sqrt 5)/2)^n*(19+13*Real.sqrt 5))/(2*Real.sqrt 5)

private theorem term_closed (n : ℕ) (hn : 1 ≤ n) : (term n : ℝ) = closed n := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h₃ : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs]
  have h₄ : Real.sqrt 5 ^ 4 = 25 := by linear_combination (Real.sqrt 5 ^ 2 + 5) * hs
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn3 : n ≤ 3
    · interval_cases n <;> norm_num [closed, terms] <;> field_simp <;> nlinarith [hs, h₃, h₄]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have r : (term (k+4) : ℝ) + term (k+1) = 2 * term (k+3) := by exact_mod_cast term_rec k
    rw [show (term (k+4) : ℝ) = 2 * closed (k+3) - closed (k+1) by
      linarith [ih (k+1) (by omega) (by omega), ih (k+3) (by omega) (by omega)]]
    have root (x : ℝ) (h : x^2 - x - 1 = 0) : x^(k+4) + x^(k+1) = 2*x^(k+3) := by
      linear_combination x^(k+1)*(x-1)*h
    unfold closed
    linear_combination -((-19+13*Real.sqrt 5)/(2*Real.sqrt 5))*root _ (by linear_combination (1/4:ℝ)*hs : ((1-Real.sqrt 5)/2)^2 - (1-Real.sqrt 5)/2 - 1 = 0) -
      ((19+13*Real.sqrt 5)/(2*Real.sqrt 5))*root _ (by linear_combination (1/4:ℝ)*hs : ((1+Real.sqrt 5)/2)^2 - (1+Real.sqrt 5)/2 - 1 = 0)

private theorem generating : ((1-X)*(1-X-X^2))*series = X*(12+X-9*X^2) := by
  obtain ⟨h1, h2, h3⟩ := terms
  ext n
  rw [show ((1-X)*(1-X-X^2) : ℚ⟦X⟧) = 1 - C 2 * X^1 + X^3 by simp only [map_ofNat]; ring,
    show (X*(12+X-9*X^2) : ℚ⟦X⟧) = C 12 * X^1 + X^2 - C 9 * X^3 by simp only [map_ofNat]; ring]
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, series, coeff_X_pow]
  rcases n with _|_|_|_|n
  iterate 4 norm_num [h1, h2, h3]
  simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_cancel, add_zero, sub_zero, mul_zero, show n+1+1+1+1-3 = n+1 from rfl]
  linear_combination (by exact_mod_cast term_rec n : (term (n+4) : ℚ) + term (n+1) = 2 * term (n+3))

end IdempotentRows

open IdempotentRows in
theorem OMA.solution : type_of% @OMA.S_oeis_a224669.main := by
  refine ⟨fun n hn => ?_, term_rec, generating⟩
  rw [term_closed n hn, closed, div_pow, div_pow, pow_succ]
  field_simp
