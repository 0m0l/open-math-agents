import Mathlib

/-!
# Deciding which integer polynomials divide a sum of distinct powers subtracted from one

Source: David Feldman, https://mathoverflow.net/questions/50022
Credit: @kelanok
-/

namespace OMA.S_mo_50022

/-- Coefficients are listed from constant term to leading term. -/
noncomputable def polynomialOfCoefficients (coefficients : List ℤ) : Polynomial ℤ :=
  coefficients.foldr (fun a p => Polynomial.C a + Polynomial.X * p) 0

/-- MathOverflow question 50022 asks whether one algorithm decides this divisibility
question for every input polynomial, allowing any finite number of distinct positive exponents. -/
theorem main :
    ComputablePred (fun coefficients : List ℤ =>
      ∃ exponents : Finset ℕ, exponents.Nonempty ∧ 0 ∉ exponents ∧
        polynomialOfCoefficients coefficients ∣
          1 - ∑ n ∈ exponents, (Polynomial.X : Polynomial ℤ) ^ n) := by
  sorry

end OMA.S_mo_50022
