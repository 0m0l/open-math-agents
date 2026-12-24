import Mathlib

/-!
# Large coefficients in factors of flat integer polynomials

Source: https://mathoverflow.net/questions/415921
Credit: @sturdy4days

The lower bound gives a factor with a large coefficient in every sufficiently
large ambient degree. The upper bound applies to every integral factor.
-/

namespace OMA.S_mo_415921

open Polynomial Filter

/-- All coefficients of the dividend lie in `{-1,0,1}`. -/
def IsFlat (P : ℤ[X]) : Prop := ∀ i : ℕ, (P.coeff i).natAbs ≤ 1

/-- Largest absolute value of a coefficient; the height of zero is zero. -/
noncomputable def height (Q : ℤ[X]) : ℕ :=
  Q.support.sup fun i => (Q.coeff i).natAbs

/-- The extremal integral-factor height for flat degree-`n` polynomials is at
least `exp(c * sqrt(n * log n))` and at most `exp(C * sqrt(n) * (log n)^(3/2))` for
some absolute positive constants. The degree in both bounds is the degree
of the original flat polynomial. -/
theorem main : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (∃ P Q : ℤ[X], P.natDegree = n ∧ IsFlat P ∧ Q ∣ P ∧
      Real.exp (c * Real.sqrt ((n : ℝ) * Real.log n)) ≤ (height Q : ℝ)) ∧
    (∀ P Q : ℤ[X], P.natDegree = n → IsFlat P → Q ∣ P →
      (height Q : ℝ) ≤ Real.exp (C * Real.sqrt n * (Real.log n) ^ (3 / 2 : ℝ))) := by
  sorry

end OMA.S_mo_415921
