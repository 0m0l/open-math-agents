import Mathlib

/-!
Source: https://mathoverflow.net/questions/324412
Credit: @Kay0k1

Conditional algebraic criterion for a cyclic characteristic polynomial over the integers: if its constant coefficient is prime to p, no positive power of p divides the polynomial, so its p-content exponent is zero. No claim that a CM Selmer characteristic series satisfies this hypothesis.
-/

namespace OMA.S_mo_324412

theorem main :
  ∀ (f : Polynomial ℤ) (p : ℤ), ¬ p ∣ f.coeff 0 →
    ∀ n : ℕ, (Polynomial.C p ^ n ∣ f ↔ n = 0) := by
  sorry

end OMA.S_mo_324412
