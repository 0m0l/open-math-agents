import Mathlib

/-!
Source: https://mathoverflow.net/questions/408465
Credit: @Kay0k1

Exact differentials with polynomial primitive over a p-adic field: assuming endpoint evaluation, algebraic endpoints and rational coefficients give an algebraic integral. Formulated over any characteristic-zero field; no nonexact periods.
-/

namespace OMA.S_mo_408465

theorem main :
  ∀ (K : Type) [Field K] [CharZero K] (a b I : K) (P : Polynomial ℚ),
    IsAlgebraic ℚ a → IsAlgebraic ℚ b →
    I = Polynomial.aeval b P - Polynomial.aeval a P → IsAlgebraic ℚ I := by
  sorry

end OMA.S_mo_408465
