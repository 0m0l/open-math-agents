import OMAStatements.S_mo_408465

/-!
Source: https://mathoverflow.net/questions/408465
Credit: @Kay0k1

Exact differentials with polynomial primitive over a p-adic field: assuming endpoint evaluation, algebraic endpoints and rational coefficients give an algebraic integral. Formulated over any characteristic-zero field; no nonexact periods.
-/

open OMA.S_mo_408465

theorem OMA.solution : type_of% @OMA.S_mo_408465.main := by
  intro K _ _ a b I P ha hb h
  rw [h]
  clear h
  have aux : ∀ x : K, IsAlgebraic ℚ x → IsAlgebraic ℚ (Polynomial.aeval x P) := by
    intro x hx
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      exact (isAlgebraic_algebraMap (R := ℚ) (A := K) a).mul (hx.pow n)
  exact (aux b hb).sub (aux a ha)
