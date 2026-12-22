import OMAStatements.S_mo_446494
import Mathlib

/-!
# Reduction of MathOverflow 446494 (sums of cubes of four integer-valued polynomials)

If `∑ α_i^3 = P x + Q`, differentiating gives `3 ∑ α_i^2 α_i' = P`, and the constant coefficient
gives `P = 3 ∑ α_i(0)^2 α_i'(0)`. When the `α_i` have integer coefficients this shows `3 ∣ P`; the
question notes this case. `H1` is that case.

`H2` is the case the question asks about: integer-valued `α_i` with some coefficient not an
integer (for example `x(x - 1)/2`). There `2 ∣ P` can fail, and `3 ∣ P` is the open claim (the
question has no answer).
-/

namespace OMA.R_mo_446494_R1

open Polynomial

/-- The integer-coefficient case (by differentiation). -/
def H1 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ j : ℕ, ∃ w : ℤ, (α i).coeff j = (w : ℚ)) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P

/-- The remaining case: integer-valued polynomials, not all with integer coefficients. Open. -/
def H2 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    ¬ (∀ i : Fin 4, ∀ j : ℕ, ∃ w : ℤ, (α i).coeff j = (w : ℚ)) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P

theorem main : H1 → H2 → type_of% @OMA.S_mo_446494.main := by
  intro h1 h2 α P Q hval hsum
  by_cases h : ∀ i : Fin 4, ∀ j : ℕ, ∃ w : ℤ, (α i).coeff j = (w : ℚ)
  · exact h1 α P Q h hsum
  · exact h2 α P Q hval h hsum

end OMA.R_mo_446494_R1
