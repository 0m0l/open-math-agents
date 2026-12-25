import Mathlib

/-!
# Rank-Bound Stopping Criterion and Algebraic Vanishing Order Bound (`ord_0 P ≤ deg P`)

Source: https://mathoverflow.net/questions/178186 (question body and comments
comparing Manin's rank algorithm using lower bounds `r_l ≤ r` and upper bounds
`r ≤ r_an`, and noting `r_an ≥ r` unconditionally in the `p`-adic BSD setting).

This statement formalizes three exact algebraic cores:
1. **Stopping criterion for rank computation:**
   if `r_l ≤ r` and `r ≤ r_an` with `r_l = r_an`, then `r = r_l` and `r = r_an`;
   and if `r_an = 0` then `r = 0`, while if `r_an = 1` and `1 ≤ r_l` then `r = 1`.
2. **Vanishing order decomposition & `λ`-invariant bound:**
   for any integral domain `R` and any nonzero polynomial `P : Polynomial R`,
   there exist `r : ℕ` and `Q : Polynomial R` such that `P = X ^ r * Q`,
   `Q.eval 0 ≠ 0`, `∀ k < r, P.coeff k = 0`, `P.coeff r ≠ 0`, and `r ≤ P.natDegree`
   (in Iwasawa theory, `r_{p,an} = ord_{T=0} P ≤ deg P = λ` bounds the rank).
3. **Uniqueness of the vanishing order `r`:**
   if `P = X ^ r₁ * Q₁ = X ^ r₂ * Q₂` with `Q₁.eval 0 ≠ 0` and `Q₂.eval 0 ≠ 0`,
   then `r₁ = r₂`.

What is not formalized: Kato/Schneider/Perrin-Riou's Iwasawa Main Conjecture or
construction of the `p`-adic L-function `L_p(E, T)`.

Credit: @yhay81
-/

namespace OMA.S_mo_178186

theorem main : (∀ (r_l r r_an : ℕ), r_l ≤ r → r ≤ r_an → (r_l = r_an → r = r_l ∧ r = r_an) ∧ (r_an = 0 → r = 0) ∧ (r_an = 1 → 1 ≤ r_l → r = 1)) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] (P : Polynomial R), P ≠ 0 → ∃ (r : ℕ) (Q : Polynomial R), P = Polynomial.X ^ r * Q ∧ Q.eval 0 ≠ 0 ∧ (∀ k < r, P.coeff k = 0) ∧ P.coeff r ≠ 0 ∧ r ≤ P.natDegree) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] (P Q₁ Q₂ : Polynomial R) (r₁ r₂ : ℕ), P = Polynomial.X ^ r₁ * Q₁ → P = Polynomial.X ^ r₂ * Q₂ → Q₁.eval 0 ≠ 0 → Q₂.eval 0 ≠ 0 → r₁ = r₂) := by sorry

end OMA.S_mo_178186
