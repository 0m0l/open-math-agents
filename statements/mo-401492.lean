import Mathlib

/-!
# Zeros of a multilinear complex polynomial in a polydisc

Source: https://mathoverflow.net/questions/401492

Given a multilinear polynomial `P ∈ ℂ[z₁, …, zₙ]` (degree at most `1` in each variable separately)
and a closed disc `D = closedBall c r ⊂ ℂ`, the MathOverflow question asks for methods to decide
whether `P` has a zero in `Dⁿ`, citing the example `P(x, y) = x y - x + y + 1`.

We establish three results:
1. **Exact coordinate-wise disc-zero criterion**: fixing all coordinates except `i`, `P` has a zero
   with `i`-th coordinate in `closedBall c r` if and only if
   `‖P(z[i ↦ c])‖ ≤ r * ‖P(z[i ↦ 1]) - P(z[i ↦ 0])‖`.
2. **Coefficient-dominance zero-free certificate**: on `closedBall 0 r`, if
   `∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i, m i) < ‖P.coeff 0‖`, then `P` has no zero
   in `(closedBall 0 r)ⁿ`.
3. **The MathOverflow example**: `P(x, y) = x y - x + y + 1` is multilinear and has a zero in the
   unit bidisc `(closedBall 0 1)²`.
-/

namespace OMA.S_mo_401492

/-- A multivariate polynomial is multilinear if every variable has degree at most `1` in every
monomial of its support. -/
def IsMultilinear {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ m ∈ P.support, ∀ i : Fin n, m i ≤ 1

/-- The MathOverflow example `P(x, y) = x y - x + y + 1`. -/
noncomputable def examplePoly : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 + MvPolynomial.X 1 + 1

theorem main :
    (∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), IsMultilinear P →
      ∀ (z : Fin n → ℂ) (i : Fin n) (c : ℂ) (r : ℝ), 0 ≤ r →
        ((∃ w ∈ Metric.closedBall c r, MvPolynomial.eval (Function.update z i w) P = 0) ↔
          ‖MvPolynomial.eval (Function.update z i c) P‖ ≤
            r * ‖MvPolynomial.eval (Function.update z i 1) P -
              MvPolynomial.eval (Function.update z i 0) P‖)) ∧
    (∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (r : ℝ), 0 ≤ r →
      (∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i)) < ‖P.coeff 0‖ →
      ∀ z : Fin n → ℂ, (∀ i, z i ∈ Metric.closedBall (0 : ℂ) r) →
        MvPolynomial.eval z P ≠ 0) ∧
    (IsMultilinear examplePoly ∧
      ∃ z : Fin 2 → ℂ, (∀ i, z i ∈ Metric.closedBall (0 : ℂ) 1) ∧
        MvPolynomial.eval z examplePoly = 0) := by
  sorry

end OMA.S_mo_401492
