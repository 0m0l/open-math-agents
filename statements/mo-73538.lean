import Mathlib

/-! Source: https://mathoverflow.net/questions/73538 -/

namespace OMA.S_mo_73538

/-- Substitution of an affine line into a multivariate polynomial. -/
noncomputable def linePolynomial (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) :
    Polynomial ℝ :=
  p.eval₂ Polynomial.C fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X

/-- Nonnegative second directional derivatives of a polynomial fit ensure convexity of all its sublevel regions. -/
theorem main : ∀ p : MvPolynomial (Fin 3) ℝ,
    (∀ (x v : Fin 3 → ℝ) (t : ℝ), 0 ≤ (linePolynomial p x v).derivative.derivative.eval t) →
    ∀ a : ℝ, Convex ℝ {x : Fin 3 → ℝ | MvPolynomial.eval x p ≤ a} := by sorry

end OMA.S_mo_73538
