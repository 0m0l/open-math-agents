import Mathlib

/-!
# The Jacobian conjecture in dimension three

Source: https://mathoverflow.net/questions/513392 ("Consequences of the disproof of the Jacobian
conjecture on mathematical physics?"). The question body says the Jacobian conjecture "has been
disproven with a surprisingly simple counter-example", and the comments on the question
discuss that counterexample, a polynomial map from C^3 to C^3.

Stated here is the claim the thread says is refuted, the Jacobian conjecture for n = 3 in its
injectivity form: every polynomial map F = (F_0, F_1, F_2) : ℂ^3 → ℂ^3 whose Jacobian
determinant det (∂F_i/∂x_j) is a nonzero constant is injective. (The conjecture asks for a
polynomial inverse; a polynomial map with a polynomial inverse is injective, so a non-injective
Keller map refutes it.) Polynomials are `MvPolynomial (Fin 3) ℂ`, partial derivatives are
`MvPolynomial.pderiv`, and a polynomial is evaluated at a point with `MvPolynomial.eval`.

Credit: @yhay81

Not stated: the question itself (consequences in mathematical physics), the surjectivity of the
counterexample discussed in the comments, and the Jacobian conjecture in dimension two.
-/

namespace OMA.S_mo_513392

open MvPolynomial

/-- The Jacobian matrix `(∂F_i / ∂x_j)` of a polynomial map `F : ℂ^3 → ℂ^3`. -/
noncomputable def jac (F : Fin 3 → MvPolynomial (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ) :=
  Matrix.of fun i j => pderiv j (F i)

theorem main :
    ∀ F : Fin 3 → MvPolynomial (Fin 3) ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (jac F).det = C c) →
      Function.Injective (fun x : Fin 3 → ℂ => fun i => eval x (F i)) := by
  sorry

end OMA.S_mo_513392
