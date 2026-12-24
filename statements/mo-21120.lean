import Mathlib

/-!
# A Diophantine Decision Problem

Source: https://mathoverflow.net/questions/21120 (Sidney Raffer, 2010-04-12; CC BY-SA).
Credit: @Toolbloxindex

The certificate for a system is an integer-coefficient polynomial whose value lies strictly between
zero and one at every point of the real solution set. The catalogue asks, “Is it effectively decidable whether a given system $\theta$ has no integer solutions "for trivial reasons"?”

Conventions: The input gives a natural dimension $n$ and a finite list of simultaneous polynomial
inequalities. Points of $\mathbb{R}^n$ are functions from `Fin n` to `ℝ`, with coordinates indexed
from zero. Each inequality compares an integer polynomial with zero using either `<` or `≤`.
Subtracting the sides and choosing their order handles either direction of comparison. An input
polynomial is a sum of monomials, each given by an integer coefficient and a list of coordinate
indices whose values are multiplied. Repeated indices give powers, an empty product is one,
and an empty sum is zero. Membership in the solution set requires every inequality to hold,
including vacuous satisfaction of an empty list. The certificate uses Mathlib's
`MvPolynomial (Fin n) ℤ` and `MvPolynomial.eval₂` with the integer-to-real ring homomorphism.
Effective decidability means one total Mathlib `Computable` Boolean function of the standard
`Encodable.encode` natural-number input, correct on every system in every dimension.

Not stated here: The question in the comment about certifying failure of the condition without
exhibiting an integer solution, the answer's observation about evaluation at integer points,
and its suggested connection to Hilbert's tenth problem.
-/

namespace OMA.S_mo_21120

/-- An inequality with an integer polynomial on the left and zero on the right.
The Boolean is true for a strict inequality and false for a weak inequality. -/
abbrev Inequality (n : ℕ) := Bool × List (ℤ × List (Fin n))

/-- A system consists of its dimension followed by the list of simultaneous inequalities. -/
abbrev System := Σ n : ℕ, List (Inequality n)

/-- Evaluate the sum of the encoded monomials at a point. -/
def polynomialValue {n : ℕ} {R : Type*} [Ring R]
    (terms : List (ℤ × List (Fin n))) (p : Fin n → R) : R :=
  (terms.map fun term => (term.1 : R) * (term.2.map p).prod).sum

/-- The points at which every polynomial inequality of the list holds. -/
def solutionSet {n : ℕ} {R : Type*} [Ring R] [LT R] [LE R]
    (inequalities : List (Inequality n)) : Set (Fin n → R) :=
  {p | ∀ q ∈ inequalities,
    if q.1 then polynomialValue q.2 p < 0 else polynomialValue q.2 p ≤ 0}

theorem main :
    ∃ algorithm : ℕ → Bool, Computable algorithm ∧
      ∀ θ : System, (algorithm (Encodable.encode θ) = true ↔
        ∃ h : MvPolynomial (Fin θ.1) ℤ,
          ∀ p : Fin θ.1 → ℝ, (p ∈ solutionSet θ.2 →
            let value := h.eval₂ (Int.castRingHom ℝ) p
            0 < value ∧ value < 1)) := by sorry

end OMA.S_mo_21120
