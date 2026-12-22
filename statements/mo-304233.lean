import Mathlib

/-!
# How rich the group of unitary elements in a von Neumann algebra to get Murray-von Neumann equivalence?

Source: https://mathoverflow.net/questions/304233
Credit: @bufoproover

In a finite von Neumann algebra, Murray-von Neumann equivalent projections
`e` and `f` are unitarily conjugate: there is a unitary `u` with `u* e u = f`.
In an arbitrary von Neumann algebra, if `e` and `f` are Murray-von Neumann
equivalent, do there exist projections `e₁, e₂, f₁, f₂` and unitaries `u₁, u₂`
in the same algebra such that `e₁ e₂ = 0 = f₁ f₂`, `e = e₁ + e₂`,
`f = f₁ + f₂`, and `uᵢ* eᵢ uᵢ = fᵢ` for each `i = 1, 2`?

The statement is affirmative. A projection is a self-adjoint idempotent,
and the summand projections may be zero. Murray-von Neumann equivalence
means there is an element `v` of the algebra with `v* v = e` and `v v* = f`.
The von Neumann algebra is represented concretely as a unital star subalgebra
of bounded operators on a complex Hilbert space equal to its double commutant.
-/

namespace OMA.S_mo_304233

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem main :
    ∀ (M : VonNeumannAlgebra H) (e f : ↥(M.toStarSubalgebra)),
      IsStarProjection e → IsStarProjection f →
      (∃ v : ↥(M.toStarSubalgebra), star v * v = e ∧ v * star v = f) →
      ∃ (e₁ e₂ f₁ f₂ : ↥(M.toStarSubalgebra))
        (u₁ u₂ : unitary (↥(M.toStarSubalgebra))),
        IsStarProjection e₁ ∧ IsStarProjection e₂ ∧
        IsStarProjection f₁ ∧ IsStarProjection f₂ ∧
        e₁ * e₂ = 0 ∧ f₁ * f₂ = 0 ∧
        e = e₁ + e₂ ∧ f = f₁ + f₂ ∧
        star (u₁ : ↥(M.toStarSubalgebra)) * e₁ * (u₁ : ↥(M.toStarSubalgebra)) = f₁ ∧
        star (u₂ : ↥(M.toStarSubalgebra)) * e₂ * (u₂ : ↥(M.toStarSubalgebra)) = f₂ := by
  sorry

end OMA.S_mo_304233
