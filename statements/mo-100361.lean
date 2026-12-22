import Mathlib

/-!
# A question about automorphisms of II₁ factors

Source: https://mathoverflow.net/questions/100361 (question asked by mohanravi)
Credit: @EHRobinson

Affirmative reading: for every type II₁ factor, inner automorphisms are dense in
the automorphism group for pointwise strong operator convergence, equivalently
pointwise convergence in the normalized trace 2-norm.

A type II₁ factor is represented as a concrete von Neumann algebra with scalar
center, finite identity projection (every isometry is unitary), and infinite
dimension over ℂ. No separability hypothesis is imposed. Density is expressed
using arbitrary finite sets of algebra elements and Hilbert-space vectors, with
an arbitrary positive error. Automorphisms are complex-linear *-automorphisms.

Not stated here: the background equivalence concerning property Γ and closedness
of the inner automorphism group, or the requests for studies and references.
-/

namespace OMA.S_mo_100361

def IsTypeII₁ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  (∀ x : M.toStarSubalgebra,
    (∀ y : M.toStarSubalgebra, Commute x y) →
      ∃ c : ℂ, x = algebraMap ℂ M.toStarSubalgebra c) ∧
  (∀ x : M.toStarSubalgebra, star x * x = 1 → x * star x = 1) ∧
  ¬FiniteDimensional ℂ M.toStarSubalgebra

theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H), IsTypeII₁ M →
      ∀ (α : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)
        (F : Finset M.toStarSubalgebra) (V : Finset H) (ε : ℝ),
        0 < ε → ∃ u : unitary M.toStarSubalgebra,
          ∀ x ∈ F, ∀ ξ ∈ V,
            ‖((α x : H →L[ℂ] H) -
              (((u : M.toStarSubalgebra) * x * star (u : M.toStarSubalgebra)) :
                H →L[ℂ] H)) ξ‖ < ε := by
  sorry

end OMA.S_mo_100361
