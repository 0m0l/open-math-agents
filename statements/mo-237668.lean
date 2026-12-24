import Mathlib

namespace OMA.S_mo_237668

open scoped TensorProduct InnerProductSpace

universe u

/-- A presentation of the spatial tensor square by a faithful representation of
each factor on the same complex Hilbert space `H`. The map `v` presents `K`
as the Hilbert tensor square of `H` by the product inner product and density.
The map `j` includes the algebraic tensor square in its C⋆-completion `B`.
The faithful representation `σ` of `B` gives the spatial norm, since on
elementary tensors its action is the tensor product of the two actions of `π`. -/
def IsSpatialTensorSquare (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (j : (A ⊗[ℂ] A) →⋆ₙₐ[ℂ] B) : Prop :=
  Function.Injective j ∧ DenseRange j ∧
    ∃ (H K : Type u)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K))
      (v : H ⊗[ℂ] H →ₗ[ℂ] K),
      Function.Injective π ∧ Function.Injective σ ∧ DenseRange v ∧
        (∀ x y x' y' : H,
          ⟪v (x ⊗ₜ[ℂ] y), v (x' ⊗ₜ[ℂ] y')⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ) ∧
        (∀ (a b : A) (x y : H),
          σ (j (a ⊗ₜ[ℂ] b)) (v (x ⊗ₜ[ℂ] y)) = v (π a x ⊗ₜ[ℂ] π b y))

/--
Ali Taghavi, *The functional equation T(x ⊗ y) = T(x) ⊗ T(y) on certain C⋆-algebras*.
Source: https://mathoverflow.net/questions/237668
Credit: @evnsnclr

For every complex C⋆-algebra isomorphic to its spatial tensor square and every
fixed C⋆-isomorphism with that square, is every complex-linear operator on the
algebra that preserves the involution and the transported simple-tensor operation
bounded?

The phrase *a linear operator on A* uses the complex scalar field of the C⋆-algebra.
The compact-operator example allows algebras without a unit. The phrase
*after fixing an isomorphisms between the two algebras* is represented by an
arbitrary bijective complex star algebra map `e` from the square to `A`.
The phrase *The spatial tensor product* is represented by
`IsSpatialTensorSquare A B j`. The author's comment
https://mathoverflow.net/questions/237668#comment588499_237668 specifies that
the right-hand side is a simple tensor. Both simple tensors in the equation are
included via `j` and transported via `e`. The norm inequality expresses the
question *Does this imply that T is a bounded operator?*

Not stated here: the naming question and the separate existence question for
a non-scalar operator on the compact operators. The boundedness question concerns
the functional equation for general `A`.

Numerical controls used the canonical identification of the tensor square of
ℂ with ℂ. On inputs from {0, 1, −1, i, 2 − i}, the equations accepted the tested
scalar multipliers 0 and 1, with norm bounds 0 and 1, and rejected −1, i and 2.
For a pair of complex 2-by-2 matrices, the Kronecker operator action, adjoint,
matrix coefficient and operator norm agreed with the corresponding tensor
formulas. This checked the tensor encoding.
-/
theorem main :
    ∀ (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      (j : (A ⊗[ℂ] A) →⋆ₙₐ[ℂ] B) (_ : IsSpatialTensorSquare A B j)
      (e : B →⋆ₙₐ[ℂ] A) (_ : Function.Bijective e) (T : A →ₗ[ℂ] A),
      (∀ a b : A, T (e (j (a ⊗ₜ[ℂ] b))) = e (j (T a ⊗ₜ[ℂ] T b))) →
      (∀ a : A, T (star a) = star (T a)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a : A, ‖T a‖ ≤ C * ‖a‖ := by
  sorry

end OMA.S_mo_237668
