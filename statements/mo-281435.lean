import Mathlib

/-!
# Jacobson radicals of tensor products of commutative Frobenius algebras

Source: https://mathoverflow.net/questions/281435

The third question asserts that for any two finite-dimensional commutative Frobenius algebras
`A` and `B` over a common field `k`, the Jacobson radical of `A ⊗[k] B` is
`rad(A) ⊗[k] B + A ⊗[k] rad(B)`.
The two summands are the ideals extended along the canonical maps into the tensor product.
This is the asserted algebraic identity used in the comparison with the boundary of a product.
The source places no separability or perfection hypothesis on the base field.
-/

open scoped TensorProduct

namespace OMA.S_mo_281435

/-- A Frobenius functional on a finite-dimensional commutative algebra has a nondegenerate
multiplication pairing. Commutativity makes the left and right conditions equivalent. -/
def HasFrobeniusForm (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∃ ε : A →ₗ[k] k, ∀ a : A, (∀ b : A, ε (a * b) = 0) → a = 0

theorem main :
    ∀ (k A B : Type) [Field k] [CommRing A] [CommRing B]
      [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B],
    HasFrobeniusForm k A → HasFrobeniusForm k B →
    (⊥ : Ideal (A ⊗[k] B)).jacobson =
      (⊥ : Ideal A).jacobson.map
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom ⊔
      (⊥ : Ideal B).jacobson.map
          (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom := by
  sorry

end OMA.S_mo_281435
