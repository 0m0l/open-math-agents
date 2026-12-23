import Mathlib

/-! # Is it possible to define Hopf algebra as an object in the category of associative algebras?

Source: https://mathoverflow.net/questions/140365
-/

open TensorProduct

namespace OMA.S_mo_140365

universe u v

/-- Coassociativity and the two counit diagrams in tensor-monoidal associative
algebras, tested on underlying linear maps. -/
def ComonoidLaws (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (d : A →ₐ[K] A ⊗[K] A) (e : A →ₐ[K] K) : Prop :=
  let dl := d.toLinearMap
  let el := e.toLinearMap
  (↑(TensorProduct.assoc K A A A) ∘ₗ dl.rTensor A ∘ₗ dl = dl.lTensor A ∘ₗ dl) ∧
  (el.rTensor A ∘ₗ dl = TensorProduct.mk K K A 1) ∧
  (el.lTensor A ∘ₗ dl = (TensorProduct.mk K A K).flip 1)

/-- The two convolution products with the identity are the convolution unit. -/
def InverseLaws (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (d : A →ₗ[K] A ⊗[K] A) (e : A →ₗ[K] K) (s : A →ₗ[K] A) : Prop :=
  ∀ a, LinearMap.mul' K A (s.rTensor A (d a)) = algebraMap K A (e a) ∧
       LinearMap.mul' K A (s.lTensor A (d a)) = algebraMap K A (e a)

theorem main :
    (∀ (K : Type u) (A : Type v) [Field K] [Ring A] [alg : Algebra K A]
        (d : A →ₐ[K] A ⊗[K] A) (e : A →ₐ[K] K),
      ComonoidLaws K A d e ↔
        ∃ b : Bialgebra K A, b.toAlgebra = alg ∧
          HEq b.toCoalgebra.toCoalgebraStruct.comul d.toLinearMap ∧
          HEq b.toCoalgebra.toCoalgebraStruct.counit e.toLinearMap) ∧
    (∀ (K : Type u) (A : Type v) [Field K] [Ring A] [b : Bialgebra K A],
      (∃ h : HopfAlgebra K A, h.toHopfAlgebraStruct.toBialgebra = b) ↔
        ∃ s : A →ₐ[K] Aᵐᵒᵖ,
          InverseLaws K A Coalgebra.comul Coalgebra.counit
            ((MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.toLinearMap ∘ₗ s.toLinearMap)) := by
  sorry

end OMA.S_mo_140365
