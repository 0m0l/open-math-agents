import Mathlib

namespace OMA.S_mo_384362

/-- The degree-1 Hochschild / cyclic nerve boundary map `b₁ : A ⊗_k A →ₗ[k] A`,
sending `a ⊗ b ↦ a * b - b * a`. -/
noncomputable def hochschildB1 (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    TensorProduct k A A →ₗ[k] A :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => a * b - b * a
          map_add' := fun b₁ b₂ => by ring
          map_smul' := fun r b => by simp [Algebra.smul_def]; ring }
      map_add' := fun a₁ a₂ => by ext b; simp; ring
      map_smul' := fun r a => by ext b; simp [Algebra.smul_def]; ring }

/-- For any commutative `k`-algebra `A`, the degree-0 Hochschild homology from
Definition 1 (`(A ⊗_k A) / ker μ`, modelling `A ⊗_{A ⊗_k A} A`) and Definition 2
(`A / im b₁`, the `0`-th homology of the cyclic nerve) are both `k`-linearly
isomorphic to `A`, and hence to each other. -/
theorem main :
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A],
      Nonempty (((TensorProduct k A A) ⧸ LinearMap.ker (LinearMap.mul' k A)) ≃ₗ[k] A) ∧
      Nonempty ((A ⧸ LinearMap.range (hochschildB1 k A)) ≃ₗ[k] A) := by
  sorry

end OMA.S_mo_384362
