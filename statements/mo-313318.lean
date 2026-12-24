import Mathlib

namespace OMA.S_mo_313318

def IsDualizableModule (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N)
    (η : R →ₗ[R] TensorProduct R M N)
    (ε : TensorProduct R N M →ₗ[R] R),
    (∀ m : M,
      (TensorProduct.rid R M).toLinearMap
        ((TensorProduct.map LinearMap.id ε)
          ((TensorProduct.assoc R M N M).toLinearMap
            ((TensorProduct.map η LinearMap.id)
              ((TensorProduct.lid R M).symm.toLinearMap m)))) = m) ∧
    (∀ n : N,
      (TensorProduct.lid R N).toLinearMap
        ((TensorProduct.map ε LinearMap.id)
          ((TensorProduct.assoc R N M N).symm.toLinearMap
            ((TensorProduct.map LinearMap.id η)
              ((TensorProduct.rid R N).symm.toLinearMap n)))) = n)

theorem main :
    ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
      IsDualizableModule R M ↔ Module.Finite R M ∧ Module.Projective R M := by
  sorry

end OMA.S_mo_313318
