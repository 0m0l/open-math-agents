import Mathlib

namespace OMA.S_mo_167710

theorem main :
    (∀ (R A B C : Type) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
        [Algebra R A] [Algebra R B] [Algebra R C]
        (f : A →ₐ[R] C) (g : B →ₐ[R] C),
        ∃! h : TensorProduct R A B →ₐ[R] C,
          h.comp Algebra.TensorProduct.includeLeft = f ∧
          h.comp Algebra.TensorProduct.includeRight = g) ∧
    (∃ (R A B C : Type) (_ : CommRing R) (_ : Ring A) (_ : Ring B) (_ : Ring C)
        (_ : Algebra R A) (_ : Algebra R B) (_ : Algebra R C)
        (f : A →ₐ[R] C) (g : B →ₐ[R] C),
        ¬ ∃ h : TensorProduct R A B →ₐ[R] C,
          h.comp Algebra.TensorProduct.includeLeft = f ∧
          h.comp Algebra.TensorProduct.includeRight = g) := by
  sorry

end OMA.S_mo_167710
