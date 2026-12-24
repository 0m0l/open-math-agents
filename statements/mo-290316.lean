import Mathlib

/-!
Source: https://mathoverflow.net/questions/290316
Credit: @Kay0k1

Discrete abelian infinite loop spaces, degree-zero integral model. A group map induces a multiplicative augmented map on integral monoid algebras, with augmentation given by the trivial character. No simplicial spectrum realization.
-/

namespace OMA.S_mo_290316

theorem main :
  ∀ (A B : Type) [CommGroup A] [CommGroup B] (f : A →* B),
    ∃ F : MonoidAlgebra ℤ A →ₐ[ℤ] MonoidAlgebra ℤ B,
      (∀ a, F (MonoidAlgebra.of ℤ A a) = MonoidAlgebra.of ℤ B (f a)) ∧
      (MonoidAlgebra.lift ℤ ℤ B (1 : B →* ℤ)).comp F =
        MonoidAlgebra.lift ℤ ℤ A (1 : A →* ℤ) := by
  sorry

end OMA.S_mo_290316
