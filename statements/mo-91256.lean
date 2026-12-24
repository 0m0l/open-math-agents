import Mathlib

namespace OMA.S_mo_91256

theorem main :
    ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B),
    ∃ φ : KaehlerDifferential R A ≃ₗ[R] KaehlerDifferential R B,
      (∀ (a : A) (x : KaehlerDifferential R A), φ (a • x) = e a • φ x) ∧
      (∀ a : A, φ (KaehlerDifferential.D R A a) = KaehlerDifferential.D R B (e a)) := by
  sorry

end OMA.S_mo_91256
