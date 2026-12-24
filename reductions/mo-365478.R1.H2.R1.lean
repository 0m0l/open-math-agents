import OMAReductions.R_mo_365478_R1

namespace OMA.R_mo_365478_R1_H2_R1

open OMA.S_mo_365478 (diffOpRing IsSkewFieldOfFractions)

/-- Case where `A` admits a nonconstant embedding into `k[X]` (so `B` does not). -/
def H1 : Prop :=
  ∀ (k A B : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B],
    Algebra.FiniteType k A → Algebra.FiniteType k B →
    (∃ f : A →ₐ[k] Polynomial k, Function.Injective f ∧
      ∃ a : A, ∀ c : k, f a ≠ Polynomial.C c) →
    (¬ ∃ g : B →ₐ[k] Polynomial k, Function.Injective g ∧
      ∃ b : B, ∀ c : k, g b ≠ Polynomial.C c) →
    ∀ (Q Q' : Type) [DivisionRing Q] [Algebra k Q] [DivisionRing Q'] [Algebra k Q']
      (φ : diffOpRing k A →ₐ[k] Q) (ψ : diffOpRing k B →ₐ[k] Q'),
      IsSkewFieldOfFractions Q φ → IsSkewFieldOfFractions Q' ψ → Nonempty (Q ≃ₐ[k] Q') →
      Nonempty (FractionRing A ≃ₐ[k] FractionRing B)

/-- Case where `A` has no nonconstant embedding into `k[X]`. -/
def H2 : Prop :=
  ∀ (k A B : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B],
    Algebra.FiniteType k A → Algebra.FiniteType k B →
    (¬ ∃ f : A →ₐ[k] Polynomial k, Function.Injective f ∧
      ∃ a : A, ∀ c : k, f a ≠ Polynomial.C c) →
    ∀ (Q Q' : Type) [DivisionRing Q] [Algebra k Q] [DivisionRing Q'] [Algebra k Q']
      (φ : diffOpRing k A →ₐ[k] Q) (ψ : diffOpRing k B →ₐ[k] Q'),
      IsSkewFieldOfFractions Q φ → IsSkewFieldOfFractions Q' ψ → Nonempty (Q ≃ₐ[k] Q') →
      Nonempty (FractionRing A ≃ₐ[k] FractionRing B)

theorem main : H1 → H2 → OMA.R_mo_365478_R1.H2 := by
  intro h1 h2 k A B _ _ _ _ _ _ _ _ _ hA hB hnot Q Q' _ _ _ _ φ ψ hφ hψ hQQ'
  by_cases ha : ∃ f : A →ₐ[k] Polynomial k, Function.Injective f ∧
      ∃ a : A, ∀ c : k, f a ≠ Polynomial.C c
  · exact h1 k A B hA hB ha (fun hb => hnot ⟨ha, hb⟩) Q Q' φ ψ hφ hψ hQQ'
  · exact h2 k A B hA hB ha Q Q' φ ψ hφ hψ hQQ'

end OMA.R_mo_365478_R1_H2_R1
