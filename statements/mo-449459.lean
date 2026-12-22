import Mathlib.RepresentationTheory.FiniteIndex

open CategoryTheory MonoidalCategory
noncomputable section

/-!
# The induced internal endomorphism representation in Ostrik's proof

Source: https://mathoverflow.net/questions/449459

This addresses the first question, including a projective representation
realized on the covering group. Its endomorphism representation descends
by conjugation, and the required Hom-set bijection uses the right adjoint
property of induction at finite index.
-/

namespace OMA.S_mo_449459

/-- The finite-group internal endomorphism construction. The surjection models
the covering group of a projective representation, and its kernel acts by
scalars. -/
theorem main :
    ∀ (k G K : Type) [Field k] [Group G] [Fintype G] [Group K]
      (H : Subgroup G) (p : K →* H) (hp : Function.Surjective p) (V : Rep k K),
      (∀ g : K, p g = 1 → ∃ c : k, ∀ v : V, V.ρ g v = c • v) →
      ∃ E : Rep k H, Nonempty (Rep.res p E ≅ (Rep.ihom V).obj V) ∧
        ∀ X : Rep k G, Nonempty
          ((X ⟶ Rep.ind H.subtype E) ≃
            ((Rep.res (H.subtype.comp p) X) ⊗ V ⟶ V)) := by
  sorry

end OMA.S_mo_449459
