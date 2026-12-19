import Mathlib

/-! # Cotangent complex of a trivial extension
Source: https://mathoverflow.net/questions/58864

We express the necessary zeroth-homology consequence of the proposed universal
isomorphism. For constant simplicial algebras H₀(L_{B/ℚ}) = Ω_{B/ℚ}.
Disproving this consequence disproves the proposed derived isomorphism.
The right module structure is required by TrivSqZeroExt; centrality says it
is the same as the given left action.
-/
namespace OMA.S_mo_58864

theorem main :
    ∀ (M : Type) [AddCommGroup M] [Module ℚ M]
      [Module ℚᵐᵒᵖ M] [IsCentralScalar ℚ M],
      Nonempty (KaehlerDifferential ℚ (TrivSqZeroExt ℚ M) ≃ₗ[ℚ] M) := by
  sorry

end OMA.S_mo_58864
