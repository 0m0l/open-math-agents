import Mathlib

/-!
Source: https://mathoverflow.net/questions/376722
Credit: @Kay0k1

Faithful flatness issue in the completion question: at any prime, localization detects vanishing of a finitely generated module exactly when a single element outside the prime annihilates it. Finite generating family formulation; no general equivariant K-theory claim.
-/

namespace OMA.S_mo_376722

theorem main :
  ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime] (s : Finset M),
    (∀ x ∈ s, ∃ a : R, a ∉ P ∧ a • x = 0) ↔
    ∃ a : R, a ∉ P ∧ ∀ x ∈ s, a • x = 0 := by
  sorry

end OMA.S_mo_376722
