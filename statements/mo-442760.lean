import Mathlib

/-!
# The residue field of the ring of integers of Cₚ
Source: https://mathoverflow.net/questions/442760

What is the residue field of the valuation ring of the completion of the algebraic
closure of Qₚ? For every prime p it is isomorphic to the algebraic closure of `ZMod p`.
The statement uses Mathlib's `PadicComplexInt` and `IsLocalRing.ResidueField` and asserts
an isomorphism of fields. This is a standard fact about Cₚ. The page suggests approximating representatives in the dense
algebraic closure and supplies no complete proof.
-/

namespace OMA.S_mo_442760

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    Nonempty (IsLocalRing.ResidueField (PadicComplexInt p) ≃+* AlgebraicClosure (ZMod p)) := by
  sorry

end OMA.S_mo_442760
