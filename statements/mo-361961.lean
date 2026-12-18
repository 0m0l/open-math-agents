import Mathlib

/-!
# DeMeyer's question on Brauer classes of residue fields

Source: https://mathoverflow.net/questions/361961

Is there a commutative local ring whose residue field has a Brauer class
that is not the scalar extension of any Azumaya algebra over the ring?
The condition on matrix algebras expresses Brauer equivalence over the
residue field.
-/
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_361961

open scoped TensorProduct

theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R),
      ∃ B : CSA (IsLocalRing.ResidueField R),
        ∀ (A : Type) [Ring A] [Algebra R A] [IsAzumaya R A],
          ∀ (m n : ℕ), 0 < m → 0 < n →
            IsEmpty (Matrix (Fin m) (Fin m) (IsLocalRing.ResidueField R ⊗[R] A)
              ≃ₐ[IsLocalRing.ResidueField R] Matrix (Fin n) (Fin n) B) := by
  sorry

end OMA.S_mo_361961
