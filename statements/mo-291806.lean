import Mathlib

/-! # How does 𝒪_{C_K} / p 𝒪_{C_K} look like?
Source: https://mathoverflow.net/questions/291806

The canonical description is 𝒪_{K̄}/p: completion does not change this
quotient. We state the stronger dense-isometric-extension version, so it
applies to the algebraic closure of any p-adic field and its completion.
The subrings A and B are specified to be exactly the norm ≤ 1 elements.
-/
namespace OMA.S_mo_291806

theorem main : ∀ (F E : Type) [NormedField F] [NormedField E]
    [IsUltrametricDist E] (f : F →+* E),
    (∀ x, ‖f x‖ = ‖x‖) → DenseRange f →
    ∀ (A : Subring F) (B : Subring E),
    (∀ x, x ∈ A ↔ ‖x‖ ≤ 1) → (∀ x, x ∈ B ↔ ‖x‖ ≤ 1) →
    ∀ (p : A), (p : F) ≠ 0 →
    ∃ (g : A →+* B) (e : (A ⧸ Ideal.span {p}) ≃+*
      (B ⧸ Ideal.span {g p})),
      (∀ a : A, (g a : E) = f a) ∧
      (∀ a : A, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (g a)) := by
  sorry
end OMA.S_mo_291806
