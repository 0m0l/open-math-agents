import Mathlib

namespace OMA.S_mo_297611

/-- For every `m : ℕ`, the block-diagonal embedding
`SO(m) × SO(2) ↪ SO(m + 2)` (indexed by `Fin m ⊕ Fin 2`) is an injective group homomorphism,
and the standard representation `(Fin m ⊕ Fin 2) → ℝ` of `SO(m + 2)` restricted to
`SO(m) × SO(2)` splits as the direct sum of two invariant subspaces `V₁` and `V₂`
(with `V₁ ⊓ V₂ = ⊥` and `V₁ ⊔ V₂ = ⊤`) on which `SO(m) × SO(2)` acts via the first and
second factors respectively. -/
theorem main :
    ∀ m : ℕ,
    ∃ (ι : Matrix.specialOrthogonalGroup (Fin m) ℝ × Matrix.specialOrthogonalGroup (Fin 2) ℝ →*
        Matrix.specialOrthogonalGroup (Fin m ⊕ Fin 2) ℝ)
      (V₁ V₂ : Submodule ℝ (Fin m ⊕ Fin 2 → ℝ)),
      Function.Injective ι ∧
      V₁ ⊓ V₂ = ⊥ ∧
      V₁ ⊔ V₂ = ⊤ ∧
      (∀ (g : Matrix.specialOrthogonalGroup (Fin m) ℝ × Matrix.specialOrthogonalGroup (Fin 2) ℝ)
        (v : Fin m ⊕ Fin 2 → ℝ), v ∈ V₁ → (ι g).1.mulVec v ∈ V₁) ∧
      (∀ (g : Matrix.specialOrthogonalGroup (Fin m) ℝ × Matrix.specialOrthogonalGroup (Fin 2) ℝ)
        (v : Fin m ⊕ Fin 2 → ℝ), v ∈ V₂ → (ι g).1.mulVec v ∈ V₂) ∧
      (∀ (A : Matrix.specialOrthogonalGroup (Fin m) ℝ)
        (B : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (v : Fin m ⊕ Fin 2 → ℝ),
        v ∈ V₁ → ∀ i : Fin m, (ι (A, B)).1.mulVec v (Sum.inl i) = A.1.mulVec (v ∘ Sum.inl) i) ∧
      (∀ (A : Matrix.specialOrthogonalGroup (Fin m) ℝ)
        (B : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (v : Fin m ⊕ Fin 2 → ℝ),
        v ∈ V₂ → ∀ j : Fin 2, (ι (A, B)).1.mulVec v (Sum.inr j) = B.1.mulVec (v ∘ Sum.inr) j) := by
  sorry

end OMA.S_mo_297611
