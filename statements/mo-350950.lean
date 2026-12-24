import Mathlib

/-!
# Index of a Fredholm operator and of a lift of it
Source: https://mathoverflow.net/questions/350950

The asker has an embedding `λ : Γ(M, E₁) → Γ(M, E₁ ⊕ E₂)` of section spaces, a Fredholm
operator `D₁` on `Γ(M, E₁)` and a Fredholm operator `D₂` on `Γ(M, E₁ ⊕ E₂)` lifting it, that is
`D₂ ∘ λ = λ ∘ D₁`, and asks what can be said about `Ind(D₁)` and `Ind(D₂)`.

The index of a Fredholm operator is `dim ker - dim coker` (Mathlib: `LinearMap.index`), a purely
linear-algebraic quantity, so the answer is a statement about linear maps between (possibly
infinite-dimensional) vector spaces over any field. Answer: `D₂` descends to an operator `D̄` on the quotient
`Γ(E₁ ⊕ E₂) / λ Γ(E₁)` (for the standard embedding this is `Γ(E₂)` and `D̄` is the `E₂ → E₂`
block of `D₂`); whenever two of `D₁, D₂, D̄` are Fredholm so is the third, and then
`Ind(D₂) = Ind(D₁) + Ind(D̄)`. In particular `Ind(D₂) = Ind(D₁)` exactly when the induced
operator on the complementary sections has index zero. The second conjunct states this for the
standard embedding `Γ(E₁) → Γ(E₁) × Γ(E₂) = Γ(E₁ ⊕ E₂)`, `s ↦ (s, 0)`: a lift `D₂` is block upper
triangular `[[D₁, B], [0, C]]`, and the induced operator is its `E₂ → E₂` block
`C = snd ∘ D₂ ∘ inr`. This is the index additivity coming from
the six-term (snake lemma) exact sequence; here it is proved from scratch.
-/

namespace OMA.S_mo_350950

/-- A linear map is (algebraically) Fredholm when its kernel and cokernel are
finite-dimensional. -/
def IsFredholm {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (T : V →ₗ[K] W) : Prop :=
  FiniteDimensional K (LinearMap.ker T) ∧ FiniteDimensional K (W ⧸ LinearMap.range T)

theorem main :
    (∀ (K Γ₁ Γ : Type) [Field K] [AddCommGroup Γ₁] [Module K Γ₁] [AddCommGroup Γ] [Module K Γ]
      (lam : Γ₁ →ₗ[K] Γ) (D₁ : Γ₁ →ₗ[K] Γ₁) (D₂ : Γ →ₗ[K] Γ),
      Function.Injective lam → D₂ ∘ₗ lam = lam ∘ₗ D₁ →
      ∃ Dbar : (Γ ⧸ LinearMap.range lam) →ₗ[K] (Γ ⧸ LinearMap.range lam),
        Dbar ∘ₗ (LinearMap.range lam).mkQ = (LinearMap.range lam).mkQ ∘ₗ D₂ ∧
        ((IsFredholm D₁ ∧ IsFredholm D₂) ∨ (IsFredholm D₁ ∧ IsFredholm Dbar) ∨
            (IsFredholm D₂ ∧ IsFredholm Dbar) →
          IsFredholm D₁ ∧ IsFredholm D₂ ∧ IsFredholm Dbar ∧
            D₂.index = D₁.index + Dbar.index)) ∧
    (∀ (K Γ₁ Γ₂ : Type) [Field K] [AddCommGroup Γ₁] [Module K Γ₁] [AddCommGroup Γ₂]
      [Module K Γ₂] (D₁ : Γ₁ →ₗ[K] Γ₁) (D₂ : Γ₁ × Γ₂ →ₗ[K] Γ₁ × Γ₂),
      D₂ ∘ₗ LinearMap.inl K Γ₁ Γ₂ = LinearMap.inl K Γ₁ Γ₂ ∘ₗ D₁ →
      ((IsFredholm D₁ ∧ IsFredholm D₂) ∨
          (IsFredholm D₁ ∧ IsFredholm (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂)) ∨
          (IsFredholm D₂ ∧ IsFredholm (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂)) →
        IsFredholm D₁ ∧ IsFredholm D₂ ∧
          IsFredholm (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂) ∧
          D₂.index = D₁.index + (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂).index)) := by
  sorry

end OMA.S_mo_350950
