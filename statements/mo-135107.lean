import Mathlib

/-!
# A split extension is a semidirect product for the conjugation action

Source: https://mathoverflow.net/questions/135107 (monodromy of Gauss-Manin over a Shimura
variety), the only answer: the homotopy exact sequence
`0 → π₁(𝒜_x) = ℤ^{2g} → π₁(𝒜) → π₁(X) = Γ → 1` splits via the zero section, and the induced
action of `Γ` on `π₁(𝒜_x) = H₁(𝒜_x)` is the monodromy of `H₁`.

Credit: @yhay81

Conventions. Only the group theory behind "splits, and `Γ` acts on the kernel" is stated, for
arbitrary groups: `1 → A → E → Γ → 1` is exact (`i : A →* E` injective, `range i = ker π`,
`π : E →* Γ` surjective) and `s : Γ →* E` is a splitting (`π ∘ s = id`). Then there is an action
`φ : Γ →* MulAut A` of `Γ` on `A` by conjugation through `s`
(`i (φ γ a) = s γ * i a * (s γ)⁻¹`), and `(a, γ) ↦ i a * s γ` is an isomorphism
`A ⋊[φ] Γ ≃* E`.

Not stated: the topology (Ehresmann fibration, homotopy sequence, the zero section), the
identification of the action with the standard symplectic action of `Γ ⊆ Sp_{2g}(ℤ)` and its
dual on `H¹`, and the question's further questions about cusps and Hilbert modular varieties.
-/

namespace OMA.S_mo_135107

theorem main :
    ∀ (A E Γ : Type) [Group A] [Group E] [Group Γ] (i : A →* E) (π : E →* Γ),
      Function.Injective i → i.range = π.ker → Function.Surjective π →
      ∀ s : Γ →* E, (∀ γ, π (s γ) = γ) →
      ∃ φ : Γ →* MulAut A, (∀ γ a, i (φ γ a) = s γ * i a * (s γ)⁻¹) ∧
        ∃ e : A ⋊[φ] Γ ≃* E, ∀ a γ, e ⟨a, γ⟩ = i a * s γ := by
  sorry

end OMA.S_mo_135107
