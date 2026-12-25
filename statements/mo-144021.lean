import Mathlib

/-!
# Braid Group `B₃` Relations in `SL₂(ℤ)` and `S₃`

Source: https://mathoverflow.net/questions/144021 (question body noting that
the `E₂`-operad spaces are classifying spaces of braid groups, and comments on
the Grothendieck-Teichmuller group acting on profinite braid groups).

This statement formalizes three exact algebraic identities for the braid
generators of `B₃` under the canonical representations `B₃ → SL₂(ℤ)` and
`B₃ → S₃`:
1. **`SL₂(ℤ)` braid representation:**
   for `σ₁ = !![1, 1; 0, 1]` and `σ₂ = !![1, 0; -1, 1]` in `Matrix (Fin 2) (Fin 2) ℤ`,
   both have determinant `1`, they satisfy the Artin braid relation
   `σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂`, and the half-twist `Δ = σ₁ * σ₂ * σ₁ = !![0, 1; -1, 0]`
   satisfies `Δ ^ 2 = -1` (hence the full twist `Δ ^ 2` commutes with both `σ₁` and `σ₂`,
   and `Δ ^ 4 = 1`).
2. **Symmetric-group quotient `B₃ → S₃`:**
   for `s₁ = Equiv.swap (0 : Fin 3) 1` and `s₂ = Equiv.swap (1 : Fin 3) 2` in
   `Equiv.Perm (Fin 3)`, we have `s₁ * s₂ * s₁ = s₂ * s₁ * s₂` and `s₁^2 = 1`, `s₂^2 = 1`.
3. **Order of `S₃` and `SL₂(ℤ)` cyclic relation:**
   `Fintype.card (Equiv.Perm (Fin 3)) = 6` and `(σ₁ * σ₂) ^ 3 = -1`, `(σ₁ * σ₂) ^ 6 = 1`.

What is not formalized: the `E_n`-operad, etale homotopy types, or the
Drinfeld-Ihara embedding `Gal(ℚ̄/ℚ) ↪ GT̂`.

Credit: @yhay81
-/

namespace OMA.S_mo_144021

theorem main : (let σ₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]; let σ₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]; let Δ := σ₁ * σ₂ * σ₁; σ₁.det = 1 ∧ σ₂.det = 1 ∧ σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂ ∧ Δ = !![0, 1; -1, 0] ∧ Δ ^ 2 = -1 ∧ Δ ^ 4 = 1 ∧ (σ₁ * σ₂) ^ 3 = -1 ∧ (σ₁ * σ₂) ^ 6 = 1) ∧ (let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2; s₁ * s₂ * s₁ = s₂ * s₁ * s₂ ∧ s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ Fintype.card (Equiv.Perm (Fin 3)) = 6) := by sorry

end OMA.S_mo_144021
