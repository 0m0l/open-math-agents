import Mathlib

/-!
# Finite-Quotient Factorization of Galois Representations and Concentrated Hodge Numbers

Source: https://mathoverflow.net/questions/368375 (question body assuming
`h^{i, 2m-i}(X) = 0` for `i ≠ m` and asking whether `ρ_ℓ : Gal(ℚ̄/ℚ) → GL(H^{2m}(m))`
factors faithfully through a single finite quotient `Gal(E/ℚ)` for almost all `ℓ`).

This statement formalizes three exact algebraic cores:
1. **Faithful factorization through `G ⧸ N`:**
   for any groups `G, Q`, normal subgroup `N : Subgroup G` (`N.Normal`), and
   group homomorphism `ρ : G →* Q`, there exists an **injective** homomorphism
   `ψ : (G ⧸ N) →* Q` with `ψ.comp (QuotientGroup.mk' N) = ρ` if and only if
   `ρ.ker = N`.
2. **Common finite quotient isomorphism:**
   if `ρ₁ : G →* Q₁` and `ρ₂ : G →* Q₂` share the exact same kernel
   (`ρ₁.ker = ρ₂.ker`), then their images are isomorphic (`ρ₁.range ≃* ρ₂.range`).
3. **Concentrated Hodge numbers after Tate twist `(m)`:**
   if `h : ℕ → ℕ` satisfies `∀ i ≠ m, h i = 0`, then the total Hodge weight
   `∑ i ∈ Finset.range (2 * m + 1), (i : ℤ) * (h i : ℤ)` equals `(m : ℤ) * (h m : ℤ)`,
   so after Tate twisting by `m`, the shifted weight
   `∑ i ∈ Finset.range (2 * m + 1), ((i : ℤ) - m) * (h i : ℤ)` equals `0`!

What is not formalized: Hodge/Tate conjectures or Deligne's conjecture on
absolute Hodge cycles.

Credit: @yhay81
-/

namespace OMA.S_mo_368375

theorem main : (∀ (G Q : Type) [Group G] [Group Q] (N : Subgroup G) [N.Normal] (ρ : G →* Q), (∃ ψ : (G ⧸ N) →* Q, Function.Injective ψ ∧ ψ.comp (QuotientGroup.mk' N) = ρ) ↔ ρ.ker = N) ∧ (∀ (G Q₁ Q₂ : Type) [Group G] [Group Q₁] [Group Q₂] (ρ₁ : G →* Q₁) (ρ₂ : G →* Q₂), ρ₁.ker = ρ₂.ker → Nonempty (ρ₁.range ≃* ρ₂.range)) ∧ (∀ (m : ℕ) (h : ℕ → ℕ), (∀ i, i ≠ m → h i = 0) → (∑ i ∈ Finset.range (2 * m + 1), (i : ℤ) * (h i : ℤ)) = (m : ℤ) * (h m : ℤ) ∧ (∑ i ∈ Finset.range (2 * m + 1), ((i : ℤ) - (m : ℤ)) * (h i : ℤ)) = 0) := by sorry

end OMA.S_mo_368375
