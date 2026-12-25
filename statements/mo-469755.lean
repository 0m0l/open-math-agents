import Mathlib

/-!
# Unramified Representations Along a Divisor and Inertia Normal Closure

Source: https://mathoverflow.net/questions/469755 (question body defining a
representation to be unramified along `D` if it vanishes on every inertia group
`I_ζ`, and comment recalling that `R / (d)` regular implies `R` regular).

This statement formalizes three exact algebraic cores:
1. **Normal closure factorization through the unramified quotient:**
   for any groups `G, H`, index type `ι`, family of inertia subgroups
   `I : ι → Subgroup G`, and representation `ρ : G →* H`, letting
   `N = Subgroup.normalClosure (⋃ i, (I i : Set G))`, we have
   `(∀ i, I i ≤ ρ.ker) ↔ N ≤ ρ.ker`, and when this holds `ρ` factors uniquely
   through `QuotientGroup.mk' N : G →* G ⧸ N`.
2. **Factorization uniqueness:**
   if `ψ₁, ψ₂ : G ⧸ N →* H` satisfy `ψ₁.comp (QuotientGroup.mk' N) = ψ₂.comp (QuotientGroup.mk' N)`,
   then `ψ₁ = ψ₂`.
3. **Proper principal quotient chain (`Tag 00NU` ideal chain):**
   for any integral domain `R` and any nonzero non-unit element `d : R`, the
   principal ideal `Ideal.span {d}` satisfies `⊥ < Ideal.span {d}` and
   `Ideal.span {d} < ⊤` (strict chain of length `2` corresponding to the
   codimension-`1` divisor `D = V(d)`).

What is not formalized: Zariski-Nagata purity, Henselian local rings, or lisse
`Qbar_l`-sheaves on noetherian schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_469755

theorem main : (∀ (G H ι : Type) [Group G] [Group H] (I : ι → Subgroup G) (ρ : G →* H), let N := Subgroup.normalClosure (⋃ i, (I i : Set G)); ((∀ i, I i ≤ ρ.ker) ↔ N ≤ ρ.ker) ∧ ((∀ i, I i ≤ ρ.ker) → ∃! ψ : (G ⧸ N) →* H, ψ.comp (QuotientGroup.mk' N) = ρ)) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] (d : R), d ≠ 0 → ¬ IsUnit d → (⊥ : Ideal R) < Ideal.span {d} ∧ Ideal.span {d} < ⊤) := by sorry

end OMA.S_mo_469755
