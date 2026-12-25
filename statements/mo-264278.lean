import Mathlib

/-!
# Adjoint Group Invariance under Central Extensions and CM Torus Products

Source: https://mathoverflow.net/questions/264278 (question body and comment by
Keerthi Madapusi Pera explaining that in Deligne's construction of Hodge-type
covers of an adjoint abelian-type Shimura datum `(G', X')`, multiplying by an
arbitrary CM torus preserves `(G^{ad}, X^{ad})`).

This statement formalizes the exact group-theoretic core:
1. For any group `G` and any abelian group `T`, the center of `G × T` is
   `(Subgroup.center G).prod ⊤`, and the adjoint quotient `(G × T) / Z(G × T)`
   is canonically isomorphic to `G / Z(G)`.
2. For any surjective group homomorphism `f : G₁ →* G₂` with central kernel
   (`f.ker ≤ Subgroup.center G₁`), `f` maps `Subgroup.center G₁` into
   `Subgroup.center G₂`, and if `G₂` is adjoint (centerless, `Subgroup.center G₂ = ⊥`),
   then `f.ker = Subgroup.center G₁` and `G₁ / Z(G₁) ≃* G₂`.
3. For any group `G`, every central element acts trivially by conjugation on `G`.

What is not formalized: reductive algebraic group schemes, Deligne's Hodge
cocharacters, or Shimura varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_264278

theorem main : (∀ (G T : Type) [Group G] [CommGroup T], Subgroup.center (G × T) = (Subgroup.center G).prod ⊤ ∧ Nonempty ((G × T) ⧸ Subgroup.center (G × T) ≃* G ⧸ Subgroup.center G)) ∧ (∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] (f : G₁ →* G₂), Function.Surjective f → f.ker ≤ Subgroup.center G₁ → (Subgroup.center G₁).map f ≤ Subgroup.center G₂ ∧ (Subgroup.center G₂ = ⊥ → f.ker = Subgroup.center G₁ ∧ Nonempty (G₁ ⧸ Subgroup.center G₁ ≃* G₂))) ∧ (∀ (G : Type) [Group G] (z : G), z ∈ Subgroup.center G → ∀ g : G, z * g * z⁻¹ = g) := by sorry

end OMA.S_mo_264278
