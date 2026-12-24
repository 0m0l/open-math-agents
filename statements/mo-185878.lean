import Mathlib

/-!
# Abelian covering deck groups and the commutator quotient correspondence

Source: https://mathoverflow.net/questions/185878 (question body and comment).
The question studies intermediate abelian covers `X_A → X` of a compact Kähler manifold `X`
associated to subgroups `A ⊆ H₁(X, ℤ)`, with deck group `H₁(X, ℤ) / A` (in particular, the
maximal abelian cover `X₀` corresponds to `A = 0` and the commutator subgroup `[π₁(X), π₁(X)]`).
The question also asks about finite generation of `H*(X_A, ℂ)` over `ℂ` (with comment clarifying
finite generation over the group ring `ℤ[H₁(X, ℤ) / A]` of covering transformations).

Here we formalize the exact algebraic foundation of that setup for any group `G`:
1. Pulling back subgroups `A ≤ Abelianization G` along `Abelianization.of : G →* Abelianization G`
   yields normal subgroups `H = A.comap Abelianization.of` containing `commutator G`, and
   `G ⧸ H ≃* Abelianization G ⧸ A` (so `A = ⊥` recovers `H = commutator G` and
   `G ⧸ commutator G ≃* Abelianization G`).
2. Conversely, every normal subgroup `H ⊴ G` containing `commutator G` (equivalently, every
   normal subgroup `H` with commutative quotient `G ⧸ H`) equals `(H.map Abelianization.of).comap Abelianization.of`.
3. Whenever `G` is finitely generated, `G ⧸ H` is a finitely generated abelian group, and the
   integral group ring `ℤ[G ⧸ H]` (as `MonoidAlgebra ℤ (G ⧸ H)`) is a commutative Noetherian ring
   (so any finitely generated `ℤ[G ⧸ H]`-module is Noetherian).

Not stated here: Kähler manifolds, universal/abelian covering spaces, singular cohomology
`H*(X_A, ℂ)`, or the Dwyer–Fried / Suciu characteristic-variety criteria.

Credit: @yhay81
-/

namespace OMA.S_mo_185878

theorem main :
    ∀ (G : Type*) [Group G],
      (∀ (A : Subgroup (Abelianization G)),
        let H : Subgroup G := A.comap (Abelianization.of (G := G))
        H.Normal ∧
        commutator G ≤ H ∧
        Nonempty (G ⧸ H ≃* Abelianization G ⧸ A)) ∧
      (∀ (H : Subgroup G) [H.Normal],
        commutator G ≤ H ↔ ∀ x y : G ⧸ H, x * y = y * x) ∧
      (∀ (H : Subgroup G) [H.Normal],
        commutator G ≤ H →
        (H.map (Abelianization.of (G := G))).comap (Abelianization.of (G := G)) = H) ∧
      (⊥ : Subgroup (Abelianization G)).comap (Abelianization.of (G := G)) = commutator G ∧
      (Group.FG G → ∀ (H : Subgroup G) [H.Normal], commutator G ≤ H →
        IsNoetherianRing (MonoidAlgebra ℤ (G ⧸ H))) := by
  sorry

end OMA.S_mo_185878
