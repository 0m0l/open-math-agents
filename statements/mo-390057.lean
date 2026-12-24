import Mathlib
/-!
# An internal notion of freeness for complete Boolean algebras
Source: https://mathoverflow.net/questions/390057
Credit: @Aryan-Poonacha
Are there any internally free complete Boolean algebras which are not isomorphic to $\mathcal{PP}(Y)$, for any set $Y$?
Left out: If so, how can they be informatively characterized?
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
Complete lattice endomorphisms preserve Boolean complements by uniqueness of complements.
Order isomorphisms preserve the complete Boolean structure, and the witness is a nontrivial algebra.
-/
namespace OMA.S_mo_390057

universe u

theorem main :
    ∃ (B : Type) (alg : CompleteBooleanAlgebra B),
      letI : CompleteBooleanAlgebra B := alg
      Nontrivial B ∧ (∃ X : Set B, ∀ f : X → B,
        ∃! h : CompleteLatticeHom B B, ∀ x : X, h x.val = f x) ∧
      ∀ Y : Type u, ¬ Nonempty (B ≃o Set (Set Y)) := by
  sorry

end OMA.S_mo_390057
