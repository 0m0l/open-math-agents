import Mathlib

namespace OMA.S_mo_121765

/-- For a field extension `K / k`, an abelian group `A` equipped with an action of the Galois group
`Gal(K / k)` by group automorphisms, and a finite Galois-invariant subgroup `N ≤ A`, there exists
an abelian group `B` with a `Gal(K / k)`-action by group automorphisms and a surjective
Galois-equivariant homomorphism `φ : A →+ B` whose kernel is `N`. -/
theorem main :
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K]
      (A : Type) [AddCommGroup A] [DistribMulAction (K ≃ₐ[k] K) A]
      (N : AddSubgroup A) [Finite N],
      (∀ (σ : K ≃ₐ[k] K) (x : A), x ∈ N → σ • x ∈ N) →
      ∃ (B : Type) (_ : AddCommGroup B) (_ : DistribMulAction (K ≃ₐ[k] K) B) (φ : A →+ B),
        Function.Surjective φ ∧
        φ.ker = N ∧
        ∀ (σ : K ≃ₐ[k] K) (x : A), φ (σ • x) = σ • φ x := by
  sorry

end OMA.S_mo_121765
