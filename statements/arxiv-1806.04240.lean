import Mathlib

/-!
# Congruences with Eisenstein series and mu-invariants: duality lemma

Source: https://arxiv.org/abs/1806.04240
Credit: @pankajarm

Joel Bellaiche and Robert Pollack, Congruences with Eisenstein series and mu-invariants,
Appendix A, Lemma A.11 part (2).

What is stated: for a field K, a commutative K-algebra R, an R-module M and an ideal I of R,
the natural map (M/IM)^dual to M^dual (precomposition with the quotient map M to M/IM,
where X^dual = Hom_K(X, K)) is injective and its image is exactly M^dual[I], the K-linear
functionals phi with (a . phi) = 0 for all a in I, where (a . phi)(m) = phi(a m).
So (M/IM)^dual is isomorphic to M^dual[I] via this map, which is part (2) of the lemma.
Reading choices: IM is the submodule I • ⊤ of M; the R-action on M^dual is written out as
phi (a • m) = 0. The finiteness hypotheses of the paper (R finitely generated over K, M
finitely generated over R) are not needed and are dropped, which gives a more general claim.
Asks left out: part (1) of the lemma, M[I]^dual isomorphic to M^dual / I M^dual.
How it is settled: proved in the proof file, following the paper's argument.
-/

namespace OMA.S_arxiv_1806_04240

theorem main : ∀ (K R M : Type*) [Field K] [CommRing R] [Algebra K R] [AddCommGroup M]
    [Module R M] [Module K M] [IsScalarTower K R M] (I : Ideal R),
    Function.Injective
        (fun ψ : (M ⧸ (I • ⊤ : Submodule R M)) →ₗ[K] K =>
          ψ.comp ((I • ⊤ : Submodule R M).mkQ.restrictScalars K)) ∧
      Set.range
          (fun ψ : (M ⧸ (I • ⊤ : Submodule R M)) →ₗ[K] K =>
            ψ.comp ((I • ⊤ : Submodule R M).mkQ.restrictScalars K)) =
        {φ : M →ₗ[K] K | ∀ a ∈ I, ∀ m : M, φ (a • m) = 0} := by sorry

end OMA.S_arxiv_1806_04240
