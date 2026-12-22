import Mathlib

/-!
# Covering a finite set of points of height 1 by an affine open

Source: https://mathoverflow.net/questions/189158
Credit: @bufoproover

Let `R` be a commutative Noetherian ring and let `X` be a normal integral
`R`-scheme that is separated and of finite type over `R`. Given points
`x₁, …, xₙ` of height exactly one in `X`, does a single affine open
subset `U` of `X` contain them all? The expected answer is yes.

The `R`-scheme structure is a morphism `X ⟶ Spec R`. Finite type means
that this morphism is locally of finite type and quasi-compact.
Normality means that every local ring of `X` is an integrally closed
domain. Height one means that the local ring at the point has Krull
dimension one. The family is indexed by `Fin n`, whose indices
`0, …, n - 1` correspond to `1, …, n` in the source. The length `n`
may be zero, and the points need not be distinct. The affine open
must contain every listed point and need not be a proper subset of `X`.
-/

namespace OMA.S_mo_189158

open AlgebraicGeometry CategoryTheory

theorem main :
    ∀ (R : Type*) [CommRing R] [IsNoetherianRing R]
      (X : Scheme) (f : X ⟶ Spec (CommRingCat.of R))
      [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
      [AlgebraicGeometry.IsIntegral X],
      (∀ y : X, IsDomain ↥(X.presheaf.stalk y) ∧
        IsIntegrallyClosed ↥(X.presheaf.stalk y)) →
      ∀ (n : ℕ) (x : Fin n → X),
        (∀ i : Fin n, ringKrullDim ↥(X.presheaf.stalk (x i)) = 1) →
        ∃ U : X.Opens, IsAffineOpen U ∧ ∀ i : Fin n, x i ∈ U := by
  sorry

end OMA.S_mo_189158
