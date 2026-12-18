import Mathlib

/-!
# Given non-type-I subfactors R ⊂ S, must S have a projection that meets no projection in R except 1?

Source: https://mathoverflow.net/questions/344755
Credit: @bufoproover

Let R ⊂ S be distinct non-type-I von Neumann factors. Must S contain a
nonzero projection P such that every projection in R that meets P is the
identity? Two projections meet if they have a common nonzero subprojection
in S, or equivalently if their meet in the projection lattice of S is nonzero.

The inclusion is proper and unital, and both algebras act on the same
nonzero complex Hilbert space, with no separability assumption. Each factor
has center consisting exactly of scalar multiples of the identity. For a
factor, non-type-I means it has no minimal nonzero projections. A projection
is a self-adjoint idempotent, and a projection T is a subprojection of P
when P − T is a positive operator.

The source notes that the answer is yes for split inclusions: if there is
an intermediate type I factor N, use a star isomorphism from N onto B(K)
and take the rank-one projection onto the span of a vector separating for
the image of R. The question is stated for all proper inclusions; the split
case explains why the non-split case is of interest.
-/

namespace OMA.S_mo_344755

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def HasNoMinimalProjections (M : VonNeumannAlgebra H) : Prop :=
  ∀ p ∈ M.toStarSubalgebra, IsStarProjection p → p ≠ 0 →
    ∃ q ∈ M.toStarSubalgebra,
      IsStarProjection q ∧ q ≠ 0 ∧ q ≠ p ∧ ContinuousLinearMap.IsPositive (p - q)

def Meets (S : VonNeumannAlgebra H) (p q : H →L[ℂ] H) : Prop :=
  ∃ t ∈ S.toStarSubalgebra,
    IsStarProjection t ∧ t ≠ 0 ∧
      ContinuousLinearMap.IsPositive (p - t) ∧ ContinuousLinearMap.IsPositive (q - t)

theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] (R S : VonNeumannAlgebra H),
      R.toStarSubalgebra < S.toStarSubalgebra →
      Algebra.IsCentral ℂ ↥(R.toStarSubalgebra) →
      Algebra.IsCentral ℂ ↥(S.toStarSubalgebra) →
      HasNoMinimalProjections R →
      HasNoMinimalProjections S →
      ∃ p ∈ S.toStarSubalgebra, IsStarProjection p ∧ p ≠ 0 ∧
        ∀ q ∈ R.toStarSubalgebra, IsStarProjection q → Meets S p q → q = 1 := by
  sorry

end OMA.S_mo_344755
