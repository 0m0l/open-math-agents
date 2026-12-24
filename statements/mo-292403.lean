import Mathlib

/-!
# Is the property of being a connected component local?

Source: https://mathoverflow.net/questions/292403
Credit: @Andyi955

Let `X` be a quasi-compact, quasi-separated (qcqs) scheme, and let `Z ⊆ X` be a closed subscheme.
Assume there exists an open affine subscheme `U ⊆ X` containing `Z` such that `Z` is a connected
component of `U`. Does this imply that `Z` is a connected component of `X`?

Conventions:
- A qcqs scheme is an `AlgebraicGeometry.Scheme.{u}` with `[CompactSpace X]` and
  `[QuasiSeparatedSpace X]`.
- As noted in the question, being a connected component depends only on the underlying topological
  space, so the closed subscheme `Z ⊆ X` is represented by its underlying closed subset
  `Z : Set X` (`IsClosed Z`).
- An open affine subscheme `U ⊆ X` is `U : X.Opens` satisfying `AlgebraicGeometry.IsAffineOpen U`.
- Being a connected component of `U` (in the subspace topology) is formalized as
  `∃ x ∈ (U : Set X), connectedComponentIn (U : Set X) x = Z`, and being a connected component of
  `X` is `∃ x : X, connectedComponent x = Z`.
-/

namespace OMA.S_mo_292403

universe u

/-- If `X` is a qcqs scheme, `U` is an affine open subset of `X`, and `Z ⊆ U` is a closed subset
of `X` that is a connected component of `U`, then `Z` is a connected component of `X`. -/
theorem main :
    ∀ (X : AlgebraicGeometry.Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
      (U : X.Opens) (Z : Set X),
      AlgebraicGeometry.IsAffineOpen U →
      IsClosed Z →
      Z ⊆ (U : Set X) →
      (∃ x ∈ (U : Set X), connectedComponentIn (U : Set X) x = Z) →
      ∃ x : X, connectedComponent x = Z := by
  sorry

end OMA.S_mo_292403
