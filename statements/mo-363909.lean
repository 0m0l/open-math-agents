import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Compact

/-!
# A rank-one projection whose commutator with any `T` has rank at most 2

Source: https://mathoverflow.net/questions/363909, comment on the question by Nik Weaver: "The
existence of a compact operator with `rank(TK − KT) ≤ 2` is trivial ... fix a unit vector and
let `K` be the orthogonal projection onto its span. Now you give me an arbitrary bounded operator
`T` and I notice that the commutator with my `K` has rank at most 2."

Conventions: `H` is a complex Hilbert space; operators are `H →L[ℂ] H`; `K` is
`(ℂ ∙ v).starProjection`, the orthogonal projection onto the span of `v` as an operator on `H`;
the rank of an operator is the dimension of its range.

Stated here: for every bounded `T` and every unit vector `v`, the projection `K` is nonzero and
compact, and `TK − KT` has finite-dimensional range of dimension at most 2.

Credit: @yhay81

Not stated here: the question's main ask (whether a nonzero compact `K` with
`rank(TK − KT) = 1` gives invariant subspaces, via Lomonosov-type theorems), and the invariant
subspace problem itself.
-/

namespace OMA.S_mo_363909

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (v : H), ‖v‖ = 1 →
    (ℂ ∙ v).starProjection ≠ 0 ∧ IsCompactOperator (ℂ ∙ v).starProjection ∧
      FiniteDimensional ℂ (LinearMap.range
        ((T * (ℂ ∙ v).starProjection - (ℂ ∙ v).starProjection * T : H →L[ℂ] H) : H →ₗ[ℂ] H)) ∧
      Module.finrank ℂ (LinearMap.range
        ((T * (ℂ ∙ v).starProjection - (ℂ ∙ v).starProjection * T : H →L[ℂ] H) : H →ₗ[ℂ] H))
        ≤ 2 := by
  sorry

end OMA.S_mo_363909
