import Mathlib

/-!
# Every projective involution of `ℙ³` has a fixed point on the Fermat quartic

Source: https://mathoverflow.net/questions/322561, the only comment on the question. The question
asks for an explicit Enriques involution (a fixed-point-free involution) of the complex Fermat
quartic surface `X = {x⁴ + y⁴ + z⁴ + w⁴ = 0} ⊂ ℙ³`. The comment remarks that an involution of
`ℙ³` has fixed points on `X`, so that "one cannot hope to get an Enriques involution by the
restriction of a biregular involution of the ambient space". That consequence is stated here.

Conventions: a biregular automorphism of `ℙ³(ℂ)` is given by an invertible `4 × 4` complex
matrix `A` up to a scalar, and it is an involution exactly when `A * A = c • 1` for some
`c ≠ 0`. A point of `ℙ³` is a nonzero vector `v : Fin 4 → ℂ` up to a scalar; it lies on `X` when
`∑ i, v i ^ 4 = 0`, and it is fixed by `A` when `A.mulVec v = μ • v` for some `μ : ℂ`.

Credit: @yhay81

Not stated here: the question itself (an explicit Enriques involution of `X`, or one coming from
a birational involution of `ℙ³`), and the comment's finer description of the fixed locus (two
lines, generically eight fixed points on `X`).
-/

namespace OMA.S_mo_322561

/-- Every involution of `ℙ³` given by a matrix `A` with `A * A = c • 1`, `c ≠ 0`, fixes a point
of the Fermat quartic surface. -/
theorem main :
    ∀ (A : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ), c ≠ 0 → A * A = c • 1 →
      ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ ∑ i, v i ^ 4 = 0 ∧ ∃ μ : ℂ, A.mulVec v = μ • v := by
  sorry

end OMA.S_mo_322561
