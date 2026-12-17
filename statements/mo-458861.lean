import Mathlib

/-!
# Smooth composition need not admit an iterated Gaussian chaos expansion

Source: https://mathoverflow.net/questions/458861

The question asks whether the Wiener chaos expansion can be iterated for a
smooth scalar function of a chaos expansion. With smoothness alone this is
not true: the composite need not be in the L² space to which the expansion
applies.

Take the single first-chaos vector `F(x) = x` on the standard Gaussian
probability space. It is the value at 1 of the isonormal family
`X(h)(x) = h * x` with one-dimensional real index. A smooth function of
this vector need not even have a finite expectation. This addresses the
existence of the iterated expansion under the stated hypotheses; it does not
give a coefficient algorithm under an additional square-integrability
hypothesis.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace OMA.S_mo_458861

theorem main :
    MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) ∧
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      ¬ Integrable (φ ∘ id) (gaussianReal 0 1) ∧
      ¬ MemLp (φ ∘ id) 2 (gaussianReal 0 1) := by
  sorry

end OMA.S_mo_458861
