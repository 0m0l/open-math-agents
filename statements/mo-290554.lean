import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
MathOverflow 290554: Poincare constant on non-convex domain.
https://mathoverflow.net/questions/290554

For any bounded subset `Ω ⊆ ℝ^{n+1}` (in particular, any bounded non-convex domain in `ℝ³`),
there exists a positive Poincare constant `C > 0` such that for every `C¹` function `u`
with support `tsupport u ⊆ Ω` (the dense test-function space `C¹_c(Ω)` of `W₀^{1,2}(Ω)`),
  `∫_{Ω} (u x)^2 dx ≤ C^2 * ∫_{Ω} ‖Du(x)‖^2 dx`.
-/

namespace OMA.S_mo_290554

open MeasureTheory

/-- Classical L² Poincare inequality on any bounded (not necessarily convex) subset
`Ω ⊆ ℝ^{n+1}`: there exists a constant `C > 0` depending only on `Ω` such that
`∫ x in Ω, (u x) ^ 2 ≤ C ^ 2 * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2` for every `C¹` function
`u` with `tsupport u ⊆ Ω`. -/
theorem main :
    ∀ {n : ℕ} (Ω : Set (Fin (n + 1) → ℝ)), Bornology.IsBounded Ω →
      ∃ C : ℝ, 0 < C ∧
        ∀ (u : (Fin (n + 1) → ℝ) → ℝ),
          ContDiff ℝ 1 u → tsupport u ⊆ Ω →
          ∫ x in Ω, (u x) ^ 2 ≤ C ^ 2 * ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 := by
  sorry

end OMA.S_mo_290554
