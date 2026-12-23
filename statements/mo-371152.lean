import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Scalar Schwinger / Riesz integral representation `∫₀^∞ e^{-tλ} t^{-1/2} dt = √(π / λ)`

Source: https://mathoverflow.net/questions/371152 (question body, Riesz potential integral
formula `(-Δ)^{-1/2} = ∫₀^∞ e^{-tΔ} dt / √t` up to the normalization constant `√π`).
Credit: @yhay81

For every positive real scalar `λ > 0`, we evaluate the improper integral underlying the
Riesz potential representation:
`∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * λ) / Real.sqrt t = Real.sqrt (Real.pi / λ)`.

Not stated here: commutator estimates between the Riemannian gradient `∇` and the Riesz
potential `(-Δ)^{-1/2}` on tensors over a compact Riemannian manifold.
-/

namespace OMA.S_mo_371152

open MeasureTheory

theorem main :
    ∀ c : ℝ, 0 < c →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * c) / Real.sqrt t = Real.sqrt (Real.pi / c) := by
  sorry

end OMA.S_mo_371152
