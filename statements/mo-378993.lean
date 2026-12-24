import Mathlib

/-!
The horizontal Fourier transform in the upper-half-plane Dirichlet problem
is a tempered distribution. The mode proportional to height is supported
at frequency zero. With the stated gradient bound every harmonic solution
with continuous zero boundary trace vanishes.
Source: https://mathoverflow.net/questions/378993
Credit: @dzako. Question by Math604.
-/

namespace OMA.S_mo_378993

open InnerProductSpace MeasureTheory FourierTransform SchwartzMap TemperedDistribution
open scoped FourierTransform SchwartzMap TemperedDistribution

theorem main :
    (∀ c y : ℝ, 𝓕 (((c*y : ℝ) : ℂ) • (volume : Measure ℝ).toTemperedDistribution) =
      ((c*y : ℝ) : ℂ) • delta (0 : ℝ)) ∧
    (∀ (c : ℝ) (g : 𝓢(ℝ, ℂ)),
      let a := fun y : ℝ ↦ (((c*y : ℝ) : ℂ) • delta (0 : ℝ)) g
      a 0 = 0 ∧ (∀ y, HasDerivAt a ((c : ℂ) * g 0) y) ∧
      (∀ y, deriv (deriv a) y = 0) ∧ (g 0 = 0 → ∀ y, a y = 0)) ∧
    (∀ (u : ℂ → ℝ) (α C : ℝ), 0 < α → α < 1 → 0 ≤ C →
      HarmonicOnNhd u {z | 0 < z.im} → ContinuousOn u {z | 0 ≤ z.im} →
      (∀ a : ℝ, u (a : ℂ) = 0) →
      (∀ z : ℂ, 0 < z.im → ‖fderiv ℝ u z‖ ≤ C * z.im ^ (-α)) →
      ∀ z : ℂ, 0 ≤ z.im → u z = 0) := by
  sorry

end OMA.S_mo_378993
