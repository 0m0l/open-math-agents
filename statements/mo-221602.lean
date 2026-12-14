import Mathlib

/-! Source: https://mathoverflow.net/questions/221602 -/

namespace OMA.S_mo_221602

open MeasureTheory Set
open scoped FourierTransform

/-- The symmetric frequency window corresponding to the cutoff in angular frequency. -/
noncomputable def band (T : ℝ) : Set ℝ :=
  Ioc (-(T / (2 * Real.pi))) (T / (2 * Real.pi))

/-- The error of the truncated Fourier inversion at zero is bounded by the tail of the absolute Fourier integral. -/
theorem main : ∀ (f : ℝ → ℂ), Continuous f → Integrable f → Integrable (𝓕 f) →
    ∀ (T : ℝ), 0 ≤ T →
      ‖f 0 - (1 / (Real.pi : ℂ)) *
          (∫ x : ℝ, f x * ((Real.sin (T * x) / x : ℝ) : ℂ))‖ ≤
        ∫ w in (band T)ᶜ, ‖𝓕 f w‖ := by sorry

end OMA.S_mo_221602
