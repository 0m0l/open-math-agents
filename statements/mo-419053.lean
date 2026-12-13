import Mathlib

/-!
# Sobolev-type weighted estimate for the Fourier transform of a measure on the circle
Source: https://mathoverflow.net/questions/419053
The asker wants a proof of Vega's lemma: for f in L^2 of the unit sphere S^{d-1} and s > 1/2,
the weighted L^2 norm of the Fourier transform of f dσ with weight (1+|x|^2)^(-s) is bounded
by the L^2 norm of f. Here the lemma is stated and proved in the plane (d = 2), where the
sphere is the unit circle parametrized by the angle θ in (0, 2π], and `ext f` is the Fourier
transform (with the e^{-2π i x·ω} convention) of f dσ. The statement: for each s > 1/2 there is a
constant C with ∫ |ext f|^2 (1+|x|^2)^(-s) dx ≤ C ∫ |f|^2 dσ, for every measurable f
(both sides in [0, ∞]).
-/

namespace OMA.S_mo_419053

open MeasureTheory Set

/-- the point of the unit circle at angle `θ` -/
noncomputable def omega (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

/-- Fourier transform of `f dσ` where `σ` is arc length on the unit circle. -/
noncomputable def ext (f : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ θ in Ioc 0 (2 * Real.pi),
    f θ * Complex.exp (-(2 * Real.pi * Complex.I * ((inner ℝ x (omega θ) : ℝ) : ℂ)))

theorem main : ∀ s : ℝ, 1 / 2 < s → ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℂ, Measurable f →
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ext f x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-s))
      ≤ ENNReal.ofReal C * ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f θ‖ₑ ^ 2 := by
  sorry

end OMA.S_mo_419053
