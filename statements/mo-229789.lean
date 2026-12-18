import Mathlib

/-!
# Multiplier operators on anisotropic weighted L² spaces

Source: https://mathoverflow.net/questions/229789 (PatternWu, 2016-01-31; CC BY-SA).
Credit: @Toolbloxindex

The source asks, “Can we show that $\mathcal{M}: L^2_{\gamma_-,\gamma_+}(\mathbb{R})\to L^2_{\gamma_-,\gamma_+}(\mathbb{R})$ is a bounded invertible operator for any given $\gamma_\pm\in\mathbb{R}$?” The starting operator is the unweighted L² Fourier multiplier with a complex symbol that is bounded and analytic, with bounded analytic reciprocal, on some horizontal strip of positive half-width.

Conventions: The domain is the real line with Lebesgue measure, and functions have complex values and are identified almost everywhere. Mathlib's L² Fourier transform uses the phase convention with $2\pi$ in the exponential. Analyticity on the closed strip is Mathlib's complex analyticity at every point of the strip. The reciprocal is taken at nonzero symbol values. The weighted space uses Mathlib's Lp for the measure with density equal to the square of the relevant half-line weight. This gives local L² because the density is bounded below by a positive constant on compact sets. The value of the Heaviside function at zero has no effect on the space. The weighted operator is a continuous complex-linear equivalence agreeing with the original multiplier on the intersection of the two spaces.

Not stated here: The background assertion that the equal-exponent case is classical.
-/

namespace OMA.S_mo_229789

open MeasureTheory
open scoped ENNReal FourierTransform

/-- The unweighted space of complex-valued square-integrable functions on the real line. -/
noncomputable abbrev UnweightedL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The closed horizontal strip of the given half-width about the real axis. -/
def strip (k₀ : ℝ) : Set ℂ := {z | z.im ∈ Set.Icc (-k₀) k₀}

/-- Lebesgue measure with the squared half-line weights as its density. -/
noncomputable def weightedMeasure (γMinus γPlus : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal (Real.rpow (1 + x ^ (2 : ℕ)) (if x < 0 then γMinus else γPlus))

/-- The weighted L² space for exponents γMinus on the negative and γPlus on the positive half-line. -/
noncomputable abbrev WeightedL2 (γMinus γPlus : ℝ) := Lp ℂ 2 (weightedMeasure γMinus γPlus)

theorem main :
    ∀ (M : UnweightedL2 → UnweightedL2) (m : ℂ → ℂ),
      ((∀ u : UnweightedL2,
          (((𝓕 (M u) : UnweightedL2) : ℝ → ℂ) =ᵐ[volume]
            fun k => m (k : ℂ) * (𝓕 u : UnweightedL2) k)) →
        ((∃ k₀ : ℝ, 0 < k₀ ∧ AnalyticOnNhd ℂ m (strip k₀) ∧
          AnalyticOnNhd ℂ (fun z => (m z)⁻¹) (strip k₀) ∧
          ∃ C D : ℝ, ∀ z ∈ strip k₀, m z ≠ 0 ∧ ‖m z‖ ≤ C ∧ ‖(m z)⁻¹‖ ≤ D) →
          ∀ γMinus γPlus : ℝ,
            ∃ T : WeightedL2 γMinus γPlus ≃L[ℂ] WeightedL2 γMinus γPlus,
              ∀ (u : UnweightedL2) (v : WeightedL2 γMinus γPlus),
                (((u : ℝ → ℂ) =ᵐ[volume] (v : ℝ → ℂ)) →
                  ((M u : ℝ → ℂ) =ᵐ[volume] (T v : ℝ → ℂ))))) := by
  sorry

end OMA.S_mo_229789
