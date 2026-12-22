import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Tactic

/-!
# The directional homogeneous Sobolev completion

Source: https://mathoverflow.net/questions/458104

We identify the completion of complex Schwartz functions for the norm of
the derivative along a nonzero vector with the concrete Fourier-side weighted
L² space. The Fourier convention used here has a factor of 2π in the symbol.
The theorem gives a dense linear realization preserving precisely the
directional-derivative norm.
-/

open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv ENNReal
namespace OMA.S_mo_458104

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable section

def symbol (v x : E) : ℂ := (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x v : ℂ)

def weight (v x : E) : ℝ≥0∞ := ‖symbol v x‖ₑ ^ (2 : ℕ)

def freqMeasure (v : E) : Measure E := volume.withDensity (weight v)

theorem main : ∀ (v : E), v ≠ 0 →
    ∃ T : 𝓢(E,ℂ) →ₗ[ℂ] Lp ℂ 2 (freqMeasure v),
      DenseRange T ∧
      ∀ f, T f =ᵐ[freqMeasure v] ((𝓕 f : 𝓢(E,ℂ)) : E → ℂ) ∧
        ‖T f‖ₑ = eLpNorm ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) 2 volume := by
  sorry

end
end OMA.S_mo_458104
