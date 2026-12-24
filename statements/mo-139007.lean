import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A sharp Hardy principle for the free biharmonic Schrödinger equation

Source: https://mathoverflow.net/questions/139007
Question by Tomas.
Credit: @Cameron-Lyons

The question asks whether sufficiently fast decay at two times forces
uniqueness for i ∂ₜu = (−Δ)²u on ℝⁿ. It leaves the rate open, suggesting
the exponent 4/3 in the phase. We give a sharp threshold for a common
pointwise rate exp(−a |x|^(4/3)) at both times, allowing different constants.

We use the free evolution in Fourier variables, with Mathlib's 2π convention.
The endpoint bounds put both data in L¹ ∩ L², so the multiplier identity is
equivalent to the usual L² evolution. Vanishing of the initial datum is
equivalent to vanishing of the whole solution. The reverse implication
also asks for sharpness at equality.
-/

namespace OMA.S_mo_139007

open MeasureTheory
open scoped FourierTransform

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Pointwise decay up to a null set. -/
def Decay {n : ℕ} (a : ℝ) (f : Space n → ℂ) : Prop :=
  AEStronglyMeasurable f volume ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᵐ x ∂volume, ‖f x‖ ≤ C * Real.exp (-a * ‖x‖ ^ (4/3 : ℝ))

/-- The two time slices are related by the free propagator. -/
def Evolves {n : ℕ} (t : ℝ) (f g : Space n → ℂ) : Prop :=
  ∀ ξ : Space n, 𝓕 g ξ =
    Complex.exp (-Complex.I * (t : ℂ) * ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ)^4) * 𝓕 f ξ

theorem main :
    ∀ n : ℕ, 0 < n → ∀ t a : ℝ, 0 < t → 0 < a →
      ((∀ f g : Space n → ℂ, Decay a f → Decay a g → Evolves t f g →
          f =ᵐ[volume] 0 ∧ g =ᵐ[volume] 0) ↔
        27 < 1024 * (1 + Real.sqrt 2)^2 * t * a^3) := by
  sorry

end OMA.S_mo_139007
