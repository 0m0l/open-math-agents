import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Source: https://mathoverflow.net/questions/374296

For the three rearrangement operators in the question, a sufficient kernel
condition is integrability when the output Orlicz function is dominated by a
rescaling of the input Orlicz function on the whole positive axis. For bounded
integrable kernels, the domination is required only in a neighborhood of zero.
This test uses boundedness of the Hardy operator in the input Orlicz space.
The input growth assumption follows from the superlinear growth of an
N-function at infinity.

A second test applies without a Hardy operator bound. It uses the input
Orlicz function's generalized inverse at reciprocal measure. A single
weighted function computed from the kernel and this inverse controls all
three operators.

All integrals use Lebesgue measure on the positive half-line. The profiles
are the nonnegative decreasing rearrangements of the kernel and input.
-/

namespace OMA.S_mo_374296

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The integral of a profile up to the given point. -/
def headIntegral (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 t, f s

/-- The Hardy average on the positive half-line. -/
def hardy (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  headIntegral f t / ENNReal.ofReal t

/-- The first rearrangement operator. -/
def firstHead (k f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  hardy (fun s => k s * headIntegral f s) t

/-- The second rearrangement operator. -/
def secondHead (k f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  hardy (fun s => f s * headIntegral k s) t

/-- The tail rearrangement operator. -/
def tail (k f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi t, k s * f s

/-- The Orlicz modular with Lebesgue measure on the positive half-line. -/
def modular (Φ : ℝ≥0∞ → ℝ≥0∞) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, Φ (f t)

/-- The Luxemburg gauge is the infimum of admissible positive finite scales. -/
def gauge (Φ : ℝ≥0∞ → ℝ≥0∞) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ a : {a : ℝ≥0∞ // a ≠ 0 ∧ a ≠ ⊤ ∧ modular Φ (fun t => a⁻¹ * f t) ≤ 1},
    a.val

/-- The common conclusion for the three operators, with a uniform constant. -/
def ThreeEstimates (Φ₁ Φ₂ : ℝ≥0∞ → ℝ≥0∞) (k : ℝ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
    ∀ f : ℝ → ℝ≥0∞, Measurable f → AntitoneOn f (Ioi 0) →
      gauge Φ₁ (firstHead k f) ≤ C * gauge Φ₂ f ∧
      gauge Φ₁ (secondHead k f) ≤ C * gauge Φ₂ f ∧
      gauge Φ₁ (tail k f) ≤ C * gauge Φ₂ f

/-- An integrable-kernel test, with a local comparison when the kernel is bounded. -/
def IntegrableCriterion : Prop :=
    ∀ (Φ₁ Φ₂ : ℝ≥0∞ → ℝ≥0∞) (k : ℝ → ℝ≥0∞)
      (B b δ D P : ℝ≥0∞),
      Measurable k → AntitoneOn k (Ioi 0) →
      (∫⁻ s in Ioi 0, k s) ≠ ⊤ →
      (∀ t > 0, k t ≤ B) →
      (δ = ⊤ ∨ B ≠ ⊤) →
      δ ≠ 0 → b ≠ ⊤ → D ≠ ⊤ → P ≠ 0 → P ≠ ⊤ →
      Monotone Φ₂ → Measurable Φ₂ →
      (∀ x, x ≤ D * (1 + Φ₂ x)) →
      (∀ x ≤ δ, Φ₁ x ≤ Φ₂ (b * x)) →
      (∀ g : ℝ → ℝ≥0∞, Measurable g → AntitoneOn g (Ioi 0) →
        modular Φ₂ g ≤ 1 → modular Φ₂ (fun t => P⁻¹ * hardy g t) ≤ 1) →
      ThreeEstimates Φ₁ Φ₂ k

/-- The generalized inverse of the input Orlicz function at reciprocal measure. -/
def unitEnvelope (Φ : ℝ≥0∞ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | Φ x * ENNReal.ofReal t ≤ 1}

/-- The weight computed from the kernel and the input Orlicz function alone. -/
def kernelWeight (Φ : ℝ≥0∞ → ℝ≥0∞) (k : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  headIntegral k t * hardy (unitEnvelope Φ) t + tail k (unitEnvelope Φ) t

/-- A kernel test for general Orlicz pairs using the generalized inverse weight. -/
def EnvelopeCriterion : Prop :=
  ∀ (Φ₁ Φ₂ : ℝ≥0∞ → ℝ≥0∞) (k : ℝ → ℝ≥0∞),
    Monotone Φ₁ → Monotone Φ₂ → Measurable k →
    (∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      modular Φ₁ (fun t => C⁻¹ * kernelWeight Φ₂ k t) ≤ 1) →
    ThreeEstimates Φ₁ Φ₂ k

/-- Two sufficient kernel conditions for the three Orlicz gauge estimates. -/
theorem main : IntegrableCriterion ∧ EnvelopeCriterion := by
  sorry

end
end OMA.S_mo_374296
