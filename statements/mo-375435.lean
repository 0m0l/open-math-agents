import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First passage for a gradient diffusion

Source: https://mathoverflow.net/questions/375435
Credit: @yuanli19960805

Use a fixed starting point y and an upper target b. Reflecting the spatial
axis interchanges upper and lower targets. The potential V is in units of
s/2. The generator is (s/2)(u'' − V'u'), corresponding to drift −s V'/2
and variance rate s. We work in the stopped generator formulation, using
only Dynkin's identity on bounded intervals with a constant generator
value. This specifies the probabilistic input separately from the integral
calculation. No stopping identity at an unbounded spatial domain or
finiteness of a one-sided passage time is assumed.

In particular one can take V(z) = (θ(z−x₀)² + 2g(z))/s and b equal to
any minimizing point above y. The assumptions allow a nonconstant g,
including asymmetric coercive wells. The OU case below takes g zero,
and the asymptotic concerns a target tending to positive infinity.
-/

namespace OMA.S_mo_375435

open MeasureTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω]

/-- First visit on a continuous path, with value infinity if the level is missed. -/
def visit (X : Ω → ℝ → ℝ) (b : ℝ) (w : Ω) : ℝ≥0∞ :=
  sInf {r | ∃ t : ℝ, 0 ≤ t ∧ X w t = b ∧ r = ENNReal.ofReal t}

def mean (μ : Measure Ω) (X : Ω → ℝ → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, visit X b w ∂μ

def twoSided (μ : Measure Ω) (X : Ω → ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, min (visit X a w) (visit X b w) ∂μ

/-- Tests are specified by their first two derivatives, with Lu constant.
The coefficient p is the probability of leaving through the lower endpoint. -/
def StoppedLaw (μ : Measure Ω) (X : Ω → ℝ → ℝ) (s : ℝ) (V : ℝ → ℝ)
    (y : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ w, Continuous (X w) ∧ X w 0 = y) ∧
  (∀ b, Measurable (visit X b)) ∧
  ∀ a b, a < y → y < b →
    twoSided μ X a b ≠ ∞ ∧
    ∀ (u v : ℝ → ℝ) (c : ℝ), (∀ x, HasDerivAt u (v x) x) →
      (∀ x, HasDerivAt v (deriv V x * v x + 2/s * c) x) →
      let p := μ.real {w | visit X a w < visit X b w}
      p * u a + (1-p) * u b = u y + c * (twoSided μ X a b).toReal

def mass (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, exp (-V t)

def answer (s : ℝ) (V : ℝ → ℝ) (y b : ℝ) : ℝ :=
  ∫ t in y..b, exp (V t) * (2/s * mass V t)

def quadratic (θ s x₀ x : ℝ) := θ/s * (x-x₀)^2

/-- The exact integral and barrier bound apply in particular to a minimizing
target b of a perturbed quadratic potential. With r = b − x₀ the large-r
OU equivalent is √(πs/θ) exp(θr²/s)/(θr). -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ → ℝ)
    (s y : ℝ), 0 < s →
    (∀ (V : ℝ → ℝ) (b : ℝ), StoppedLaw μ X s V y → y < b →
      Differentiable ℝ V → (∃ m, ∀ t, m ≤ V t) →
      Integrable (fun t => exp (-V t)) →
      mean μ X b ≠ ∞ ∧ (mean μ X b).toReal = answer s V y b ∧
      ∀ M, (∀ t ∈ Icc y b, V t ≤ M) →
        (mean μ X b).toReal ≤ (b-y) * (exp M * (2/s * ∫ t, exp (-V t)))) ∧
    (∀ θ x₀, 0 < θ → StoppedLaw μ X s (quadratic θ s x₀) y →
      Tendsto (fun r => (mean μ X (x₀+r)).toReal / (exp ((θ/s)*r^2)/r))
        atTop (𝓝 (√(π/(θ/s))/θ))) := by
  sorry

end
end OMA.S_mo_375435
