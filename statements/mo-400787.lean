import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth invariant densities for a diffusion

MathOverflow question https://mathoverflow.net/questions/400787

Under the local Hörmander condition the invariant measure has a smooth
density. Write the generator in Stratonovich form L = V_0 + sum_j V_j^2 / 2.
Apply the Dynkin identity to a stationary process and a smooth compactly
supported test. Stationarity gives integral L phi dμ = 0, which means
L*μ = 0 in distributions. Compact support bounds both L phi and the
stochastic integral coefficient under local smoothness of the SDE
coefficients.

The adjoint has the same second-order vector fields and drift
-V_0 + sum_j (div V_j) V_j, together with a smooth zero-order term.
Replacing the drift by its negative plus smooth multiples of the noise
fields leaves the smooth Lie module and hence the pointwise span
unchanged. Local Hörmander regularity for L* now makes the distribution
μ smooth. The input is Hörmander's sum-of-squares theorem (Theorem 1.1,
https://doi.org/10.1007/BF02392081). The formal proof checks the
stationary test-function identity and application of distributional
regularity stated on the annihilator of L.

The invariant kernel identity gives the raw mixture F(y) = integral
p(x,y) μ(dx). Tonelli shows this is an actual density and is finite
almost everywhere. When the rows are lower semicontinuous, Fatou shows
that F is lower semicontinuous. A continuous density version g then
satisfies F(y) ≤ g(y) everywhere, since a strict reverse inequality
would persist on a nonempty open set of positive Lebesgue measure.
Thus under the assumed smooth rows the raw mixture is finite everywhere
and has a smooth version.

Smooth rows alone do not justify averaging derivatives. The checked
example mixes centered normals with weights 2^(-n-1) and standard
deviations 4^(-n). The value at zero is infinite. Every finite bound
is exceeded by a single continuous summand on some open neighborhood
of zero, so this probability measure has no continuous density version.

The same obstruction occurs for jointly smooth transition densities of
discrete-step Markov kernels. Take a positive smooth density q and smooth
cutoffs chi_n supported in separate intervals going to infinity, with
values in [0,1/2]. Put w_n = integral chi_n q and W = sum_n w_n. Take
smooth probability bumps b_n supported near zero, where every cutoff
vanishes, with widths narrow enough that w_n b_n(0)>n. The kernel density
(1-sum_n chi_n(x)) q(y) + sum_n chi_n(x) b_n(y) is locally a finite sum.
Its unique invariant density is (q+sum_n w_n b_n)/(1+W), obtained by
integrating against each cutoff. The Gaussian mixture checks the same
failure of continuous density versions by a direct single-summand
neighborhood argument.
-/

namespace OMA.S_mo_400787

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal ContDiff Distributions

def mixtureDensity {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (p : E × E → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  ∫⁻ x, p (x, y) ∂μ

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev SmoothTest (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  TestFunction (⊤ : Opens E) ℝ (⊤ : ℕ∞)

variable [MeasurableSpace E] [BorelSpace E]

def measurePairing (μ : Measure E) : SmoothTest E →L[ℝ] ℝ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) μ (fun _ => (1 : ℝ))

end

def mixtureWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

def mixtureScale (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n

def mixtureVariance (n : ℕ) : ℝ≥0 := Real.toNNReal (mixtureScale n ^ 2)

def narrowGaussian (n : ℕ) : ℝ → ℝ := gaussianPDFReal 0 (mixtureVariance n)

def narrowMixDensity (y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (mixtureWeight n * narrowGaussian n y)

def narrowMixture : Measure ℝ := volume.withDensity narrowMixDensity

theorem main :
    (∀ (X : Type*) [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [SFinite ν]
      (K : Kernel X X) (p : X × X → ℝ≥0∞), Measurable p →
      (∀ x, K x = ν.withDensity (fun y => p (x, y))) →
      (K ∘ₘ μ) = μ →
      μ = ν.withDensity (mixtureDensity μ p) ∧
        ∀ᵐ y ∂ν, mixtureDensity μ p y < (⊤ : ℝ≥0∞)) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure E) [IsFiniteMeasure μ]
      (X : ℝ × Ω → E), Measurable X →
      (∀ t : ℝ, 0 ≤ t → P.map (fun w => X (t, w)) = μ) →
      ∀ L : SmoothTest E →L[ℝ] SmoothTest E,
      (∀ f : SmoothTest E,
        (∫ w, f (X (1, w)) ∂P) - (∫ w, f (X (0, w)) ∂P) =
          ∫ t in Ioc (0 : ℝ) 1, ∫ w, L f (X (t, w)) ∂P) →
      (measurePairing μ).comp L = 0) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (μ ν : Measure E)
      [IsFiniteMeasure μ] [SFinite ν] [IsLocallyFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
      (X : ℝ × Ω → E), Measurable X →
      (∀ t : ℝ, 0 ≤ t → P.map (fun w => X (t, w)) = μ) →
      ∀ (K : Kernel E E) (p : E × E → ℝ≥0∞), Measurable p →
      (∀ x, K x = ν.withDensity (fun y => p (x, y))) → (K ∘ₘ μ) = μ →
      (∀ x, LowerSemicontinuous (fun y => p (x, y))) →
      ∀ L : SmoothTest E →L[ℝ] SmoothTest E,
      (∀ f : SmoothTest E,
        (∫ w, f (X (1, w)) ∂P) - (∫ w, f (X (0, w)) ∂P) =
          ∫ t in Ioc (0 : ℝ) 1, ∫ w, L f (X (t, w)) ∂P) →
      (∀ T : SmoothTest E →L[ℝ] ℝ, T.comp L = 0 →
        ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ φ : SmoothTest E, T φ = ∫ x, φ x * g x ∂ν) →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧
        μ = ν.withDensity (fun x => ENNReal.ofReal (g x)) ∧
        ∀ y, mixtureDensity μ p y ≤ ENNReal.ofReal (g y)) ∧
    (∀ n : ℕ, ContDiff ℝ ∞ (narrowGaussian n)) ∧
    narrowMixture univ = 1 ∧ narrowMixDensity 0 = (⊤ : ℝ≥0∞) ∧
    (¬ ∃ g : ℝ → ℝ, Continuous g ∧ narrowMixture = volume.withDensity (fun y => ENNReal.ofReal (g y))) := by
  sorry

end

end OMA.S_mo_400787
