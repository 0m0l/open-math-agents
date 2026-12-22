import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Branch cuts, inverse Fourier transform and large time asymptotics

Source: https://mathoverflow.net/questions/415502 (MathOverflow question 415502)
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

The Fourier sign is positive, with angular frequency and no factor of 2π.
For the causal gamma kernels below, the power in the time tail is ν = 1 − r.
Already r = 2 gives a double pole at −i a and a nonzero value of ν.

The examples distinguish two kinds of information. Two continuous integrable
signals have transforms whose meromorphic continuations differ by an entire
function, while their time tails behave differently. A third integrable signal
agrees almost everywhere with the first. Their transforms agree at every real
frequency, although only the first has the asserted pointwise tail.

The recovery statements assume a leading positive-time asymptotic for the
chosen representative. They retain the complex amplitude. When a > 0, absolute
exponential integrability determines a as a threshold, and the boundary limits
of consecutive transform derivatives recover ν and C. The bilateral Laplace
coordinate b corresponds to Fourier frequency −i b. The transform is holomorphic
in its open strip and has no holomorphic continuation through its right endpoint.

For an arbitrary real rate, a fixed smooth time window yields the parameters
from the real-frequency spectrum. Its positive, explicitly specified tilt factor
preserves the phase of C. For continuous integrable signals, a shrinking sequence
of windows gives a necessary and sufficient test for the precise error term.
The inner window limit is taken at each time before imposing the large-time bound.
-/

namespace OMA.S_mo_415502

open Filter MeasureTheory Set
open scoped Topology FourierTransform

noncomputable section

/-- Fourier transform of a real signal with the sign used in the question. -/
def fourierLaplace (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (h t : ℂ) * Complex.exp (Complex.I * z * (t : ℂ))

/-- The bilateral transform in the Laplace coordinate z, so z = iω for Fourier frequency ω. -/
def bilateral (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (z * (t : ℂ)) * f t

/-- A causal gamma kernel. -/
def gammaKernel (r a : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun t : ℝ => t ^ (r - 1) * Real.exp (-a * t))

/-- Divide out the proposed exponential and power in the positive-time tail. -/
def normalized (f : ℝ → ℂ) (a ν t : ℝ) : ℂ :=
  f t / ((Real.exp (-a * t) * t ^ (-ν) : ℝ) : ℂ)

/-- The source's multiplicative remainder 1 + O(t^(-μ)), for some μ > 0.
At C = 0 the bound requires eventual vanishing, just as the multiplicative formula does. -/
def HasSourceTail (f : ℝ → ℂ) (a ν : ℝ) (C : ℂ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in atTop,
    ‖normalized f a ν t - C‖ ≤ ‖C‖ * K * t ^ (-μ)

/-- The leading asymptotic, with no prescribed error rate. -/
def HasLeadingTail (f : ℝ → ℂ) (a ν : ℝ) (C : ℂ) : Prop :=
  Tendsto (normalized f a ν) atTop (𝓝 C)


/-- The real-frequency transform, with the angular-frequency convention of the source. -/
def frequency (f : ℝ → ℂ) (ω : ℝ) : ℂ := bilateral f (Complex.I * (ω : ℂ))

/-- Windowed observation computed from the real-frequency data F alone. The test uses
Mathlib's inverse Fourier transform, whose frequency variable is in cycles per unit time. -/
def observe (F : ℝ → ℂ) (φ : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ ξ : ℝ, F (-2 * Real.pi * ξ) * (𝓕⁻ (fun x : ℝ => (φ (x-t) : ℂ))) ξ

/-- A fixed smooth, nonnegative unit-mass window supported in [0,1]. -/
def unitBump : ContDiffBump (1 / 2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
def unitWindow : ℝ → ℝ := unitBump.normed volume
def tilt (a : ℝ) : ℝ := ∫ u : ℝ in Icc 0 1, unitWindow u * Real.exp (-a*u)

/-- Smooth approximate identity for testing continuous representatives. -/
def shrinkingBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- A condition on F alone, with the same relative error order as the source. The
window width may tend to zero separately at each t and each positive tolerance ε. -/
def HasFrequencyTail (F : ℝ → ℂ) (a ν : ℝ) (C : ℂ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in atTop,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ‖normalized (observe F ((shrinkingBump n).normed volume)) a ν t - C‖ ≤
        ‖C‖ * K * t ^ (-μ) + ε

theorem main :
    (∀ (r a : ℝ), 0 < r → 0 < a → Integrable (gammaKernel r a) ∧
      ∀ ω : ℝ, fourierLaplace (gammaKernel r a) ω =
        (Real.Gamma r : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ)) ^ (-(r : ℂ))) ∧
    (∃ f g q : ℝ → ℝ, ∃ H : ℂ → ℂ,
      Continuous f ∧ Continuous g ∧ Integrable f ∧ Integrable g ∧ Integrable q ∧
      (q =ᵐ[volume] f) ∧ Differentiable ℂ H ∧
      (∀ t : ℝ, 0 < t → f t = t * Real.exp (-t)) ∧
      (∀ ω : ℝ, fourierLaplace f ω = (((1 : ℂ) - Complex.I * ω) ^ 2)⁻¹ ∧
        fourierLaplace g ω = fourierLaplace f ω + H ω ∧
        fourierLaplace q ω = fourierLaplace f ω) ∧
      (∀ u ∈ ({g, q} : Set (ℝ → ℝ)), ¬ ∃ (a ν : ℝ) (C : ℂ), C ≠ 0 ∧
        HasLeadingTail (fun t => (u t : ℂ)) a ν C)) ∧
    (∀ (f : ℝ → ℂ) (a ν : ℝ) (C : ℂ), HasSourceTail f a ν C → HasLeadingTail f a ν C) ∧
    (∀ (f : ℝ → ℂ) (a ν : ℝ) (C : ℂ), C ≠ 0 → HasLeadingTail f a ν C →
      Tendsto (fun t : ℝ => -Real.log ‖f t‖ / t) atTop (𝓝 a) ∧
      Tendsto (fun t : ℝ => -(Real.log ‖f t‖ + a * t) / Real.log t) atTop (𝓝 ν) ∧
      Tendsto (normalized f a ν) atTop (𝓝 C)) ∧
    (∀ (f : ℝ → ℂ), Integrable f → Measurable f → ∀ (a ν : ℝ), 0 < a →
      ∀ C : ℂ, C ≠ 0 → HasLeadingTail f a ν C →
      AnalyticOnNhd ℂ (bilateral f) (Complex.re ⁻¹' Ioo 0 a) ∧
      (∀ U : Set ℂ, IsOpen U → (a : ℂ) ∈ U → ∀ G : ℂ → ℂ, AnalyticAt ℂ G (a : ℂ) →
        ¬ EqOn G (bilateral f) (U ∩ Complex.re ⁻¹' Ioo 0 a)) ∧
      (∀ b : ℝ, 0 < b → b ≠ a → (Integrable (fun t : ℝ => Real.exp (b*t) • f t) ↔ b < a)) ∧
      ∀ k : ℕ, ν < (k : ℝ) + 1 →
        Tendsto (fun s : ℝ => s ^ ((k : ℝ) + 1 - ν) • iteratedDeriv k (bilateral f) ((a-s : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (Real.Gamma ((k : ℝ) + 1 - ν) • C)) ∧
        Tendsto (fun s : ℝ => (s : ℂ) * iteratedDeriv (k + 1) (bilateral f) ((a-s : ℝ) : ℂ) /
          iteratedDeriv k (bilateral f) ((a-s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (((k : ℝ) + 1 - ν : ℝ) : ℂ))) ∧
    (∀ (f : ℝ → ℂ), Continuous f → Integrable f → ∀ (a ν : ℝ) (C : ℂ),
      HasSourceTail f a ν C ↔ HasFrequencyTail (frequency f) a ν C) ∧
    (∀ (f : ℝ → ℂ), Integrable f → Measurable f → ∀ (a ν : ℝ) (C : ℂ), C ≠ 0 →
      HasLeadingTail f a ν C → 0 < tilt a ∧
        HasLeadingTail (observe (frequency f) unitWindow) a ν ((tilt a : ℂ) * C) ∧
        Tendsto (fun t : ℝ => -Real.log ‖observe (frequency f) unitWindow t‖ / t) atTop (𝓝 a) ∧
        Tendsto (fun t : ℝ => -(Real.log ‖observe (frequency f) unitWindow t‖ + a*t) / Real.log t)
          atTop (𝓝 ν)) := by
  sorry

end

end OMA.S_mo_415502
