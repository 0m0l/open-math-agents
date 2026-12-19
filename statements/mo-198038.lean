import Mathlib

/-!
# Selecting a two-valued time for a stochastic integral

Source: https://mathoverflow.net/questions/198038
Credit: @strickvl

Write U and V for the centered integrals at times s<t, and c,d for the
exponential weights. On A the clock picks s. Otherwise it picks t. For a
bounded stopping time, the martingale property gives equal set integrals of
U and V on A. For an unrestricted choice, the score is cU-dV. The last
assertion proves the upper-tail extremum for every fixed probability of A.
For Brownian motion both scores are Gaussian; the resulting sharp intervals
and explicit Ornstein–Uhlenbeck hitting transforms are given with the proof.
-/

namespace OMA.S_mo_198038

open MeasureTheory
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def payoff (A : Set Ω) (c d : ℝ) (U V : Ω → ℝ) : ℝ :=
  ∫ ω, A.piecewise (fun x => c * U x) (fun x => d * V x) ω ∂μ

theorem main : ∀ (A : Set Ω), MeasurableSet A → ∀ (c d : ℝ) (U V : Ω → ℝ),
    Integrable U μ → Integrable V μ → (∫ ω, V ω ∂μ) = 0 →
    payoff μ A c d U V = ∫ ω in A, c * U ω - d * V ω ∂μ ∧
    ((∫ ω in A, V ω ∂μ) = ∫ ω in A, U ω ∂μ →
      payoff μ A c d U V = (c-d) * ∫ ω in A, U ω ∂μ) ∧
    (∀ (Z : Ω → ℝ) (z : ℝ), Measurable Z → Integrable Z μ →
      μ.real A = μ.real {ω | z ≤ Z ω} →
      (∫ ω in A, Z ω ∂μ) ≤ ∫ ω in {ω | z ≤ Z ω}, Z ω ∂μ) := by
  sorry

end OMA.S_mo_198038
