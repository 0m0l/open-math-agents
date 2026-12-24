import Mathlib

/-!
Source: https://mathoverflow.net/questions/150004
Credit: @sturdy4days

A solution of the real diffusion equation is expressed by its continuous
martingale problem for compactly supported test functions. For globally
Lipschitz coefficients this characterizes the diffusion, including when the
volatility vanishes. We use the usual conditions on the stochastic basis:
the filtration is right-continuous and all null sets belong to time zero.
-/

namespace OMA.S_mo_150004

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- The generator of the SDE with drift `b` and volatility `σ`. -/
noncomputable def generator (b σ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x * deriv φ x + (σ x) ^ 2 / 2 * deriv (deriv φ) x

/-- A continuous solution, started at x₀, of the martingale problem for the SDE. -/
def IsDiffusion {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 m) (b σ : ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F X ∧ (∀ᵐ ω ∂μ, X 0 ω = x₀ ∧ Continuous (fun t => X t ω)) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      Martingale (fun t ω => φ (X t ω) - φ x₀ -
        ∫ s in (0 : ℝ)..(t : ℝ), generator b σ φ (X s.toNNReal ω)) F μ

/-- At each contact from below, the generator of the smooth test function
is nonpositive. -/
def IsViscositySupersolution (b σ v : ℝ → ℝ) : Prop :=
  LowerSemicontinuous v ∧ ∀ (x : ℝ) (φ : ℝ → ℝ), ContDiff ℝ 2 φ →
    φ x = v x → IsLocalMin (fun y => v y - φ y) x → generator b σ φ x ≤ 0

/-- The stopped processes are supermartingales for an increasing sequence
of stopping times tending to infinity almost surely. -/
def IsLocalSupermartingale {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 m) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime F (τ n)) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧
      ∀ t : ℝ≥0, ∃ n, (t : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, Supermartingale (stoppedProcess Y (τ n)) F μ

/-- Does a lower semicontinuous viscosity supersolution evaluated along the
one-dimensional diffusion give a local supermartingale? -/
theorem main : ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 m) [F.IsRightContinuous]
    (_hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (b σ v : ℝ → ℝ) (x₀ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (_hb : ∃ K, LipschitzWith K b) (_hσ : ∃ K, LipschitzWith K σ)
    (_hX : IsDiffusion μ F b σ x₀ X) (_hv : IsViscositySupersolution b σ v),
    IsLocalSupermartingale μ F (fun t ω => v (X t ω)) := by
  sorry

end OMA.S_mo_150004
