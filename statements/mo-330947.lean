import Mathlib

/-!
# Harmonic maps with positive Jacobian

Source: https://mathoverflow.net/questions/330947 (Asaf Shachar)
Credit: @MattGaiser

The dimension n is retained, and E ranges over real inner-product spaces of dimension n.
Every such space is linearly isometric to the standard Euclidean n-space, and the
hypotheses and conclusion are invariant under this coordinate change. Functions are
represented on the ambient space. The input is smooth on the closed unit ball;
approximants are differentiable there. Both are real analytic and harmonic on the
interior. Derivatives within the closed ball represent derivatives up to its boundary.
Finite energy and the integral define W¹,² convergence for these maps: in finite dimension the derivative operator norm used below
is equivalent to the usual Hilbert-Schmidt norm. The approximating sequence has its
own natural-number index, independent of the dimension.
-/

namespace OMA.S_mo_330947
open MeasureTheory Filter Metric
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def ballClosed : Set E := Metric.closedBall 0 1
def ballOpen : Set E := Metric.ball 0 1

noncomputable def jacobian (f : E → E) (x : E) : ℝ :=
  (fderivWithin ℝ f ballClosed x).toLinearMap.det

def admissible (f : E → E) : Prop :=
  DifferentiableOn ℝ f ballClosed ∧
  AnalyticOnNhd ℝ f ballOpen ∧
  InnerProductSpace.HarmonicOnNhd f ballOpen

noncomputable def valueError (f g : E → E) (x : E) : ℝ := ‖f x - g x‖ ^ 2
noncomputable def derivativeError (f g : E → E) (x : E) : ℝ :=
  ‖fderivWithin ℝ f ballClosed x - fderivWithin ℝ g ballClosed x‖ ^ 2
def finiteEnergy (f g : E → E) : Prop :=
  IntegrableOn (valueError f g) ballOpen ∧ IntegrableOn (derivativeError f g) ballOpen

noncomputable def distanceSq (f g : E → E) : ℝ :=
  ∫ x : E in ballOpen, valueError f g x + derivativeError f g x

theorem main : ∀ (n : ℕ), 2 ≤ n →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], Module.finrank ℝ E = n → ∀ f : E → E,
    ContDiffOn ℝ ∞ f ballClosed → admissible f →
    (∀ᵐ x ∂(volume.restrict ballClosed), 0 < jacobian f x) →
    ∃ approx : ℕ → E → E,
      (∀ k, admissible (approx k) ∧ finiteEnergy (approx k) f ∧ ∀ x ∈ ballClosed, 0 < jacobian (approx k) x) ∧
      Tendsto (fun k => distanceSq (approx k) f) atTop (𝓝 0) := by
  sorry
end OMA.S_mo_330947
