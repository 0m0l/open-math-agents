import Mathlib

/-!
# A change of variables for a stochastic transport equation

Source: https://mathoverflow.net/questions/168435

The question asks for the equation satisfied by `v(t,x) = y(t+x²,x)` when `y` solves
`dy + ∂ₓy dt + y dB_t = 0` and `B` is a standard real Brownian motion. We read the
transport term with its implicit `dt` and use the Itô convention.

On the full domain `t+x² ≥ 0`, the transformed equation is transport along
`(1-2x)∂ₜ + ∂ₓ` with multiplicative Itô noise driven by `W(t,x) = B(t+x²)`.
Precisely, on the characteristic from `(t,x)`, set
`V_r = v(t+r-2xr-r²,x+r)` and `s = t+x²`. The equation is
`V_h - V_0 + ∫₀ʰ V_r dB_{s+r} = 0` for every `h ≥ 0`.
The clock along this characteristic is `s+r`, even at `x = 1/2`.

We use the characteristic formulation of stochastic transport. In the original
coordinates the curves are `(s+r,x+r)`. On each curve the solution process is
adapted to the filtration at time `s+r` and has almost surely continuous paths.
The integral equation means that its dyadic left-point residuals converge to zero
in probability. For a continuous adapted integrand these sums give the Itô
integral. No initial condition is fixed by the question. The theorem gives
equivalence of the two equations, and in particular answers the forward question.
-/

namespace OMA.S_mo_168435

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- The pullback by the map `(t,x) ↦ (t+x²,x)`. Its values outside `t+x² ≥ 0`
are unused. -/
def shear {Ω : Type} (y : ℝ≥0 → ℝ → Ω → ℝ) (t x : ℝ) : Ω → ℝ :=
  y (t + x ^ 2).toNNReal x

/-- Time coordinate after following the transformed transport field for time `r`. -/
def flowTime (t x r : ℝ) : ℝ := t + r - 2 * x * r - r ^ 2

/-- The Itô equation `dX_r + X_r dB_{s+r} = 0` along a characteristic. -/
def SolvesCharacteristic {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ r, @Measurable Ω ℝ (F (s + r)) _ (X r)) ∧
  (∀ᵐ ω ∂P, Continuous fun r => X r ω) ∧
  ∀ h : ℝ≥0,
    TendstoInMeasure P (fun (n : ℕ) ω =>
      X h ω - X 0 ω +
        ∑ k ∈ Finset.range (2 ^ n),
          let a := h * (k : ℝ≥0) / 2 ^ n
          let b := h * ((k : ℝ≥0) + 1) / 2 ^ n
          X a ω * (B (s + b) ω - B (s + a) ω)) atTop (fun _ => (0 : ℝ))

/-- Transport at speed one in the original coordinates. -/
def SolvesTransport {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) (y : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  ∀ (s : ℝ≥0) (x : ℝ), SolvesCharacteristic P F B s (fun r => y (s + r) (x + r))

/-- Transport along `(1-2x)∂ₜ + ∂ₓ` with the sheared Brownian clock. -/
def SolvesShearedTransport {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ t x : ℝ, 0 ≤ t + x ^ 2 →
    SolvesCharacteristic P F B (t + x ^ 2).toNNReal
      (fun r => v (flowTime t x r) (x + r))

theorem main :
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → Adapted F B →
      (∀ s t : ℝ≥0, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P) →
      ∀ y : ℝ≥0 → ℝ → Ω → ℝ,
        SolvesTransport P F B y ↔ SolvesShearedTransport P F B (shear y) := by
  sorry

end OMA.S_mo_168435
