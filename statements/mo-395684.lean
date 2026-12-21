import Mathlib

/-!
# A mean field SDE with hitting time

Source: https://mathoverflow.net/questions/395684
Credit: @Cameron-Lyons

Use the equivalent stopped Gaussian formulation of weak solutions (Remark 2).
The coefficient before killing is deterministic. Its stochastic integral has
independent Gaussian increments with variance clock A below, strictly increasing
onto the half-line since its speed lies in [σ²/4,σ²]. Hence its law is that of
B(A(t)) with B a standard Brownian motion independent of the initial value.
Conversely this time change realizes the same integral in law. Absorption is
automatic: no open excursion below zero can start, since there both coefficients
vanish. On any finite horizon a bounded Girsanov shift removes the pre-killing
drift. A nonnegative local martingale stays at zero after a hit (localize also
on the initial value). Stopping the free path therefore describes precisely
the weak solution laws. The path σ-algebra in the conclusion is cylindrical,
which determines every continuous process in law.
-/

namespace OMA.S_mo_395684

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- Continuous trajectories with their coordinate σ-algebra. -/
abbrev Trail := {w : ℝ≥0 → ℝ // Continuous w}

/-- Positive throughout the closed interval of Brownian times. -/
def Alive (d : ℝ≥0 → ℝ) (s : ℝ≥0) (z : ℝ × Trail) : Prop :=
  ∀ r ≤ s, 0 < z.1 + z.2.val r + d r

/-- The process stopped at its first contact with zero, in physical time. -/
def stopped (b : ℝ) (A : ℝ≥0 ≃o ℝ≥0) (z : ℝ × Trail) (t : ℝ≥0) : ℝ := by
  classical
  exact if Alive (fun r => b * (A.symm r : ℝ)) (A t) z then
    z.1 + z.2.val (A t) + b * (t : ℝ) else 0

/-- Squared diffusion coefficient before absorption, at surviving mass p. -/
def speed (b σ p : ℝ) : ℝ :=
  (σ / (1 + if 0 < b then p else 0)) ^ 2

/-- A law is consistent when the variance clock integrates the prescribed
squared volatility using the actual positive mass of the stopped law. -/
def IsWeakLaw (μ : Measure ℝ) (W : Measure Trail) (b σ : ℝ)
    (L : Measure (ℝ≥0 → ℝ)) : Prop :=
  IsProbabilityMeasure L ∧ ∃ A : ℝ≥0 ≃o ℝ≥0,
    L = (μ.prod W).map (stopped b A) ∧
    ∀ t : ℝ≥0, (A t : ℝ) =
      ∫ r in (0 : ℝ)..(t : ℝ), speed b σ (L.real {w | 0 < w r.toNNReal})

/-- For any independent initial law and standard Wiener input, there is
exactly one weak solution law, with the given initial marginal. -/
theorem main :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Ioi 0) = 1)
    (W : Measure Trail) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun t (w : Trail) => w.val t) W)
    (b σ : ℝ) (hσ : 0 < σ),
    ∃! L : Measure (ℝ≥0 → ℝ), IsWeakLaw μ W b σ L ∧ L.map (fun w => w 0) = μ := by
  sorry

end

end OMA.S_mo_395684
