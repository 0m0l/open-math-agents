import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cusp comparison for complete pinched conformal germs

Source: https://mathoverflow.net/questions/187548
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

A complete conformal germ with negatively pinched Gaussian curvature is
bi-Lipschitz to the hyperbolic cusp near the puncture. This uses only
completeness at the puncture and the curvature bounds on the same
neighborhood. Metric tensors are represented as `exp (2 * u) |dz|²`.
-/

namespace OMA.S_mo_187548

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

def puncturedDisk (R : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < R}

def conformalPathLength (u : ℂ → ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ in 0..1, Real.exp (u (γ t)) * ‖deriv γ t‖

def conformalDistance (R : ℝ) (u : ℂ → ℝ) (z w : ℂ) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → ℂ) (_ : ContDiff ℝ 1 γ ∧ γ 0 = z ∧ γ 1 = w ∧
      MapsTo γ (Icc 0 1) (puncturedDisk R)), ENNReal.ofReal (conformalPathLength u γ)

def CompleteAtPuncture (R : ℝ) (u : ℂ → ℝ) : Prop :=
  ∃ w ∈ puncturedDisk R, ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧
    ∀ z ∈ puncturedDisk δ, ENNReal.ofReal M ≤ conformalDistance R u z w

def conformalCurvature (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  -Real.exp (-2 * u z) *
    (iteratedDeriv 2 (fun t : ℝ => u (z + (t : ℂ))) 0 +
      iteratedDeriv 2 (fun t : ℝ => u (z + Complex.I * (t : ℂ))) 0)

theorem main :
    ∀ (R : ℝ), 0 < R → ∀ u : ℂ → ℝ,
      ContDiffOn ℝ ∞ u (puncturedDisk R) → CompleteAtPuncture R u →
      (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ z ∈ puncturedDisk R,
        -b ^ 2 ≤ conformalCurvature u z ∧ conformalCurvature u z ≤ -a ^ 2) →
      ∃ δ c C : ℝ, 0 < δ ∧ δ < R ∧ 0 < c ∧ 0 < C ∧
        ∀ z ∈ puncturedDisk δ,
          c ≤ Real.exp (u z) * ‖z‖ * Real.log (R / ‖z‖) ∧
          Real.exp (u z) * ‖z‖ * Real.log (R / ‖z‖) ≤ C := by
  sorry

end

end OMA.S_mo_187548
