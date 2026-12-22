import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fractional Green representation and the exterior normal derivative

Source: https://mathoverflow.net/questions/496171
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The source's proposed sign is refuted on the unit ball, including
for the constant function one. The true Dirichlet Green function
vanishes on the exterior and has a nonlocal outward normal
derivative equal to minus the Poisson kernel. Exterior integration
uses Lebesgue measure. The explicit ball kernels give a corrected
representation in this counterexample domain.
-/

namespace OMA.S_mo_496171

open MeasureTheory Set
open scoped ContDiff

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def unitBall (n : ℕ) : Set (Space n) := Metric.ball 0 1

def normalization (n : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s) * s * Real.Gamma ((n : ℝ) / 2 + s) /
    (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (1 - s))

def fractional {n : ℕ} (s : ℝ) (f : Space n → ℝ) (x : Space n) : ℝ :=
  normalization n s *
    ∫ y, (f x - (f (x + y) + f (x - y)) / 2) / ‖y‖ ^ ((n : ℝ) + 2 * s)

def normalDerivative {n : ℕ} (s : ℝ) (f : Space n → ℝ) (y : Space n) : ℝ :=
  normalization n s * ∫ x in unitBall n, (f y - f x) / ‖y - x‖ ^ ((n : ℝ) + 2 * s)

def green {n : ℕ} (s : ℝ) (x y : Space n) : ℝ := by
  classical
  exact if x ∈ unitBall n ∧ y ∈ unitBall n ∧ x ≠ y then
    let r := (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / (‖x - y‖ ^ 2)
    (Real.Gamma ((n : ℝ) / 2) /
      ((2 : ℝ) ^ (2 * s) * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma s ^ 2)) *
      ‖x - y‖ ^ (2 * s - (n : ℝ)) * ∫ t in (0 : ℝ)..r, t ^ (s - 1) / (1 + t) ^ ((n : ℝ) / 2)
  else 0

def poisson {n : ℕ} (s : ℝ) (x y : Space n) : ℝ :=
  (Real.Gamma ((n : ℝ) / 2) * Real.sin (Real.pi * s) / Real.pi ^ ((n : ℝ) / 2 + 1)) *
    (1 - ‖x‖ ^ 2) ^ s / ((‖y‖ ^ 2 - 1) ^ s * ‖x - y‖ ^ n)

theorem main :
    ∀ (n : ℕ) (s : ℝ), 1 ≤ n → 0 < s → s < 1 →
      ∀ x : Space n, x ∈ unitBall n →
        (∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ unitBall n →
          (∫ y in unitBall n, green s x y * fractional s φ y) = φ x) ∧
        (∀ y : Space n, 1 < ‖y‖ →
          normalDerivative s (green s x) y = -poisson s x y) ∧
        (∀ f : Space n → ℝ, ContDiff ℝ ∞ f →
          (∃ B : ℝ, ∀ y, |f y| ≤ B) →
          f x = (∫ y in unitBall n, green s x y * fractional s f y) +
            ∫ y in {y : Space n | 1 < ‖y‖}, poisson s x y * f y) ∧
        (let f : Space n → ℝ := fun _ => 1
         ((∫ y in unitBall n, green s x y * fractional s f y) - f x) ≠
           ∫ y in (unitBall n)ᶜ, green s x y * normalDerivative s f y -
             f y * normalDerivative s (green s x) y) := by
  sorry

end

end OMA.S_mo_496171
