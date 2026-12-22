import Mathlib

/-!
# The Fefferman–Phong inequality

MathOverflow question 309954 by Dj kahle
https://mathoverflow.net/questions/309954

The post asks for a simpler proof of the displayed inequality. We use positive
dimension, the Euclidean norm and Lebesgue volume. The measurable weight is
nonnegative and finite valued. Its ball condition uses extended nonnegative
integrals so a nonintegrable weight cannot satisfy the condition by a default
integral value. Open balls of positive radius have finite positive volume.
The test function is real valued, smooth and compactly supported. The operator
norm of its real Fréchet derivative equals the Euclidean norm of its gradient.
-/

namespace OMA.S_mo_309954

open MeasureTheory
open scoped ENNReal NNReal ContDiff

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def HasBallBound {n : ℕ} (ψ : Euclidean n → ℝ≥0) (p Cp : ℝ) : Prop :=
  ∀ (x : Euclidean n) (r : ℝ), 0 < r →
    let B := Metric.ball x r
    ((∫⁻ y in B, (ψ y : ℝ≥0∞) ^ p) / volume B) ^ ((1 : ℝ) / p) ≤
      ENNReal.ofReal Cp * (volume B) ^ (-(2 : ℝ) / n)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (ψ : Euclidean n → ℝ≥0), Measurable ψ →
      ∀ p Cp : ℝ, 1 < p → 0 < Cp → HasBallBound ψ p Cp →
        ∃ C : ℝ, 0 < C ∧
          ∀ f : Euclidean n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) * (ψ x : ℝ≥0∞)) ≤
              ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) := by
  sorry

end OMA.S_mo_309954
