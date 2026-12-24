import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grouping of zeros of imaginary parts of zeta and its derivatives

Source: https://mathoverflow.net/questions/455708
Question by joro and circular trajectory observation by Stopple (CC BY-SA).
Credit: @yuanli19960805

The question asks for an explanation of plots, with no thresholds for similarity
or grouping. We quantify the proposed geometric explanation on every vertical
line σ ≠ 1, including both lines in the question. In a frame rotating with the
curve about a real center, uniform circular motion becomes constant. The speed
and acceleration in that frame bound the two additive errors. This gives a
test at just two endpoints for the existence of all three zeros in one interval,
and a bound on the displacement of zeros at a transverse crossing. These local
criteria do not assert that every zero is part of a group.
-/

namespace OMA.S_mo_455708

open Complex Set

def point (σ t : ℝ) : ℂ := σ + (t : ℂ) * I

noncomputable def F (σ t : ℝ) : ℂ := riemannZeta (point σ t)

noncomputable def G (σ t : ℝ) : ℂ := -deriv riemannZeta (point σ t)

noncomputable def H (σ t : ℝ) : ℂ := deriv (deriv riemannZeta) (point σ t)

noncomputable def rotation (ω t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (ω * I))

/-- The trajectory in the rotating coordinates with real center c. -/
noncomputable def wave (σ c ω t : ℝ) : ℂ := rotation ω t * (F σ t - c)

/-- Error in the comparison of the second derivative with ω² times the signal. -/
noncomputable def error (σ c ω t : ℝ) : ℝ :=
  2 * ω * ‖deriv (wave σ c ω) t‖ + ‖deriv (deriv (wave σ c ω)) t‖

theorem main : ∀ (σ c ω : ℝ), σ ≠ 1 → 0 < ω →
    (∀ t : ℝ,
      deriv (wave σ c ω) t =
        I * rotation ω t * (ω * (F σ t - c) - G σ t) ∧
      deriv (deriv (wave σ c ω)) t =
        rotation ω t * (2 * ω * G σ t - (ω : ℂ) ^ 2 * (F σ t - c) - H σ t) ∧
      |(G σ t).im - ω * (F σ t).im| ≤ ‖deriv (wave σ c ω) t‖ ∧
      |(H σ t).im - ω ^ 2 * (F σ t).im| ≤ error σ c ω t) ∧
    (∀ a b : ℝ, a ≤ b → (F σ a).im * (F σ b).im ≤ 0 →
      error σ c ω a ≤ ω ^ 2 * |(F σ a).im| →
      error σ c ω b ≤ ω ^ 2 * |(F σ b).im| →
      (∃ x ∈ Icc a b, (F σ x).im = 0) ∧
      (∃ y ∈ Icc a b, (G σ y).im = 0) ∧
      (∃ z ∈ Icc a b, (H σ z).im = 0)) ∧
    (∀ x t m : ℝ, 0 < m → (F σ x).im = 0 →
      ((G σ t).im = 0 ∨ (H σ t).im = 0) →
      (∀ u ∈ uIcc x t, m ≤ |(deriv riemannZeta (point σ u)).re|) →
      ω ^ 2 * m * |t - x| ≤ error σ c ω t) := by
  sorry

end OMA.S_mo_455708
