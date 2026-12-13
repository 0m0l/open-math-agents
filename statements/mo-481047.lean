import Mathlib

/-!
# Moment ratio problem for a non-negative random variable

Source: https://mathoverflow.net/questions/481047

The question asks whether one can show that there exists no non-negative random variable
`U` (having all finite moments, with the convention `0^0 = 1`) such that for all
`k ∈ ℕ`,
`1 / 2 = E[U^k * 1_{U ≥ (k + 1) / 2}] / E[U^k]`.

Conventions and formalization choices:
* The probability space is modeled as `(Ω : Type)` with `[MeasurableSpace Ω]`, a measure
  `μ : Measure Ω` satisfying `IsProbabilityMeasure μ`, and a measurable function
  `U : Ω → ℝ` with `∀ ω, 0 ≤ U ω`. Note that the question title says positive, while the
  question body specifies non-negative and explicitly adopts `0^0 = 1` (which in Lean
  holds definitionally for `(0 : ℝ) ^ (0 : ℕ) = 1`).
* Having all finite moments is stated as `∀ k : ℕ, Integrable (fun ω => U ω ^ k) μ`.
* The moment ratio condition is stated directly as
  `(∫ ω, U ω ^ k * (if ((k : ℝ) + 1) / 2 ≤ U ω then 1 else 0) ∂μ) / (∫ ω, U ω ^ k ∂μ) = 1 / 2`.
  Since `1 / 2 ≠ 0` in `ℝ`, this automatically excludes the degenerate case `E[U^k] = 0`.
-/

namespace OMA.S_mo_481047

open MeasureTheory

theorem main :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      ∃ U : Ω → ℝ, Measurable U ∧ (∀ ω, 0 ≤ U ω) ∧
        (∀ k : ℕ, Integrable (fun ω => U ω ^ k) μ) ∧
        (∀ k : ℕ,
          (∫ ω, U ω ^ k * (if ((k : ℝ) + 1) / 2 ≤ U ω then 1 else 0) ∂μ) /
            (∫ ω, U ω ^ k ∂μ) = 1 / 2) := by
  sorry

end OMA.S_mo_481047
