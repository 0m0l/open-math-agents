import Mathlib

/-!
# Expected exit time of correlated Brownian motion from a square

Source: https://mathoverflow.net/questions/91179

The coordinate exit time bounds the square exit time above by one
in expectation. Optional stopping of the sum-of-squares martingale
gives the lower bound one half. At perfect correlation the exit is
the one-dimensional exit from (-1,1), whose mean is one. At zero
correlation, multiply the two one-dimensional heat survival series
and integrate term by term to obtain the displayed double series.
-/

namespace OMA.S_mo_91179

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable def hitting {Ω : Type}
    (X Z : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧
    (|X t ω| = 1 ∨ |ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Z t ω| = 1)}

noncomputable def independentMean : ℝ :=
  (128 / Real.pi ^ 4) * ∑' ij : ℕ × ℕ,
    let a := 2 * (ij.1 : ℝ) + 1
    let b := 2 * (ij.2 : ℝ) + 1
    (-1 : ℝ) ^ (ij.1 + ij.2) / (a * b * (a ^ 2 + b ^ 2))

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Z : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Z P →
      IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P →
      ∀ ρ : ℝ, |ρ| ≤ 1 →
        let mean := ∫⁻ ω, hitting X Z ρ ω ∂P
        (1 / 2 : ℝ≥0∞) ≤ mean ∧ mean ≤ 1 ∧
          (|ρ| = 1 → mean = 1) ∧ (ρ = 0 → mean.toReal = independentMean) := by
  sorry

end OMA.S_mo_91179
