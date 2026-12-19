import Mathlib

/-!
# Quantitative compound Poisson approximation of convolution powers

Source: https://mathoverflow.net/questions/196438
Credit: @romechenko

Use the same i.i.d. summands for the fixed count n and the independent
Poisson count of mean n. This gives a quadratic transport bound, and
a Lipschitz CDF gives a Kolmogorov bound by smoothing. A deterministic
unit target shows why a Kolmogorov rate needs a regularity assumption.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OMA.S_mo_196438

noncomputable def convolutionPower (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => (convolutionPower ν n).conv ν

noncomputable def compoundPoisson (n : ℕ) (ν : Measure ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ => (poissonMeasure n {k}) • convolutionPower ν k

noncomputable def quadraticError (μ : Measure ℝ) (n : ℕ) : ℝ :=
  variance id μ / Real.sqrt (n : ℝ) + (∫ x, x ∂μ) ^ 2 / (n : ℝ)

theorem main :
    (∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (n : ℕ), 0 < n → convolutionPower ν n = μ →
      Integrable (fun x : ℝ => x ^ 2) μ →
      (∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧
        γ.map Prod.fst = μ ∧ γ.map Prod.snd = compoundPoisson n ν ∧
        Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) γ ∧
        (∫ z, (z.1 - z.2) ^ 2 ∂γ) ≤ quadraticError μ n) ∧
      ∀ L : ℝ, 0 ≤ L →
        (∀ x y : ℝ, |cdf μ x - cdf μ y| ≤ L * |x - y|) →
        ∀ x h : ℝ, 0 < h →
          |cdf (compoundPoisson n ν) x - cdf μ x| ≤ L * h + quadraticError μ n / h ^ 2) ∧
    Tendsto (fun n : ℕ =>
      |cdf (compoundPoisson n (Measure.dirac ((n : ℝ)⁻¹))) 1 -
        cdf (Measure.dirac (1 : ℝ)) 1|) atTop (𝓝 (1 / 2 : ℝ)) := by
  sorry

end OMA.S_mo_196438
