import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace OMA.S_arxiv_2103_00913

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The law of the centered normalization of the sum of n independent copies. -/
noncomputable def normalizedSumLaw (μ : Measure E) (n : ℕ) : Measure E :=
  (Measure.pi (fun _ : Fin n => μ)).map
    (fun x => (Real.sqrt (n : ℝ))⁻¹ • ∑ i, x i)

/-- Wasserstein distance to the power p, including infinite transport cost. -/
noncomputable def wassersteinCost (p : ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  sInf {v | ∃ π : Measure (E × E),
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
    v = ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p) ∂π}

/-- Isotropy in Euclidean coordinates, expressed without choosing a basis. -/
def IsIsotropic (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable id μ ∧ (∫ x, x ∂μ) = 0 ∧
  ∀ u v : E, Integrable (fun x => inner ℝ u x * inner ℝ v x) μ ∧
    (∫ x, inner ℝ u x * inner ℝ v x ∂μ) = inner ℝ u v

/-- The continuous convex extension of the rate in Theorem 1.1, equation (6), of
arXiv:2103.00913v1. The constant is allowed to depend on the individual law, and the bound
is imposed for every positive sample size. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    0 < Module.finrank ℝ E →
    ∀ (a : ℝ) (ρ : E → ℝ), (Module.finrank ℝ E : ℝ) + 1 < a →
      Continuous ρ → ConvexOn ℝ Set.univ ρ → (∀ x, 0 < ρ x) →
      let μ := (volume : Measure E).withDensity (fun x => ENNReal.ofReal ((ρ x) ^ (-a)))
      IsIsotropic μ →
      ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 0 < n →
          wassersteinCost p (normalizedSumLaw μ n) (stdGaussian E) ≤
            ENNReal.ofReal ((C * Real.sqrt ((Module.finrank ℝ E : ℝ) / n)) ^ p) := by
  sorry

end OMA.S_arxiv_2103_00913
