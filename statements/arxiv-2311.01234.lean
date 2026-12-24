import Mathlib

/-!
# Vanishing of the nondegenerate kinetic multiplier pairing

Marko Erceg, Kenneth H. Karlsen, and Darko Mitrović,
*Velocity averaging under minimal conditions for deterministic and stochastic
kinetic equations with irregular drift*, Lemma A.9, equations (A.10)–(A.11).
https://arxiv.org/abs/2311.01234

The pairing is expressed by its sliced integral representation, with the
test function times the slice density as its integrable weight. The first
marginal of the pairing measure is absolutely continuous in spacetime.
Nondegeneracy in the velocity variable makes the full pairing tend to zero.
-/

namespace OMA.S_arxiv_2311_01234

open Filter MeasureTheory Set
open scoped BigOperators Topology

abbrev Coordinates (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Frequency (d : ℕ) := ↥(Metric.sphere (0 : Coordinates (d + 1)) 1)

noncomputable def transportSymbol {d : ℕ} (drift : Coordinates d) (ξ : Frequency d) : ℝ :=
  ξ.val 0 + ∑ j : Fin d, drift j * ξ.val j.succ

noncomputable def spatialSquare {d : ℕ} (ξ : Frequency d) : ℝ :=
  ∑ j : Fin d, (ξ.val j.succ)^2

noncomputable def multiplier {d : ℕ} (δ : ℝ) (drift : Coordinates d) (ξ : Frequency d) : ℝ :=
  δ * spatialSquare ξ / ((transportSymbol drift ξ)^2 + δ * spatialSquare ξ)

theorem main : ∀ (d m : ℕ) (μ : Measure (Coordinates m)) [IsFiniteMeasure μ]
    (ν : Measure (Coordinates (d + 1) × Frequency d)) [IsFiniteMeasure ν]
    (drift : Coordinates (d + 1) × Coordinates m → Coordinates d)
    (weight : (Coordinates (d + 1) × Frequency d) × Coordinates m → ℂ),
    Measurable drift →
    (ν.map Prod.fst).AbsolutelyContinuous volume →
    (∀ᵐ z ∂(volume : Measure (Coordinates (d + 1))), ∀ ξ : Frequency d,
      ∀ᵐ v ∂μ, transportSymbol (drift (z, v)) ξ ≠ 0) →
    Integrable weight (ν.prod μ) →
    Tendsto (fun δ : ℝ => ∫ z, ∫ v, multiplier δ (drift (z.1, v)) z.2 •
      weight (z, v) ∂μ ∂ν) (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_arxiv_2311_01234
