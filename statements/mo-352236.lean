import Mathlib

/-!
# Maximising the expected doubled triangle area for probability measures on the sphere

Source: https://mathoverflow.net/questions/352236
Credit: Sudharsan Rajendiran

The question asks which probability measures `μ` on the unit sphere `S² ⊂ ℝ³` maximise
`∭ |(x - z) × (y - z)| dμ(x) dμ(y) dμ(z)` (twice the expected area of the triangle with three
independent `μ`-distributed vertices), and suggests, by analogy with the unit circle case of
an earlier question, that the answer may be the uniform measure. We state this suggested
answer: the normalised surface measure on `S²` attains the maximum, i.e. every probability
measure on `S²` gives a value at most that of the uniform measure.

Conventions: `ℝ³ = EuclideanSpace ℝ (Fin 3)`; the cross product norm is written out in
coordinates; the uniform measure is Mathlib's `Measure.toSphere` of Lebesgue measure,
normalised to total mass one; probability measures on `S²` are probability measures on the
subtype `Metric.sphere 0 1`.
-/

namespace OMA.S_mo_352236

open MeasureTheory

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `|(x - z) × (y - z)|`, twice the area of the triangle `xyz`. -/
noncomputable def crossNorm (x y z : E3) : ℝ :=
  Real.sqrt (((x - z) 1 * (y - z) 2 - (x - z) 2 * (y - z) 1) ^ 2 +
    ((x - z) 2 * (y - z) 0 - (x - z) 0 * (y - z) 2) ^ 2 +
    ((x - z) 0 * (y - z) 1 - (x - z) 1 * (y - z) 0) ^ 2)

/-- The functional `∭ |(x - z) × (y - z)| dμ dμ dμ` for a measure on the unit sphere. -/
noncomputable def tripleIntegral (μ : Measure (Metric.sphere (0 : E3) 1)) : ℝ :=
  ∫ x, ∫ y, ∫ z, crossNorm (x : E3) (y : E3) (z : E3) ∂μ ∂μ ∂μ

/-- The uniform (normalised surface) probability measure on the unit sphere. -/
noncomputable def uniformSphere : Measure (Metric.sphere (0 : E3) 1) :=
  ((volume : Measure E3).toSphere Set.univ)⁻¹ • (volume : Measure E3).toSphere

/-- The uniform measure maximises the functional among probability measures on `S²`. -/
theorem main :
    ∀ μ : Measure (Metric.sphere (0 : E3) 1), IsProbabilityMeasure μ →
      tripleIntegral μ ≤ tripleIntegral uniformSphere := by
  sorry

end OMA.S_mo_352236
