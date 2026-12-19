import Mathlib

/-!
# Equidistribution of circles on the flat 2-torus `ℝ² / ℤ²`

Source: https://mathoverflow.net/questions/211201

We formalize the equidistribution of circles of growing radius `R → ∞` on the flat
2-torus `T2 := AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ≅ ℝ² / ℤ²`.

For any center `x₀ ∈ ℝ²` and radius `R > 0`, the projection of the Euclidean circle
`{x₀ + R (cos θ, sin θ) | θ ∈ [0, 2π]}` to `ℝ² / ℤ²` represents the geodesic circle
(sphere in the universal cover `ℝ²` pushed down to the flat torus `ℝ² / ℤ²`),
equipped with its normalized arc-length probability measure `(2π)⁻¹ dθ`. We state that
for every `x₀ : ℝ × ℝ` and every continuous observable `f : C(T2, ℝ)`, the circle
average `circleAvg x₀ R f` converges as `R → ∞` to the normalized Lebesgue/Haar
integral `torusAvg f` over `[0, 1]²`.
-/

namespace OMA.S_mo_211201

/-- The flat 2-torus `ℝ² / ℤ²` modeled as `AddCircle 1 × AddCircle 1`. -/
abbrev T2 := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Quotient projection `ℝ² → ℝ² / ℤ²`. -/
noncomputable def projT2 (x : ℝ × ℝ) : T2 :=
  ((x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (1 : ℝ)))

/-- Normalized arc-length average of `f : C(T2, ℝ)` over the circle of radius `R`
centered at `x₀` projected to `ℝ² / ℤ²`. -/
noncomputable def circleAvg (x₀ : ℝ × ℝ) (R : ℝ) (f : C(T2, ℝ)) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ))

/-- Normalized Lebesgue integral of `f : C(T2, ℝ)` over `[0, 1]²`. -/
noncomputable def torusAvg (f : C(T2, ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (projT2 (x, y))

/-- Equidistribution of circles on `ℝ² / ℤ²` as `R → ∞`: for every center `x₀` and
continuous function `f : C(T2, ℝ)`, `circleAvg x₀ R f → torusAvg f` as `R → ∞`. -/
theorem main :
    ∀ (x₀ : ℝ × ℝ) (f : C(T2, ℝ)),
      Filter.Tendsto (fun R => circleAvg x₀ R f) Filter.atTop (nhds (torusAvg f)) := by
  sorry

end OMA.S_mo_211201
