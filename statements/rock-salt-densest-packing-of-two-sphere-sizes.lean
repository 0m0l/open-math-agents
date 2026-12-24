import Mathlib

/-!
# Is the rock-salt structure the densest packing of spheres of radii 1 and √2 − 1?

Source: https://arxiv.org/abs/2505.14110 (Fernique and Pchelina)
Problem page: https://lefttosolve.com/chemistry/p/rock-salt-densest-packing-of-two-sphere-sizes
Credit: @nlhoahiep

Let `r = √2 - 1`. Consider all packings of `ℝ³` by balls with disjoint interiors in which every ball has radius `1` or
`r`, in any proportion. The density of a packing is the `limsup` as `R → ∞` of the fraction of the ball of radius `R`
about the origin covered by the packing. The rock-salt structure has density `(5/3 - √2) π`. Question: is this the
largest density of any such packing?

Formalisation: a packing is a set `P` of pairs (centre, radius) with radius `1` or `r`; two distinct balls have
disjoint interiors exactly when the distance of their centres is at least the sum of their radii.
-/

namespace OMA.S_rock_salt_densest_packing_of_two_sphere_sizes

open MeasureTheory
open scoped ENNReal

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The density of a set `U ⊆ ℝ³`: the `limsup` as `ρ → ∞` of the fraction of the ball of radius `ρ` about the origin
covered by `U`. -/
noncomputable def density (U : Set E3) : ℝ≥0∞ :=
  Filter.limsup (fun ρ : ℝ => volume (Metric.ball (0 : E3) ρ ∩ U) / volume (Metric.ball (0 : E3) ρ)) Filter.atTop

/-- The small radius `√2 - 1`. -/
noncomputable def smallRadius : ℝ := Real.sqrt 2 - 1

/-- A packing by balls of radii `1` and `√2 - 1` with disjoint interiors. -/
def IsPacking (P : Set (E3 × ℝ)) : Prop :=
  (∀ b ∈ P, b.2 = 1 ∨ b.2 = smallRadius) ∧
    ∀ b ∈ P, ∀ b' ∈ P, b ≠ b' → b.2 + b'.2 ≤ dist b.1 b'.1

/-- No packing by balls of radii `1` and `√2 - 1` is denser than rock salt. -/
theorem main : ∀ P : Set (E3 × ℝ), IsPacking P →
    density (⋃ b ∈ P, Metric.closedBall b.1 b.2) ≤ ENNReal.ofReal ((5 / 3 - Real.sqrt 2) * Real.pi) := by
  sorry

end OMA.S_rock_salt_densest_packing_of_two_sphere_sizes
