import Mathlib

/-!
# Is 18/19 the greatest density of packed regular octahedra?

Sources: https://arxiv.org/abs/1008.2830, https://arxiv.org/abs/1008.2398
Problem page: https://lefttosolve.com/chemistry/p/regular-octahedra-densest-packing-18-19
Credit: @nlhoahiep

Let `O = {(x, y, z) ∈ ℝ³ : |x| + |y| + |z| ≤ 1}`. Consider all families of congruent copies of `O`, moved by any
isometries of `ℝ³`, with pairwise disjoint interiors. The density of a family is the `limsup` as `ρ → ∞` of the
fraction of the ball of radius `ρ` about the origin that it covers. Question: is the largest density `18/19`? Since a
lattice packing reaches `18/19`, this asks that no such family has density above `18/19`.

Formalisation: a family is a set `F` of isometries of `ℝ³`, the copies being the images `f '' O`, `f ∈ F`; distinct
members must give copies with disjoint interiors.
-/

namespace OMA.S_regular_octahedra_densest_packing_18_19

open MeasureTheory
open scoped ENNReal

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The density of a set `U ⊆ ℝ³`: the `limsup` as `ρ → ∞` of the fraction of the ball of radius `ρ` about the origin
covered by `U`. -/
noncomputable def density (U : Set E3) : ℝ≥0∞ :=
  Filter.limsup (fun ρ : ℝ => volume (Metric.ball (0 : E3) ρ ∩ U) / volume (Metric.ball (0 : E3) ρ)) Filter.atTop

/-- The regular octahedron `|x| + |y| + |z| ≤ 1`. -/
def octahedron : Set E3 :=
  {p | |p 0| + |p 1| + |p 2| ≤ 1}

/-- A packing of congruent copies `f '' O`, `f ∈ F`, with pairwise disjoint interiors. -/
def IsPacking (F : Set (E3 ≃ᵢ E3)) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint (interior (f '' octahedron)) (interior (g '' octahedron))

/-- No packing of congruent regular octahedra has density above `18/19`. -/
theorem main : ∀ F : Set (E3 ≃ᵢ E3), IsPacking F →
    density (⋃ f ∈ F, f '' octahedron) ≤ ENNReal.ofReal (18 / 19) := by
  sorry

end OMA.S_regular_octahedra_densest_packing_18_19
