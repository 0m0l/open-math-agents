import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Finite.Basic

/-!
# Can six bodies with five equal masses rotate rigidly in infinitely many shapes?

Source: https://lefttosolve.com/physics/p/can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047
Specific one-parameter case of Smale's sixth problem (finiteness of planar central configurations),
with masses `(1, 1, 1, 1, 1, μ)` for fixed `μ > 0`; cf. Moczurad–Zgliczyński (arXiv:1812.07279)
for `μ = 1` and Chen–Tong (arXiv:2610.23329).

Fix `μ > 0` and masses `(m_1, ..., m_6) = (1, 1, 1, 1, 1, μ)` in units `G = 1`. Consider all
pairwise distinct planar positions `q_1, ..., q_6 ∈ ℝ²` satisfying the centre-of-mass and
moment-of-inertia normalisations `∑ m_i q_i = 0`, `∑ m_i ‖q_i‖² = 1`, and the rigid-rotation
(central-configuration) equations `∑_{j ≠ i} m_j (q_j - q_i) / ‖q_j - q_i‖³ = -ω² q_i` for some
common angular speed `ω > 0`. Let `D_μ ⊆ ℝ¹⁵` be the set of all labelled squared-distance vectors
`(‖q_i - q_j‖²)_{1 ≤ i < j ≤ 6}` arising from such configurations.

Theorem (`main`): `D_μ` is finite for every fixed `μ > 0`.
-/

namespace OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

open scoped BigOperators

/-- Ambient Euclidean plane `ℝ²` equipped with the standard Euclidean norm. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- The six masses `(1, 1, 1, 1, 1, μ)`. -/
def mass (μ : ℝ) (i : Fin 6) : ℝ :=
  if i.val < 5 then 1 else μ

/-- A normalised planar 6-body central configuration for mass vector `(1, 1, 1, 1, 1, μ)`:
pairwise distinct positions in `ℝ²` with centre of mass at the origin, unit moment of inertia,
and rigid rotation at some common angular speed `ω > 0`. Collinear configurations are included
and no symmetry is assumed. -/
def IsCentralConfig (μ : ℝ) (q : Fin 6 → Vec2) : Prop :=
  Function.Injective q ∧
  (∑ i : Fin 6, mass μ i • q i = 0) ∧
  (∑ i : Fin 6, mass μ i * ‖q i‖ ^ 2 = 1) ∧
  ∃ ω : ℝ, 0 < ω ∧
    ∀ i : Fin 6,
      ∑ j ∈ Finset.univ.erase i,
        (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -(ω ^ 2) • q i

/-- Index set of the 15 ordered pairs `(i, j)` with `i < j` among the 6 bodies. -/
abbrev PairIdx := { p : Fin 6 × Fin 6 // p.1 < p.2 }

/-- The labelled squared-distance vector `(‖q_i - q_j‖²)_{i < j} ∈ ℝ¹⁵`. -/
noncomputable def squaredDistanceVector (q : Fin 6 → Vec2) : PairIdx → ℝ :=
  fun p => ‖q p.1.1 - q p.1.2‖ ^ 2

/-- The set `D_μ` of all labelled squared-distance vectors arising from normalised planar
6-body central configurations with masses `(1, 1, 1, 1, 1, μ)`. -/
def distanceSet (μ : ℝ) : Set (PairIdx → ℝ) :=
  { d | ∃ q : Fin 6 → Vec2, IsCentralConfig μ q ∧ d = squaredDistanceVector q }

/-- **Main Theorem.** For every fixed `μ > 0`, the set `D_μ` of labelled squared-distance vectors
of planar 6-body central configurations with masses `(1, 1, 1, 1, 1, μ)` is finite. -/
theorem main :
    ∀ μ : ℝ, 0 < μ → (distanceSet μ).Finite := by
  sorry

end OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
