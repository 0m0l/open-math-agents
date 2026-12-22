import Mathlib

/-!
# Optimal minimum angles for spherical codes in four or more dimensions

Source: https://doi.org/10.1017/S2040618500033219
Credit: @hamzabenelfahim (Hamza Ben Elfahim)

For integers d >= 4 and N >= 2, let S^{d-1} be the unit sphere in
R^d. Determine s(d, N), the minimum over configurations of N points
x_1, ..., x_N on S^{d-1} of the maximum inner product
<x_i, x_j> over 1 <= i < j <= N. Equivalently, the optimal least
angle between two of the N points is arccos s(d, N).

Modelling choices:
* Points are functions x : Fin N -> EuclideanSpace R (Fin d) with
  norm (x i) = 1 for every i, which is exactly the unit sphere.
* The value of a configuration is the supremum over i and j of
  <x_i, x_j> when i < j and -1 otherwise; since there are finitely
  many pairs and N >= 2, this is the maximum inner product over
  distinct pairs, and -1 never exceeds a genuine pair value.
* s(d, N) is the infimum of the set of attainable configuration
  values. Determining its exact value is not expressible without a
  conjectured formula, so the main statement asserts that s(d, N)
  is indeed that least attainable value for d >= 4 and N >= 2.
-/

namespace OMA.S_optimal_angles_higher_dimensional_spherical_codes

/-- The value of a configuration: the largest inner product between
two distinct points, written as a finite supremum. -/
noncomputable def configValue (d N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨆ i : Fin N, ⨆ j : Fin N, (if i < j then ⟪x i, x j⟫_ℝ else -1)

/-- The set of attainable configuration values for N points on the
unit sphere in R^d. -/
def attainableValues (d N : ℕ) : Set ℝ :=
  {v : ℝ | ∃ x : Fin N → EuclideanSpace ℝ (Fin d),
    (∀ i : Fin N, ‖x i‖ = 1) ∧ v = configValue d N x}

/-- s(d, N): the optimal minimum-angle cosine. -/
noncomputable def s (d N : ℕ) : ℝ :=
  sInf (attainableValues d N)

/-- Determine s(d, N) for d >= 4 and N >= 2: s(d, N) is the least
attainable maximum inner product over configurations of N points on
the unit sphere in R^d. -/
theorem main :
    ∀ d N : ℕ, 4 ≤ d → 2 ≤ N → IsLeast (attainableValues d N) (s d N) := by
  sorry

end OMA.S_optimal_angles_higher_dimensional_spherical_codes
