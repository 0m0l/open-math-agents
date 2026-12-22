import Mathlib

namespace OMA.S_mo_420454

open scoped Matrix

abbrev Cartesian := Fin 3 → ℝ
abbrev TensorCoefficients := Matrix (Fin 3) (Fin 3) ℝ

noncomputable section

/-- Euclidean radius in the stated Cartesian chart. -/
def radius (x : Cartesian) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The spherical coordinate vector ∂/∂r. -/
def radial (x : Cartesian) : Cartesian :=
  fun i => x i / radius x

/-- The spherical coordinate vector ∂/∂φ, which extends over the polar axis. -/
def azimuthal (x : Cartesian) : Cartesian :=
  ![-x 1, x 0, 0]

/-- Cartesian evaluation of a covariant two-tensor. -/
def evalTensor (A : TensorCoefficients) (u v : Cartesian) : ℝ :=
  ∑ i, ∑ j, u i * A i j * v j

/-- On the exterior of the unit ball there is no continuous covariant two-tensor with the
spherical component specified in the first existence question. The right hand side is
sin θ / r², expressed in Cartesian coordinates. In particular no smooth Riemannian
metric, asymptotically flat or otherwise, can have the required Ricci component. -/
theorem main :
    ¬ ∃ T : Cartesian → TensorCoefficients,
      ContinuousOn T {x | 1 < radius x} ∧
      ∀ x : Cartesian, 1 < radius x → x 1 ≠ 0 →
        evalTensor (T x) (radial x) (azimuthal x) =
          Real.sqrt (x 0 ^ 2 + x 1 ^ 2) / radius x ^ 3 := by
  sorry

end

end OMA.S_mo_420454
