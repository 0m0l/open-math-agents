import Mathlib

/-!
# When a signed mixture of the matrix kernels defines a norm

Source: https://mathoverflow.net/questions/119668

We answer Question 2, which asks for conditions on the matrix measure that guarantee that the
Lagrangian is a norm on each tangent space. Write the finite signed measure as `μ₊ - μ₋`,
with `μ₊` and `μ₋` finite positive Borel measures on the symmetric positive definite operators
on Euclidean space. Suppose the positive pushforward under `A ↦ A / ‖A‖` dominates the
negative pushforward and the pushforwards are distinct. Here `‖A‖` is the operator norm.
Suppose also that `‖A‖ / ‖Ax‖` is integrable against both measures for each unit vector `x`.

Then the signed integral of `‖Av‖ / ‖Ax‖` times the absolute sine of the angle between
`Ax` and `Av` is a norm on the tangent space `x⊥` at every unit vector `x`.
The kernel uses the equivalent norm of the projection of `Av / ‖Ax‖` onto `(Ax)⊥`,
which also gives its value at `v = 0`. The pushforward condition lets positive and negative
mass cancel along positive rays, since the kernel depends only on the ray of `A`.
-/

namespace OMA.S_mo_119668

open MeasureTheory
open scoped InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 2))

/-- Symmetric positive definite real matrices, acting as Euclidean endomorphisms. -/
def IsSPD {n : ℕ} (A : E n →L[ℝ] E n) : Prop :=
  (∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) ∧ (∀ u, u ≠ 0 → 0 < ⟪u, A u⟫_ℝ)

abbrev SPD (n : ℕ) := { A : E n →L[ℝ] E n // IsSPD A }

/-- The representative of operator norm one on a positive matrix ray. -/
noncomputable def rayRepresentative {n : ℕ} (A : SPD n) : SPD n :=
  ⟨‖A.val‖⁻¹ • A.val, by
    have hA : A.val ≠ 0 := by
      intro h
      let u : E n := EuclideanSpace.single 0 1
      have hu : u ≠ 0 := by
        intro hu
        have hv := congrArg (fun z : E n => z 0) hu
        simp [u] at hv
      simpa [h] using A.property.2 u hu
    constructor
    · intro u v
      simpa only [smul_apply, real_inner_smul_left, real_inner_smul_right]
        using congrArg (fun t : ℝ => ‖A.val‖⁻¹ * t) (A.property.1 u v)
    · intro u hu
      simpa only [smul_apply, real_inner_smul_right]
        using mul_pos (inv_pos.mpr (norm_pos_iff.mpr hA)) (A.property.2 u hu)⟩

noncomputable def scaledImage {n : ℕ} (A : SPD n) (x v : E n) : E n :=
  ‖A.val x‖⁻¹ • A.val v

noncomputable def projectedImage {n : ℕ} (A : SPD n) (x v : E n) : E n :=
  scaledImage A x v - ⟪scaledImage A x x, scaledImage A x v⟫_ℝ • scaledImage A x x

noncomputable def kernel {n : ℕ} (A : SPD n) (x v : E n) : ℝ :=
  ‖projectedImage A x v‖

noncomputable def ratio {n : ℕ} (A : SPD n) (x : E n) : ℝ :=
  ‖A.val‖ / ‖A.val x‖

noncomputable def angularKernel {n : ℕ} (A : SPD n) (x v : E n) : ℝ :=
  (‖A.val v‖ / ‖A.val x‖) * |Real.sin (InnerProductGeometry.angle (A.val x) (A.val v))|

noncomputable def lagrangian {n : ℕ} (positive negative : Measure (SPD n)) (x v : E n) : ℝ :=
  (∫ A, angularKernel A x v ∂positive) - ∫ A, angularKernel A x v ∂negative

/-- The norm laws on the tangent hyperplane at `x`. -/
def IsTangentNorm {n : ℕ} (x : E n) (L : E n → ℝ) : Prop :=
  L 0 = 0 ∧
    (∀ v, ⟪x, v⟫_ℝ = 0 → v ≠ 0 → 0 < L v) ∧
    (∀ (c : ℝ) (v : E n), ⟪x, v⟫_ℝ = 0 → L (c • v) = |c| * L v) ∧
    (∀ u v, ⟪x, u⟫_ℝ = 0 → ⟪x, v⟫_ℝ = 0 → L (u + v) ≤ L u + L v)

theorem main :
    ∀ (n : ℕ) (positive negative : Measure (SPD n))
      [IsFiniteMeasure positive] [IsFiniteMeasure negative],
    Measure.map rayRepresentative negative ≤ Measure.map rayRepresentative positive →
    Measure.map rayRepresentative negative ≠ Measure.map rayRepresentative positive →
    (∀ x : E n, ‖x‖ = 1 → Integrable (fun A => ratio A x) positive) →
    (∀ x : E n, ‖x‖ = 1 → Integrable (fun A => ratio A x) negative) →
    ∀ x : E n, ‖x‖ = 1 → IsTangentNorm x (lagrangian positive negative x) := by
  sorry

end OMA.S_mo_119668
