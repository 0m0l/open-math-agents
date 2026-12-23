import Mathlib

/-! # Principal distributions of a smooth hypersurface are involutive
Source: https://mathoverflow.net/questions/467112

Let M be a compact smooth hypersurface without boundary in R^{n+1}, represented
as the regular zero level set of a smooth function on an open set U. Suppose the
shape operator A has k distinct ordered eigenvalues lambda_1 < ... < lambda_k
with constant eigenspace dimensions m_i summing to n on M. Then each principal
distribution E_i is involutive: for any smooth vector fields X, Y tangent to E_i
on M, their Lie bracket [X, Y] lies in E_i at every point of M.
-/

open scoped ContDiff

namespace OMA.S_mo_467112

/-- Gradient of a real-valued function on Euclidean space via Riesz duality. -/
noncomputable def grad {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm (fderiv ℝ φ x)

/-- Unit normal vector field along a regular level set of φ. -/
noncomputable def unitNormal {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖grad φ x‖⁻¹ • grad φ x

/-- Tangent space to the level set of φ at x. -/
noncomputable def tangentSpace {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  LinearMap.ker (fderiv ℝ φ x).toLinearMap

/-- Shape operator (Weingarten map) of the hypersurface at x. -/
noncomputable def shapeOp {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  -fderiv ℝ (unitNormal φ) x v

/-- Principal eigenspace of the shape operator for eigenvalue c at x. -/
noncomputable def eigenspace {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  tangentSpace φ x ⊓
    LinearMap.ker (-(fderiv ℝ (unitNormal φ) x).toLinearMap - c • LinearMap.id)

/-- Ambient Lie bracket of two smooth vector fields on Euclidean space. -/
noncomputable def lieBracket {n : ℕ}
    (X Y : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (U : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen U →
    ∀ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), ContDiffOn ℝ ∞ φ U →
    let M : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x ∈ U | φ x = 0}
    M.Nonempty → IsCompact M →
    (∀ x ∈ M, fderiv ℝ φ x ≠ 0) →
    ∀ (k : ℕ) (lam : Fin k → EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (m : Fin k → ℕ),
      (∀ x ∈ M, StrictMono (fun i => lam i x)) →
      (∀ i, 0 < m i) →
      (∀ i, ∀ x ∈ M, Module.finrank ℝ (eigenspace φ (lam i x) x) = m i) →
      (∑ i, m i = n) →
      ∀ (i : Fin k)
        (X Y : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
        ContDiffOn ℝ ∞ X U → ContDiffOn ℝ ∞ Y U →
        (∀ x ∈ M, X x ∈ eigenspace φ (lam i x) x) →
        (∀ x ∈ M, Y x ∈ eigenspace φ (lam i x) x) →
        ∀ x ∈ M, lieBracket X Y x ∈ eigenspace φ (lam i x) x := by
  sorry

end OMA.S_mo_467112
