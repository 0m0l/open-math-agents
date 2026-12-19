import Mathlib

/-! # Poisson Manifold Structures on Even Dimensional Spheres
https://mathoverflow.net/questions/214787

An ambient smooth skew matrix satisfying coordinate Jacobi and annihilating the radial covector restricts to a Poisson bivector on the unit sphere. For the equivariance question we compute the full isotropy obstruction: at any point in an oriented orthonormal tangent frame the stabilizer acts by all special orthogonal matrices.
-/
namespace OMA.S_mo_214787
open Matrix
open scoped ContDiff BigOperators
abbrev V (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
noncomputable def term {d : ℕ} (P : V d → Mat d) (x : V d) (i j k l : Fin d) :=
  P x i l * fderiv ℝ (fun y => P y j k) x (Pi.single l 1)

theorem main : ∀ n : ℕ, 1 < n →
    (∃ P : V (2*n+1) → Mat (2*n+1),
      (∀ i j, ContDiff ℝ ∞ (fun x => P x i j)) ∧
      (∀ x i j, P x i j = -P x j i) ∧
      (∀ x i, ∑ j, P x i j * x j = 0) ∧
      (∀ x i j k, ∑ l, (term P x i j k l + term P x j k i l + term P x k i j l) = 0) ∧
      ∃ x, (∑ j, (x j)^2) = 1 ∧ P x ≠ 0) ∧
    (∀ B : Mat (2*n), (∀ i j, B i j = - B j i) →
      (∀ A : Mat (2*n), A * A.transpose = 1 → A.det = 1 → A * B * A.transpose = B) → B = 0) := by sorry
end OMA.S_mo_214787
