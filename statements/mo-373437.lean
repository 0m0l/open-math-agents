import Mathlib

/-!
# Metric on $\mathbb{S}^6$ whose curvature operator has a special signature

Source: https://mathoverflow.net/questions/373437
Credit: @para1lel

The signature is the inertia of the curvature form on the 15-dimensional second exterior
power of each tangent space. The convention gives the round sphere positive curvature.
-/

namespace OMA.S_mo_373437

open Manifold
open scoped Manifold ContDiff BigOperators

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Model n) (TangentSpace (𝓡 n) (M := M))

/-- Pull the tangent metric back by the inverse of a chart. -/
noncomputable def chartMetric {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M) (p : M) (x : Model n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let inv := (chartAt (Model n) p).symm
  let D := mfderiv (𝓡 n) (𝓡 n) inv x
  fun i j =>
    g.inner (inv x) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

noncomputable def coordinateDerivative {n : ℕ} (i : Fin n)
    (f : Model n → ℝ) (x : Model n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Christoffel symbols of the Levi-Civita connection in the chart. -/
noncomputable def christoffel {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((g x)⁻¹) a b *
    (coordinateDerivative i (fun y => g y j b) x +
      coordinateDerivative j (fun y => g y i b) x -
      coordinateDerivative b (fun y => g y i j) x)

/-- The upper component a of the curvature of the coordinate triple i, j, k. -/
noncomputable def curvature {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j k : Fin n) : ℝ :=
  coordinateDerivative i (fun y => christoffel g y a j k) x -
    coordinateDerivative j (fun y => christoffel g y a i k) x +
    ∑ b, (christoffel g x a i b * christoffel g x b j k -
      christoffel g x a j b * christoffel g x b i k)

abbrev Sphere6 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1
abbrev BivectorIndex := {p : Fin 6 × Fin 6 // p.1 < p.2}

/-- The curvature form on coordinate bivectors, with positive curvature on the round sphere. -/
noncomputable def curvatureForm (g : SmoothMetric 6 Sphere6) (p : Sphere6) :
    Matrix BivectorIndex BivectorIndex ℝ :=
  let x := (chartAt (Model 6) p) p
  let metric := chartMetric g p
  fun i j => ∑ a, metric x a j.val.1 * curvature metric x a i.val.1 i.val.2 j.val.2

/-- A basis in which the form has six positive and nine negative unit diagonal entries. -/
def HasSignature (H : Matrix BivectorIndex BivectorIndex ℝ) : Prop :=
  ∃ P : Matrix BivectorIndex (Fin 6 ⊕ Fin 9) ℝ, Function.Bijective P.mulVec ∧
    P.transpose * H * P = Matrix.diagonal (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1))

theorem main : ∃ g : SmoothMetric 6 Sphere6, ∀ p : Sphere6, HasSignature (curvatureForm g p) := by
  sorry

end OMA.S_mo_373437

