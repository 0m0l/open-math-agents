import Mathlib

/-!
# Homogeneous regular manifolds

Source: https://mathoverflow.net/questions/217425

The post separately asks whether condition 1 implies condition 3. The
counterexample is a smooth Riemannian metric on the usual Euclidean
three-space. It satisfies the chart condition in 1, and fails the bounded
sectional curvature clause of 3. Thus no claim about its injectivity radius
is needed to refute that implication.
-/

namespace OMA.S_mo_217425

open scoped BigOperators
open Set

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

def basisVector (i : Fin 3) : Space := EuclideanSpace.single i 1

def pairing (G : Matrix (Fin 3) (Fin 3) ℝ) (u v : Space) : ℝ :=
  ∑ i : Fin 3, u i * ∑ j : Fin 3, G i j * v j

/-- A smooth Riemannian metric in the single global Cartesian frame of
    the standard smooth manifold ℝ³. -/
structure SmoothMetric where
  matrix : Space → Matrix (Fin 3) (Fin 3) ℝ
  smooth : ∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => matrix x i j)
  symmetric : ∀ x i j, matrix x i j = matrix x j i
  positive : ∀ x v, v ≠ 0 → 0 < pairing (matrix x) v v

/-- The chart condition stated as condition 1 in the source. The metric
    appearing in the inequality is the pullback by the actual chart. -/
def MorreyRegular (g : SmoothMetric) : Prop :=
  ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ p : Space,
    ∃ ψ : OpenPartialHomeomorph Space Space,
      ψ.source = Metric.ball 0 1 ∧ p ∈ ψ.target ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ψ.source ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ.symm ψ.target ∧
      ∀ x ∈ ψ.source, ∀ v : Space,
        let w := fderiv ℝ ψ x v
        k * ‖v‖^2 ≤ pairing (g.matrix (ψ x)) w w ∧
          pairing (g.matrix (ψ x)) w w ≤ K * ‖v‖^2

def coordinateDerivative (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (basisVector i)

/-- The Levi-Civita Christoffel symbols in the Cartesian frame. -/
def christoffel (g : SmoothMetric) (x : Space) (i j k : Fin 3) : ℝ :=
  (1/2) * ∑ l : Fin 3, ((g.matrix x)⁻¹) k l *
    (coordinateDerivative i (fun y => g.matrix y j l) x +
      coordinateDerivative j (fun y => g.matrix y i l) x -
      coordinateDerivative l (fun y => g.matrix y i j) x)

/-- Coordinate k of R(∂ᵢ, ∂ⱼ)∂ₗ, with R(X,Y) = [∇ₓ,∇ᵧ] - ∇_[X,Y]. -/
def curvature (g : SmoothMetric) (x : Space) (i j l k : Fin 3) : ℝ :=
  coordinateDerivative i (fun y => christoffel g y j l k) x -
  coordinateDerivative j (fun y => christoffel g y i l k) x +
  ∑ a : Fin 3, (christoffel g x j l a * christoffel g x i a k -
    christoffel g x i l a * christoffel g x j a k)

def gramDet (g : SmoothMetric) (x u v : Space) : ℝ :=
  pairing (g.matrix x) u u * pairing (g.matrix x) v v -
    (pairing (g.matrix x) u v)^2

def sectionalCurvature (g : SmoothMetric) (x u v : Space) : ℝ :=
  pairing (g.matrix x) (WithLp.toLp 2 (fun k =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      u i * v j * v l * curvature g x i j l k)) u /
    gramDet g x u v

def UniformlyBoundedSectionalCurvature (g : SmoothMetric) : Prop :=
  ∃ C : ℝ, ∀ x u v : Space, 0 < gramDet g x u v →
    |sectionalCurvature g x u v| ≤ C

theorem main : ∃ g : SmoothMetric, MorreyRegular g ∧
    ¬ UniformlyBoundedSectionalCurvature g := by
  sorry

end

end OMA.S_mo_217425
