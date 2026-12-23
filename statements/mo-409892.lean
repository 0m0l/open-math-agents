import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.GroupTheory.Index

/-!
# Virtual abelianness and nonnegative sectional curvature

Ian Gershon Teixeira, MathOverflow 409892
https://mathoverflow.net/questions/409892

This states the proposed equivalence for closed connected smooth manifolds. The author
clarified that the curvature condition is sectional. We express it by the Euclidean
four-point comparison for the distance of a smooth Riemannian metric. Toponogov comparison
and its local converse identify this condition with nonnegative sectional curvature for
the compact manifolds in the statement.

Sebastian Goette's comment gives the K3 surface as a counterexample to the converse.
https://mathoverflow.net/questions/409892#comment1051772_409892

Formalized by Codex for Alienchisel.
-/

open Bundle
open scoped Bundle ContDiff Manifold

namespace OMA.S_mo_409892

universe u

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def VirtuallyAbelian (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a b : H, a * b = b * a

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
  [IsManifold (𝓡 n) ∞ M]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (Euclidean n) (fun x : M ↦ TangentSpace (𝓡 n) x)

noncomputable def riemannianDistance (g : SmoothMetric (n := n) (M := M)) (x y : M) : ℝ :=
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (𝓡 n) p) := ⟨g.toRiemannianMetric⟩
  (Manifold.riemannianEDist (𝓡 n) x y).toReal

/-- The angle at the vertex whose adjacent sides have lengths `a` and `b`. -/
noncomputable def comparisonAngle (a b c : ℝ) : ℝ :=
  Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))

def NonnegativeSectionalCurvature (g : SmoothMetric (n := n) (M := M)) : Prop :=
  let d := riemannianDistance (n := n) g
  ∀ p x y z : M, p ≠ x → p ≠ y → p ≠ z →
    comparisonAngle (d p x) (d p y) (d x y) +
      comparisonAngle (d p y) (d p z) (d y z) +
      comparisonAngle (d p z) (d p x) (d z x) ≤ 2 * Real.pi

theorem main : ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M] (base : M),
      VirtuallyAbelian (FundamentalGroup M base) ↔
        ∃ g : SmoothMetric (n := n) (M := M), NonnegativeSectionalCurvature (n := n) g := by
  sorry

end OMA.S_mo_409892
