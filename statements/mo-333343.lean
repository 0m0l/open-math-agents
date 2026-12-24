import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Totally geodesic slices at a prescribed boundary angle

Source: https://mathoverflow.net/questions/333343/special-riemannian-metric-on-the-product
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The slice normal points in the increasing real-coordinate direction.
The side normal points outwards from the surface's half-space chart.
In product coordinates the slices are level sets of the last coordinate,
so total geodesy is vanishing of the last Christoffel component on
pairs of directions tangent to the surface.
-/

namespace OMA.S_mo_333343

open Bundle Manifold
open scoped BigOperators ContDiff Manifold

universe u

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Q := E × ℝ
abbrev surfaceModel := modelWithCornersEuclideanHalfSpace 2
abbrev lineModel := modelWithCornersSelf ℝ ℝ
abbrev productModel := surfaceModel.prod lineModel

def basisVector (i : Fin 3) : Q :=
  ![(EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0),
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ), 0),
    (0, 1)] i

def coordDeriv (i : Fin 3) (f : Q → ℝ) (z : Q) : ℝ :=
  fderivWithin ℝ f (Set.range productModel) z (basisVector i)

def christoffel (G : Q → Matrix (Fin 3) (Fin 3) ℝ) (z : Q) (a i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
      coordDeriv b (fun y => G y i j) z)

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold surfaceModel ∞ M]

def IsOrientable : Prop :=
  ∃ η : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace surfaceModel x) ℝ (Fin 2),
    (∀ x, η x ≠ 0) ∧ ∀ x : M,
      let c := extChartAt surfaceModel x
      ContDiffOn ℝ ∞ (fun z =>
        let D := mfderivWithin (modelWithCornersSelf ℝ E) surfaceModel
          c.symm (Set.range surfaceModel) z
        η (c.symm z) (fun i => D (EuclideanSpace.single i 1))) c.target

abbrev SurfaceMetric :=
  ContMDiffRiemannianMetric surfaceModel ∞ E (TangentSpace surfaceModel (M := M))

abbrev ProductMetric :=
  ContMDiffRiemannianMetric productModel ∞ Q (TangentSpace productModel (M := M × ℝ))

def chartCoefficients (g : ProductMetric (M := M)) (p : M × ℝ) :
    Q → Matrix (Fin 3) (Fin 3) ℝ :=
  fun z i j =>
    let c := extChartAt productModel p
    let D := mfderivWithin (modelWithCornersSelf ℝ Q) productModel
      c.symm (Set.range productModel) z
    g.inner (c.symm z) (D (basisVector i)) (D (basisVector j))

def HasTotallyGeodesicSlices (g : ProductMetric (M := M)) : Prop :=
  ∀ p : M × ℝ, ∀ i j : Fin 2,
    christoffel (chartCoefficients g p) (extChartAt productModel p p)
      2 i.castSucc j.castSucc = 0

def HasConstantBoundaryAngle (g : ProductMetric (M := M)) (θ : ℝ) : Prop :=
  ∀ x ∈ surfaceModel.boundary M, ∀ t : ℝ,
    let p := (x, t)
    let chartD : E →L[ℝ] E := mfderiv surfaceModel (modelWithCornersSelf ℝ E)
      (extChartAt surfaceModel x) x
    ∃ (N B : TangentSpace productModel p),
      0 < N.2 ∧ g.inner p N N = 1 ∧
      (∀ a : Q, a.2 = 0 → g.inner p N a = 0) ∧
      (chartD B.1) 0 < 0 ∧ g.inner p B B = 1 ∧
      (∀ a : Q, (chartD a.1) 0 = 0 → g.inner p B a = 0) ∧
      g.inner p N B = Real.cos θ

end

theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M],
      IsOrientable (M := M) → ∀ g : SurfaceMetric (M := M),
      ∃ metrics : ℝ → ProductMetric (M := M),
        (∀ θ : ℝ, 0 < θ → θ < Real.pi →
          HasTotallyGeodesicSlices (metrics θ) ∧ HasConstantBoundaryAngle (metrics θ) θ) ∧
        ∀ (p : M × ℝ) (a b : Q),
          (metrics (Real.pi / 2)).inner p a b = g.inner p.1 a.1 b.1 + a.2 * b.2 := by
  sorry

end

end OMA.S_mo_333343
