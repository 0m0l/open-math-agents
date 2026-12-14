import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Scaling nonvanishing for isometries under a Ricci lower bound

Source: Jiayin Pan and Xiaochun Rong, *Ricci curvature and isometric actions with
scaling nonvanishing property*, Conjecture 0.7 and Definition 0.6,
https://arxiv.org/html/1808.02329.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_1808_02329

open Bundle Manifold MeasureTheory
open scoped BigOperators ContDiff

universe u

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Model (n : ℕ) := 𝓘(ℝ, Coordinates n)

variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

abbrev SmoothMetric (n : ℕ) (M : Type u) [MetricSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (Model n) ∞ M] :=
  ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n)
    (fun x : M => TangentSpace (Model n) x)

/-- The metric tensor in the coordinates of the chart centered at p.
It is used on the open target of the chart. -/
def metricComponents (g : SmoothMetric n M) (p : M) (x : Coordinates n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let c := extChartAt (Model n) p
  let d := mfderiv (Model n) (Model n) c.symm x
  fun i j => g.inner (c.symm x) (d (EuclideanSpace.single i 1)) (d (EuclideanSpace.single j 1))

/-- Partial derivative in the i-th coordinate direction. -/
def coordinateDeriv (i : Fin n) (f : Coordinates n → ℝ) (x : Coordinates n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Levi-Civita Christoffel symbols, with upper index k. -/
def christoffel (g : SmoothMetric n M) (p : M) (x : Coordinates n)
    (k i j : Fin n) : ℝ :=
  let G := metricComponents g p
  (1 / 2) * ∑ l, ((G x)⁻¹) k l *
    (coordinateDeriv i (fun y => G y j l) x + coordinateDeriv j (fun y => G y i l) x -
      coordinateDeriv l (fun y => G y i j) x)

/-- Components of the Ricci tensor in the same chart, with the sign convention
that a round sphere has positive Ricci curvature. -/
def ricciComponents (g : SmoothMetric n M) (p : M) (x : Coordinates n)
    (i j : Fin n) : ℝ :=
  ∑ k, (coordinateDeriv k (fun y => christoffel g p y k i j) x -
    coordinateDeriv j (fun y => christoffel g p y k i k) x +
    ∑ l, (christoffel g p x k k l * christoffel g p x l i j -
      christoffel g p x k j l * christoffel g p x l i k))

def HasRicciLowerBound (g : SmoothMetric n M) (K : ℝ) : Prop :=
  ∀ (p : M) (v : Coordinates n),
    let x := extChartAt (Model n) p p
    K * (∑ i, ∑ j, metricComponents g p x i j * v i * v j) ≤
      ∑ i, ∑ j, ricciComponents g p x i j * v i * v j

/-- Compatibility of the ambient metric and the intrinsic distance of g. -/
def HasRiemannianDistance (g : SmoothMetric n M) : Prop :=
  letI : RiemannianBundle (fun x : M => TangentSpace (Model n) x) :=
    ⟨g.toRiemannianMetric⟩
  IsRiemannianManifold (Model n) M

/-- Riemannian volume of a unit ball, using Hausdorff measure normalized to
give the usual Lebesgue volume of the Euclidean unit ball in dimension n. -/
def unitBallVolume (n : ℕ) {M : Type u} [MetricSpace M] (p : M) : ℝ :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let B := Metric.ball (0 : Coordinates n) 1
  (Measure.hausdorffMeasure (n : ℝ) (Metric.ball p 1)).toReal *
    ((volume B).toReal / (Measure.hausdorffMeasure (n : ℝ) B).toReal)

/-- The displacement supremum over the open ball with radius r about p. -/
def displacement {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) (p : M) (r : ℝ) : ℝ :=
  sSup ((fun q => dist (f q) q) '' Metric.ball p r)

theorem main :
    ∀ (n : ℕ) (v : ℝ), 0 < v →
    ∃ Φ : ℝ → ℝ, (∀ δ > 0, 0 < Φ δ) ∧
      ∀ (M : Type u) [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
        [SecondCountableTopology M] [ChartedSpace (Coordinates n) M] [IsManifold (Model n) ∞ M]
        (g : SmoothMetric n M), HasRiemannianDistance g →
        HasRicciLowerBound g (1 - (n : ℝ)) →
        ∀ (p : M), v ≤ unitBallVolume n p →
          ∀ (f : M ≃ᵢ M) (δ s : ℝ), 0 < δ → 0 < s → s ≤ 1 →
            δ ≤ displacement f p s / s →
            ∀ r : ℝ, 0 < r → r ≤ s → Φ δ ≤ displacement f p r / r := by
  sorry

end

end OMA.S_arxiv_1808_02329
