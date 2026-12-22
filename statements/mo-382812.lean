import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Covering hyperbolic manifolds by round balls

Source: https://mathoverflow.net/questions/382812/covering-hyperbolic-manifolds-by-round-balls
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The target states the uniform bound asked for in all dimensions at least
three. The author suggests that a three-dimensional counterexample may
exist. A round ball is a ball for the ambient Riemannian length distance,
with a centered Riemannian isometry from a ball in the Poincaré model.
The covering by these open balls also gives the local hyperbolic metric.
Volume is specified by its Riemannian density in each chart.
-/

namespace OMA.S_mo_382812

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

universe u

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
  [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (E n) (TangentSpace (𝓡 n) (M := M))

def riemannBall (g : SmoothMetric (n := n) (M := M)) (p : M) (R : ℝ) : Set M :=
  letI : RiemannianBundle (TangentSpace (𝓡 n) (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (E n) (TangentSpace (𝓡 n) (M := M)) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  EMetric.ball p (ENNReal.ofReal R)

def IsRoundBall (g : SmoothMetric (n := n) (M := M)) (p : M) (R : ℝ) : Prop :=
  0 < R ∧
  let B := Metric.ball (0 : E n) ((Real.exp R - 1) / (Real.exp R + 1))
  ∃ f : E n → M, f 0 = p ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ f B ∧
    BijOn f B (riemannBall g p R) ∧
    ∀ x ∈ B, ∀ v w : E n,
      let D := mfderivWithin (𝓡 n) (𝓡 n) f B x
      g.inner (f x) (D v) (D w) = (4 / (1 - ‖x‖ ^ 2) ^ 2) * inner ℝ v w

def CoveredByRoundBalls (g : SmoothMetric (n := n) (M := M)) (m : ℕ) : Prop :=
  ∃ (p : Fin m → M) (R : Fin m → ℝ), (∀ i, IsRoundBall g (p i) (R i)) ∧
    ∀ x : M, ∃ i, x ∈ riemannBall g (p i) (R i)

def volumeDensity (g : SmoothMetric (n := n) (M := M)) (p : M) (z : E n) : ℝ :=
  let c := extChartAt (𝓡 n) p
  let D := mfderiv (𝓡 n) (𝓡 n) c.symm z
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    g.inner (c.symm z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))
  Real.sqrt G.det

def IsRiemannianVolume [MeasurableSpace M] (g : SmoothMetric (n := n) (M := M)) (μ : Measure M) :
    Prop :=
  ∀ p : M,
    let c := extChartAt (𝓡 n) p
    Measure.map c (μ.restrict c.source) =
      (volume.restrict c.target).withDensity (fun z => ENNReal.ofReal (volumeDensity g p z))

end

theorem main :
    ∃ V : ℕ → ℕ → ℝ, ∀ n m : ℕ, 3 ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
        [ConnectedSpace M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
        [MeasurableSpace M] [BorelSpace M]
        (g : SmoothMetric (n := n) (M := M)) (μ : Measure M),
        IsRiemannianVolume g μ → CoveredByRoundBalls g m → μ univ ≤ ENNReal.ofReal (V n m) := by
  sorry

end

end OMA.S_mo_382812
