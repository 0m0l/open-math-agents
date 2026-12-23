import Mathlib.Analysis.Analytic.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Time analyticity of the Dirichlet-to-Neumann map

Source: https://mathoverflow.net/questions/458801/dirichlet-to-neumann-map-is-analytic
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The parameter interval is open. Analytic dependence of the smooth metrics
uses local Taylor series in the smooth topology, including all spatial
derivatives on compact subsets of the extended charts.

The trace space is the completion of smooth traces with their quotient
H¹ norm (the trace theorem). Its continuous dual represents H^{-1/2}
using the surface measure of a fixed reference metric. Green's identity
characterizes the Neumann operator on the dense subspace of smooth traces.
The boundary test function in that identity absorbs the ratio of reference
to current surface densities, so the operator represents the outward
normal derivative with respect to the fixed dual pairing.
-/

namespace OMA.S_mo_458801

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Manifold

universe u v

noncomputable section

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

section Geometry

variable {k : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]

abbrev MetricTensor :=
  ContMDiffRiemannianMetric (𝓡∂ (k + 1)) ∞ (E k)
    (TangentSpace (𝓡∂ (k + 1)) (M := M))

def chartMetric (g : MetricTensor (k := k) (M := M)) (p : M) (z : E k) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let c := extChartAt (𝓡∂ (k + 1)) p
  let D := mfderivWithin (𝓡 (k + 1)) (𝓡∂ (k + 1)) c.symm c.target z
  fun i j => g.inner (c.symm z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def volumeDensity (g : MetricTensor (k := k) (M := M)) (p : M) (z : E k) : ℝ :=
  Real.sqrt (chartMetric g p z).det

def boundaryDensity (g : MetricTensor (k := k) (M := M)) (p : M) : ℝ :=
  let G := chartMetric g p (extChartAt (𝓡∂ (k + 1)) p p)
  Real.sqrt (G.submatrix Fin.succ Fin.succ).det

def IsVolume [MeasurableSpace M] (g : MetricTensor (k := k) (M := M)) (μ : Measure M) : Prop :=
  ∀ p : M,
    let c := extChartAt (𝓡∂ (k + 1)) p
    Measure.map c (μ.restrict c.source) =
      (volume.restrict c.target).withDensity (fun z => ENNReal.ofReal (volumeDensity g p z))

def IsAnalyticFamily (J : Set ℝ) (g : ℝ → MetricTensor (k := k) (M := M)) : Prop :=
  ∀ t₀ ∈ J, ∃ r : ℝ, 0 < r ∧ ∀ (p : M) (i j : Fin (k + 1)),
    let s := (extChartAt (𝓡∂ (k + 1)) p).target
    ∃ a : ℕ → E k → ℝ, (∀ m, ContDiffOn ℝ ∞ (a m) s) ∧
    ∀ t ∈ J ∩ Metric.ball t₀ r, ∀ d : ℕ, ∀ K ⊆ s, IsCompact K →
      TendstoUniformlyOn
        (fun N z => ∑ m ∈ Finset.range N,
          (t - t₀) ^ m • iteratedFDerivWithin ℝ d (a m) s z)
        (iteratedFDerivWithin ℝ d (fun z => chartMetric (g t) p z i j) s) atTop K

def dualMetric (g : MetricTensor (k := k) (M := M)) (f h : M → ℝ) (p : M) : ℝ :=
  let c := extChartAt (𝓡∂ (k + 1)) p
  let z := c p
  let df := fderivWithin ℝ (f ∘ c.symm) c.target z
  let dh := fderivWithin ℝ (h ∘ c.symm) c.target z
  ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ((chartMetric g p z)⁻¹) i j *
    df (EuclideanSpace.single i 1) * dh (EuclideanSpace.single j 1)

def dirichletForm [MeasurableSpace M] (μ : Measure M)
    (g₀ g : MetricTensor (k := k) (M := M)) (f h : M → ℝ) : ℝ :=
  ∫ p, (volumeDensity g p (extChartAt (𝓡∂ (k + 1)) p p) /
    volumeDensity g₀ p (extChartAt (𝓡∂ (k + 1)) p p)) * dualMetric g f h p ∂μ

abbrev Smooth (f : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ (k + 1)) (modelWithCornersSelf ℝ ℝ) ∞ f

def SameBoundary (f h : M → ℝ) : Prop :=
  EqOn f h ((𝓡∂ (k + 1)).boundary M)

def IsTraceCompletion [MeasurableSpace M] (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M)
    {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] (tr : (M → ℝ) → H) : Prop :=
  Dense (tr '' {f | Smooth (k := k) f}) ∧
  (∀ (f h : M → ℝ), Smooth (k := k) f → Smooth (k := k) h → tr (f + h) = tr f + tr h) ∧
  (∀ (c : ℝ) (f : M → ℝ), Smooth (k := k) f → tr (c • f) = c • tr f) ∧
  ∀ f : M → ℝ, Smooth (k := k) f →
    ‖tr f‖ = sInf {a : ℝ | ∃ h : M → ℝ, Smooth (k := k) h ∧ SameBoundary (k := k) h f ∧
      a = Real.sqrt (∫ p, (h p) ^ 2 + dualMetric g₀ h h p ∂μ)}

def IsNeumannOperator [MeasurableSpace M] (μ : Measure M) (g₀ g : MetricTensor (k := k) (M := M))
    {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (tr : (M → ℝ) → H) (D : H →L[ℝ] (H →L[ℝ] ℝ)) : Prop :=
  ∀ f : M → ℝ, Smooth (k := k) f → ∃ u : M → ℝ, Smooth (k := k) u ∧ SameBoundary (k := k) u f ∧
    (∀ w : M → ℝ, Smooth (k := k) w → SameBoundary (k := k) w 0 → dirichletForm μ g₀ g u w = 0) ∧
    ∀ v : M → ℝ, Smooth (k := k) v → ∃ w : M → ℝ, Smooth (k := k) w ∧
      (∀ p ∈ (𝓡∂ (k + 1)).boundary M, w p = (boundaryDensity g₀ p / boundaryDensity g p) * v p) ∧
      D (tr f) (tr v) = dirichletForm μ g₀ g u w

end Geometry

theorem main :
    ∀ (k : ℕ), 0 < k → ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
      [IsManifold (𝓡∂ (k + 1)) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (J : Set ℝ), IsOpen J → Convex ℝ J →
      ∀ (g : ℝ → MetricTensor (k := k) (M := M)), IsAnalyticFamily J g →
      ∀ (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M), IsVolume g₀ μ →
      ∀ (H : Type v) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (tr : (M → ℝ) → H), IsTraceCompletion g₀ μ tr →
      ∃ D : ℝ → H →L[ℝ] (H →L[ℝ] ℝ),
        (∀ t ∈ J, IsNeumannOperator μ g₀ (g t) tr (D t)) ∧
        ∀ f : H, AnalyticOnNhd ℝ (fun t => D t f) J := by
  sorry

end

end OMA.S_mo_458801
