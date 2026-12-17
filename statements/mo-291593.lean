import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# MathOverflow 291593

Source: https://mathoverflow.net/questions/291593
Title: Does the orbital function divided by the volume of a ball decrease?
Author: user50806

Let `M` be a Cartan-Hadamard `n`-manifold (`n ≥ 1`) with Riemannian distance and Riemannian volume
measure `μ`, and let `Γ ≤ (M ≃ᵢ M)` be a finitely generated discrete subgroup of isometries of `M`.
Is the volume-normalized orbital counting function `N_Γ(x, ρ) / V(x, ρ)` eventually
quasi-decreasing in `ρ` for every basepoint `x ∈ M`?
-/

namespace OMA.S_mo_291593

open MeasureTheory Bundle
open scoped Manifold ContDiff Bundle

/-- A vector field on a smooth `n`-manifold is `C^∞` as a section of the tangent bundle. -/
def IsSmoothVectorField (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
    (fun x : M => (X x : TangentBundle (𝓡 n) M))

/-- The Riemann curvature operator `R(X, Y) Z = ∇_X(∇_Y Z) - ∇_Y(∇_X Z) - ∇_{[X, Y]} Z`. -/
noncomputable def riemannCurvature (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  cov (fun y => cov Z y (Y y)) x (X x) -
    cov (fun y => cov Z y (X y)) x (Y x) -
    cov Z x (VectorField.mlieBracket (𝓡 n) X Y x)

/-- Nonpositive sectional curvature: there exists a metric-compatible, torsion-free connection
(the Levi-Civita connection) with `⟪R(X, Y) Y, X⟫_x ≤ 0` for all smooth vector fields `X, Y`. -/
def HasNonposSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _),
    (cov.IsMetricCompatible ∧ cov.torsion = 0) ∧
    ∀ (X Y : (x : M) → TangentSpace (𝓡 n) x),
      IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ x : M,
        @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ≤ 0

/-- A Cartan-Hadamard `n`-manifold is a complete, connected, simply connected smooth Riemannian
`n`-manifold of nonpositive sectional curvature. -/
def IsCartanHadamardManifold (n : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    [IsRiemannianManifold (𝓡 n) M] : Prop :=
  ConnectedSpace M ∧ SimplyConnectedSpace M ∧ CompleteSpace M ∧ HasNonposSectionalCurvature n M

/-- The Riemannian volume measure on an `n`-dimensional Riemannian manifold `M`, characterized in
every atlas chart `e` by the density `√(det (g_{i j}))` with respect to Lebesgue measure. -/
def IsRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    μ s = ∫⁻ y in e '' s,
      ENNReal.ofReal (Real.sqrt ((Matrix.of fun i j : Fin n =>
        @inner ℝ (TangentSpace (𝓡 n) (e.symm y)) _
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single j 1))).det))

/-- A subgroup `Γ ≤ (M ≃ᵢ M)` is discrete if it acts properly discontinuously on `M`: for all
compact `K, L ⊆ M`, only finitely many `γ ∈ Γ` satisfy `(γ '' K ∩ L).Nonempty`. -/
def IsDiscreteIsometrySubgroup {M : Type*} [MetricSpace M] (Γ : Subgroup (M ≃ᵢ M)) : Prop :=
  ∀ ⦃K L : Set M⦄, IsCompact K → IsCompact L → {γ : Γ | (⇑γ.1 '' K ∩ L).Nonempty}.Finite

/-- The orbital counting function `N_Γ(x, ρ) = #{γ ∈ Γ : dist x (γ x) ≤ ρ}`. -/
noncomputable def orbitalCount {M : Type*} [MetricSpace M]
    (Γ : Subgroup (M ≃ᵢ M)) (x : M) (ρ : ℝ) : ℕ :=
  Set.ncard {γ : Γ | dist x (γ.1 x) ≤ ρ}

/-- The Riemannian open-ball volume `V(x, ρ) = μ(B(x, ρ))`. -/
noncomputable def ballVolume {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (x : M) (ρ : ℝ) : ℝ :=
  (μ (Metric.ball x ρ)).toReal

/-- MathOverflow 291593 (`user50806`): is the volume-normalized orbital counting function
`N_Γ(x, ρ) / V(x, ρ)` of every (finitely generated) discrete isometry subgroup `Γ` of every
Cartan-Hadamard `n`-manifold `M` eventually quasi-decreasing? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : M → Type _)]
        [IsRiemannianManifold (𝓡 n) M]
        [MeasurableSpace M] [BorelSpace M],
        IsCartanHadamardManifold n M →
        ∀ (μ : Measure M), IsRiemannianVolume n M μ →
        ∀ (Γ : Subgroup (M ≃ᵢ M)), IsDiscreteIsometrySubgroup Γ → Group.FG Γ →
        ∀ x : M, ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∃ C : ℝ, 0 < C ∧
          ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₀ ≤ ρ₁ → ρ₁ ≤ ρ₂ →
            (orbitalCount Γ x ρ₂ : ℝ) / ballVolume μ x ρ₂ ≤
              C * ((orbitalCount Γ x ρ₁ : ℝ) / ballVolume μ x ρ₁) := by
  sorry

end OMA.S_mo_291593
