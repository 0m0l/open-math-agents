import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Covering.Basic

/-!
# Curvature of locally homogeneous Hermitian metrics with Bismut parallel torsion

Fabio Podestà and Fangyang Zheng, Conjectures 1.6 and 6.8,
https://arxiv.org/abs/2310.14002. The Bismut connection is given in holomorphic
coordinates as the metric and complex connection with totally skew torsion.
A Kähler de Rham factor is expressed by a global Hermitian product on the
simply connected cover, allowing a complementary factor of dimension zero.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2310_14002

open Set
open scoped Manifold ContDiff

universe u v w

abbrev Coordinates (n : ℕ) := Fin n → ℂ
noncomputable abbrev ComplexModel (n : ℕ) := 𝓘(ℂ, Coordinates n)
noncomputable abbrev RealModel (n : ℕ) := 𝓘(ℝ, Coordinates n)
abbrev BilinearForm (n : ℕ) := Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ
abbrev Connection (n : ℕ) :=
  Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] Coordinates n
abbrev MetricData (n : ℕ) (M : Type u) := M → Coordinates n → BilinearForm n

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

def J (v : Coordinates n) : Coordinates n := Complex.I • v

def transitionDerivative (a b x : M) : Coordinates n →L[ℝ] Coordinates n :=
  fderiv ℝ (fun z => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm z))
    (chartAt (Coordinates n) a x)

def IsHermitianMetric (g : MetricData n M) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (g a) (chartAt (Coordinates n) a).target ∧
    ∀ z ∈ (chartAt (Coordinates n) a).target, ∀ u v : Coordinates n,
      g a z u v = g a z v u ∧ g a z (J u) (J v) = g a z u v ∧
      (u ≠ 0 → 0 < g a z u u)) ∧
  ∀ (a b x : M), x ∈ (chartAt (Coordinates n) a).source →
    x ∈ (chartAt (Coordinates n) b).source → ∀ u v : Coordinates n,
    g a (chartAt (Coordinates n) a x) u v =
      g b (chartAt (Coordinates n) b x)
        (transitionDerivative a b x u) (transitionDerivative a b x v)

def fundamentalForm (g : Coordinates n → BilinearForm n) (z u v : Coordinates n) : ℝ :=
  g z (J u) v

def exteriorDerivative (g : Coordinates n → BilinearForm n) (z u v w : Coordinates n) : ℝ :=
  fderiv ℝ (fun y => fundamentalForm g y v w) z u -
    fderiv ℝ (fun y => fundamentalForm g y u w) z v +
      fderiv ℝ (fun y => fundamentalForm g y u v) z w

/-- Local coefficients for the Hermitian connection of alternating torsion. -/
def IsBismutConnection (U : Set (Coordinates n)) (g : Coordinates n → BilinearForm n)
    (Γ : Connection n) : Prop :=
  ContDiffOn ℝ ∞ Γ U ∧ ∀ z ∈ U, ∀ u v w : Coordinates n,
    fderiv ℝ (fun y => g y v w) z u = g z (Γ z u v) w + g z v (Γ z u w) ∧
      Γ z u (J v) = J (Γ z u v) ∧
      g z (Γ z u v - Γ z v u) w = g z (Γ z v w - Γ z w v) u

def curvature (Γ : Connection n) (z u v w : Coordinates n) : Coordinates n :=
  fderiv ℝ (fun y => Γ y v w) z u - fderiv ℝ (fun y => Γ y u w) z v +
    Γ z u (Γ z v w) - Γ z v (Γ z u w)

def torsion (Γ : Connection n) (z u v : Coordinates n) : Coordinates n :=
  Γ z u v - Γ z v u

def ParallelTorsion (U : Set (Coordinates n)) (Γ : Connection n) : Prop :=
  ∀ z ∈ U, ∀ p u v : Coordinates n,
    fderiv ℝ (fun y => torsion Γ y u v) z p + Γ z p (torsion Γ z u v) =
      torsion Γ z (Γ z p u) v + torsion Γ z u (Γ z p v)

def ParallelCurvature (U : Set (Coordinates n)) (Γ : Connection n) : Prop :=
  ∀ z ∈ U, ∀ p u v w : Coordinates n,
    fderiv ℝ (fun y => curvature Γ y u v w) z p + Γ z p (curvature Γ z u v w) =
      curvature Γ z (Γ z p u) v w + curvature Γ z u (Γ z p v) w +
        curvature Γ z u v (Γ z p w)

def IsBTP (g : MetricData n M) : Prop :=
  ∀ a, let U := (chartAt (Coordinates n) a).target
    ∃ Γ : Connection n, IsBismutConnection U (g a) Γ ∧ ParallelTorsion U Γ

def IsBAS (g : MetricData n M) : Prop :=
  ∀ a, let U := (chartAt (Coordinates n) a).target
    ∃ Γ : Connection n,
      IsBismutConnection U (g a) Γ ∧ ParallelTorsion U Γ ∧ ParallelCurvature U Γ

def atPoint (g : MetricData n M) (x : M) : BilinearForm n :=
  g x (chartAt (Coordinates n) x x)

variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Coordinates n) Y]

def IsHolomorphicLocalIsometry (f : M → Y) (g : MetricData n M)
    (h : MetricData n Y) : Prop :=
  MDifferentiable (ComplexModel n) (ComplexModel n) f ∧
  ∀ x : M, ∀ p q : Coordinates n,
    atPoint g x p q = atPoint h (f x)
      (mfderiv (ComplexModel n) (ComplexModel n) f x p)
      (mfderiv (ComplexModel n) (ComplexModel n) f x q)

def IsHomogeneous (g : MetricData n M) : Prop :=
  ∀ x y : M, ∃ e : M ≃ M, e x = y ∧
    IsHolomorphicLocalIsometry e g g ∧
    MDifferentiable (ComplexModel n) (ComplexModel n) e.symm

/-- A positive-dimensional Kähler factor in a global Hermitian product. -/
def HasKahlerFactor (g : MetricData n M) : Prop :=
  ∃ k l : ℕ, 0 < k ∧ k + l = n ∧
    ∃ (P Q : Type w) (topP : TopologicalSpace P) (topQ : TopologicalSpace Q),
      letI := topP
      letI := topQ
      ∃ (chartsP : ChartedSpace (Coordinates k) P) (chartsQ : ChartedSpace (Coordinates l) Q),
        letI := chartsP
        letI := chartsQ
        T2Space P ∧ T2Space Q ∧ SecondCountableTopology P ∧ SecondCountableTopology Q ∧
        IsManifold (ComplexModel k) ω P ∧ IsManifold (ComplexModel l) ω Q ∧
        ∃ (gP : MetricData k P) (gQ : MetricData l Q) (e : M ≃ P × Q),
          IsHermitianMetric gP ∧ IsHermitianMetric gQ ∧
          (∀ a, ∀ z ∈ (chartAt (Coordinates k) a).target, ∀ u v w : Coordinates k,
            exteriorDerivative (gP a) z u v w = 0) ∧
          MDifferentiable (ComplexModel n) ((ComplexModel k).prod (ComplexModel l)) e ∧
          MDifferentiable ((ComplexModel k).prod (ComplexModel l)) (ComplexModel n) e.symm ∧
          ∀ x : M, ∀ u v : Coordinates n,
            let dP := mfderiv (ComplexModel n) (ComplexModel k) (fun y => (e y).1) x
            let dQ := mfderiv (ComplexModel n) (ComplexModel l) (fun y => (e y).2) x
            atPoint g x u v =
              atPoint gP (e x).1 (dP u) (dP v) + atPoint gQ (e x).2 (dQ u) (dQ v)

/-- The group is real Lie, and its left translations are holomorphic isometries. -/
def IsLeftInvariantLieGroup (g : MetricData n M) : Prop :=
  ∃ group : Group M,
    letI := group
    ContMDiff ((RealModel n).prod (RealModel n)) (RealModel n) ∞
      (fun xy : M × M => xy.1 * xy.2) ∧
    ContMDiff (RealModel n) (RealModel n) ∞ (fun x : M => x⁻¹) ∧
    ∀ a : M, IsHolomorphicLocalIsometry (fun x => a * x) g g

/-- Podestà–Zheng's conjecture, including both alternatives on the universal cover. -/
theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold (ComplexModel n) ω M],
    ∀ (g : MetricData n M), IsHermitianMetric g → IsBTP g →
    ∀ (U : Type v) [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
      [SimplyConnectedSpace U] [ChartedSpace (Coordinates n) U] [IsManifold (ComplexModel n) ω U],
    ∀ (h : MetricData n U) (p : U → M),
      IsHermitianMetric h → IsCoveringMap p → Function.Surjective p →
      IsHolomorphicLocalIsometry p h g → IsHomogeneous h → ¬ HasKahlerFactor.{v, w} h →
      ((∀ x : M, Finite (FundamentalGroup M x)) ∨ IsLeftInvariantLieGroup h) →
      IsBAS g := by
  sorry

end

end OMA.S_arxiv_2310_14002
