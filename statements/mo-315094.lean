import Mathlib

/-!
# Orthonormal vector fields on a Riemannian manifold
Source: https://mathoverflow.net/questions/315094

The two questions ask whether a compact Riemannian manifold of Euler characteristic zero
always admits a nowhere-zero section pulling back the Sasaki metric to the base metric, and
whether a section pulling back that metric to a constant multiple of the base metric always
has geodesible trajectories off its zero set.

We use isometrically embedded models of finite-dimensional smooth Riemannian manifolds
(Nash's smooth isometric embedding theorem). The metric is the induced metric.
The vertical part of the section differential for the Sasaki splitting is the derivative of
the ambient vector field projected onto the tangent space. The horizontal part is the
identity. Euler characteristic is computed by a finite cellular filtration, using additivity
of compactly supported Euler characteristic and its value `(-1)^d` on an open `d`-cell.
A geodesible field has a smooth one-form positive on the field whose exterior derivative
annihilates the field. This condition is also sufficient, by the unit-field metric
characterization of geodesibility. The one-form is represented using the ambient dual bundle.
-/

namespace OMA.S_mo_315094

open scoped Manifold ContDiff
open Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def EulerZero (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (k : ℕ) (d : Fin k → ℕ) (cell : Fin k → Set M),
    (∀ i, Nonempty (Space (d i) ≃ₜ cell i)) ∧
    (univ : Set (Fin k)).PairwiseDisjoint cell ∧
    (⋃ i, cell i) = univ ∧
    (∀ i, IsClosed (⋃ j : Fin k, ⋃ (_ : j ≤ i), cell j)) ∧
    (∑ i, (-1 : ℤ) ^ d i) = 0

section Geometry

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Space n) M]

noncomputable def Inclusion (f : M → Space k) (p : M) :
    TangentSpace (𝓡 n) p →L[ℝ] Space k :=
  mfderiv (𝓡 n) 𝓘(ℝ, Space k) f p

def Embedded (f : M → Space k) : Prop :=
  Topology.IsEmbedding f ∧ ContMDiff (𝓡 n) 𝓘(ℝ, Space k) ∞ f ∧
    ∀ p, Function.Injective (Inclusion (n := n) f p)

def SmoothField (f : M → Space k) (X : M → Space k) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ, Space k) ∞ X ∧ ∀ p, X p ∈ (Inclusion (n := n) f p).range

/-- For Sasaki pullback equal to the base metric, the vertical component vanishes. -/
def Orthonormal (f : M → Space k) (X : M → Space k) : Prop :=
  ∀ p (u v : TangentSpace (𝓡 n) p),
    inner ℝ (Inclusion (n := n) X p u) (Inclusion (n := n) f p v) = 0

def Generalized (f : M → Space k) (X : M → Space k) : Prop :=
  ∃ c : ℝ, ∀ p, ∃ V : TangentSpace (𝓡 n) p → Space k,
    (∀ u, V u ∈ (Inclusion (n := n) f p).range) ∧
    (∀ u v, inner ℝ (Inclusion (n := n) X p u - V u) (Inclusion (n := n) f p v) = 0) ∧
    ∀ u v, inner ℝ (Inclusion (n := n) f p u) (Inclusion (n := n) f p v) + inner ℝ (V u) (V v) =
      c * inner ℝ (Inclusion (n := n) f p u) (Inclusion (n := n) f p v)

noncomputable def CovectorDerivative (α : M → (Space k →L[ℝ] ℝ)) (p : M) :
    TangentSpace (𝓡 n) p →L[ℝ] (Space k →L[ℝ] ℝ) :=
  mfderiv (𝓡 n) 𝓘(ℝ, Space k →L[ℝ] ℝ) α p

def Geodesible (f X : M → Space k) : Prop :=
  ∃ α : M → (Space k →L[ℝ] ℝ),
    ContMDiffOn (𝓡 n) 𝓘(ℝ, Space k →L[ℝ] ℝ) ∞ α {p | X p ≠ 0} ∧
    (∀ p, X p ≠ 0 → 0 < α p (X p)) ∧
    ∀ p, X p ≠ 0 → ∀ u v : TangentSpace (𝓡 n) p, Inclusion (n := n) f p u = X p →
      (CovectorDerivative (n := n) α p u) (Inclusion (n := n) f p v) =
      (CovectorDerivative (n := n) α p v) (X p)

end Geometry

def FirstQuestion : Prop :=
  ∀ (n k : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] (f : M → Space k),
    Embedded (n := n) f → EulerZero M →
    ∃ X : M → Space k, SmoothField (n := n) f X ∧ Orthonormal (n := n) f X ∧ ∀ p, X p ≠ 0

def OrdinarySecondQuestion : Prop :=
  ∀ (n k : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M] (f X : M → Space k),
    Embedded (n := n) f → SmoothField (n := n) f X → Orthonormal (n := n) f X →
    Geodesible (n := n) f X

def SecondQuestion : Prop :=
  ∀ (n k : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M] (f X : M → Space k),
    Embedded (n := n) f → SmoothField (n := n) f X → Generalized (n := n) f X → Geodesible (n := n) f X

theorem main : ¬ FirstQuestion ∧ OrdinarySecondQuestion ∧ ¬ SecondQuestion := by
  sorry

end OMA.S_mo_315094
