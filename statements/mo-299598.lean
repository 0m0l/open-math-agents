import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Certain limits of normal completely positive idempotents

Source: https://mathoverflow.net/questions/299598

The maps act on all bounded operators on an arbitrary complex Hilbert space.
Normality means ultraweak continuity. The convergence of the compositions is
pointwise strong operator convergence. The post leaves the cluster-point
topology implicit. We use pointwise weak operator cluster points along the
sequence at infinity. On bounded families this is the relative BW-topology
used for boundary expectations by Jankowski, Markiewicz and Powers
(https://arxiv.org/abs/1106.2304, Theorem 3.2). A factor has scalar center,
and it is of type I
exactly when it contains a nonzero minimal projection, equivalently a
projection whose corner consists of scalar multiples of that projection.
-/

namespace OMA.S_mo_299598

open Filter
open scoped ComplexOrder InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded operators on the Hilbert space. -/
abbrev Operators (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H

/-- The topology induced by the vector series that represent trace-class functionals. -/
noncomputable abbrev ultraweakTopology : TopologicalSpace (Operators H) :=
  ⨅ (x : ℕ → H) (y : ℕ → H)
    (_ : Summable fun i => ‖x i‖ ^ 2) (_ : Summable fun i => ‖y i‖ ^ 2),
    TopologicalSpace.induced (fun A : Operators H => ∑' i, ⟪x i, A (y i)⟫_ℂ)
      inferInstance

/-- A normal map of bounded operators is ultraweakly continuous. -/
def Normal (L : Operators H →L[ℂ] Operators H) : Prop :=
  @Continuous _ _ ultraweakTopology ultraweakTopology L

/-- Positivity of a block operator on a finite Hilbert direct sum, tested by its quadratic form. -/
def MatrixPositive {k : ℕ} (A : Fin k → Fin k → Operators H) : Prop :=
  ∀ x : Fin k → H, 0 ≤ ∑ i, ∑ j, ⟪x i, A i j (x j)⟫_ℂ

/-- Complete positivity tested on all finite square matrix amplifications. -/
def CP (L : Operators H →L[ℂ] Operators H) : Prop :=
  ∀ (k : ℕ) (A : Fin k → Fin k → Operators H),
    MatrixPositive A → MatrixPositive (fun i j => L (A i j))

/-- The Neumann series in the normed algebra of bounded linear maps on the operator space. -/
noncomputable def resolvent (L : Operators H →L[ℂ] Operators H) :
    Operators H →L[ℂ] Operators H :=
  ∑' j : ℕ, L ^ j

/-- A cluster point in the topology of pointwise weak operator convergence. -/
def PointwiseWeakCluster (L : ℕ → Operators H →L[ℂ] Operators H)
    (P : Operators H →L[ℂ] Operators H) : Prop :=
  ∃ F : Filter ℕ, F.NeBot ∧ F ≤ atTop ∧
    ∀ (A : Operators H) (x y : H),
      Tendsto (fun n => ⟪x, L n A y⟫_ℂ) F (𝓝 ⟪x, P A y⟫_ℂ)

/-- A von Neumann algebra is a factor if its center consists of scalar operators. -/
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  (1 : Operators H) ≠ 0 ∧
    ∀ A ∈ M, (∀ B ∈ M, Commute A B) → ∃ z : ℂ, A = z • (1 : Operators H)

/-- The minimal-projection characterization of type I for a factor. -/
def HasMinimalProjection (M : VonNeumannAlgebra H) : Prop :=
  ∃ p ∈ M, p ≠ (0 : Operators H) ∧ IsStarProjection p ∧
    ∀ A ∈ M, ∃ z : ℂ, p * A * p = z • p

/-- The proposed implication for the range of a cluster point. -/
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ℕ → Operators H →L[ℂ] Operators H) (P : Operators H →L[ℂ] Operators H)
    (M : VonNeumannAlgebra H),
    (∀ n, Normal (L n) ∧ CP (L n) ∧ ‖L n‖ < 1) →
    (∀ (m : ℕ) (A : Operators H) (x : H),
      Tendsto (fun n => L n (L m A) x) atTop (𝓝 (L m A x))) →
    (∀ m n : ℕ, m < n → CP (resolvent (L n) - resolvent (L m))) →
    PointwiseWeakCluster L P →
    Set.range P = (M : Set (Operators H)) →
    IsFactor M →
    HasMinimalProjection M := by
  sorry

end OMA.S_mo_299598
