import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Regularization for a subdifferential plus an unbounded monotone operator

This states the concrete case singled out in the question. Operators on a
real Hilbert space are represented by their graphs, allowing a multivalued
subdifferential. A proper lower semicontinuous convex function takes extended
real values, with convexity imposed on its real epigraph. Its subgradients
are the slopes of global affine minorants at points of finite value. The
linear operator has a submodule domain and is unbounded in the ambient
Hilbert norm. The sum is defined on their common domain and is assumed
maximal among monotone graphs.

The generalized solution is the continuous integral solution of the forced
evolution for the maximal monotone sum. The integral inequality is tested
against each point of the graph and each forward time interval. The integrand
is continuous there by continuity of the trajectory and absolute continuity
of the forcing. The initial value lies in the domain of the sum, as in the
question. The conclusion uses Lebesgue almost-everywhere membership in that
domain at positive times.

Source question on [MathOverflow](https://mathoverflow.net/questions/511610).
-/

namespace OMA.S_mo_511610

open MeasureTheory Set

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def IsMonotoneGraph (A : Set (H × H)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, 0 ≤ inner ℝ (p.1 - q.1) (p.2 - q.2)

def IsMaximalMonotoneGraph (A : Set (H × H)) : Prop :=
  IsMonotoneGraph A ∧ ∀ B : Set (H × H), IsMonotoneGraph B → A ⊆ B → B ⊆ A

def subdifferential (φ : H → EReal) : Set (H × H) :=
  {p | ∃ a : ℝ, φ p.1 = (a : EReal) ∧
    ∀ x : H, ((a + inner ℝ p.2 (x - p.1) : ℝ) : EReal) ≤ φ x}

def sumGraph (φ : H → EReal) {D : Submodule ℝ H} (B : D →ₗ[ℝ] H) : Set (H × H) :=
  {p | ∃ x : D, (x : H) = p.1 ∧ (p.1, p.2 - B x) ∈ subdifferential φ}

def graphDomain (A : Set (H × H)) : Set H := {x | ∃ y : H, (x, y) ∈ A}

def IsIntegralSolution (A : Set (H × H)) (T : ℝ) (f u : ℝ → H) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ MapsTo u (Icc 0 T) (closure (graphDomain A)) ∧
    ∀ p ∈ A, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖u t - p.1‖ ^ 2 ≤ ‖u s - p.1‖ ^ 2 +
        2 * ∫ r in s..t, inner ℝ (f r - p.2) (u r - p.1)

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (φ : H → EReal) (D : Submodule ℝ H) (B : D →ₗ[ℝ] H),
      (∀ x, φ x ≠ ⊥) → (∃ x, φ x ≠ ⊤) → LowerSemicontinuous φ →
      Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} →
      (∀ x y : D, 0 ≤ inner ℝ ((x : H) - (y : H)) (B x - B y)) →
      (¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D, ‖B x‖ ≤ C * ‖(x : H)‖) →
      IsMaximalMonotoneGraph (sumGraph φ B) →
      ∀ (T : ℝ) (f u : ℝ → H), 0 < T → AbsolutelyContinuousOnInterval f 0 T →
        u 0 ∈ graphDomain (sumGraph φ B) → IsIntegralSolution (sumGraph φ B) T f u →
        ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t ∈ graphDomain (sumGraph φ B) := by
  sorry

end OMA.S_mo_511610
