import Mathlib

/-!
# MathOverflow 46922: First variation for square-integrable normal velocities

Source: https://mathoverflow.net/questions/46922/generalization-of-first-variation-of-area

The question asks whether first variation can be generalized to square-integrable
normal velocities when weak mean curvature is square-integrable. The weak
curvature pairing extends continuously. Differentiating the literal area of
the displaced set is a separate assertion, which fails already on a flat line
in the Euclidean plane. A planar graph over the closed unit interval differs
from the corresponding graph over its interior by only two points.
-/

namespace OMA.S_mo_46922

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval

abbrev Plane := WithLp 2 (ℝ × ℝ)

def graph (v : ℝ → ℝ) (s : ℝ) : Set Plane :=
  {p | p.fst ∈ Icc (0 : ℝ) 1 ∧ p.snd = s * v p.fst}

def WeakExtension : Prop :=
  ∀ (X E : Type) [MeasurableSpace X] (μ : Measure X) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : Lp E 2 μ),
    ∃ L : Lp E 2 μ →L[ℝ] ℝ, ∀ v, L v = -(∫ x, ⟪H x, v x⟫_ℝ ∂μ)

def FlatCounterexample : Prop :=
  (∀ g : ℝ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ Ioo (0 : ℝ) 1 →
    (∫ x in (0 : ℝ)..1, deriv g x) = 0) ∧
  ∃ v : ℝ → ℝ, Measurable v ∧ MemLp v 2 volume ∧
    μH[1] (graph v 0) ≠ ⊤ ∧ ∀ s ≠ 0, μH[1] (graph v s) = ⊤

theorem main : WeakExtension ∧ FlatCounterexample := by
  sorry

end OMA.S_mo_46922
