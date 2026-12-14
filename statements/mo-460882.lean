import Mathlib

/-!
# 100 points contained in every half-density subset of the plane?

Source: https://mathoverflow.net/questions/460882
Credit: @petepp2

Is there a configuration `P` of 100 points in the plane such that every `X ⊆ ℝ²` of density one
half contains an isometric copy of `P`? (With density `0.22` the answer is no already for two
points; with density `0.991` the answer is yes by pigeonhole. The poser leaves the notion of
density open, but it should include Lebesgue measure and a limit.)

We take the natural notion: `X` is measurable and `|X ∩ B(0, R)| / |B(0, R)| → 1/2` as `R → ∞`.
We state the positive answer.
-/

namespace OMA.S_mo_460882

open MeasureTheory Filter Topology

/-- The Euclidean plane. -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-- `X` has density one half. -/
def HasDensityHalf (X : Set P2) : Prop :=
  MeasurableSet X ∧ Tendsto (fun R : ℝ =>
    (volume (X ∩ Metric.ball (0 : P2) R)).toReal / (volume (Metric.ball (0 : P2) R)).toReal)
    atTop (𝓝 (1 / 2))

/-- MathOverflow 460882: some 100-point configuration has an isometric copy inside every set of
density one half. -/
theorem main : ∃ P : Finset P2, P.card = 100 ∧ ∀ X : Set P2, HasDensityHalf X →
    ∃ f : P2 ≃ᵢ P2, ∀ p ∈ P, f p ∈ X := by
  sorry

end OMA.S_mo_460882
