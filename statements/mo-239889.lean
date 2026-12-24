import Mathlib

/-! # (quasi)metric on Riemannian manifolds via Brownian Motion?
https://mathoverflow.net/questions/239889

Work on the Euclidean line, with any probability laws on continuous paths started at a.
In particular the laws can be Wiener laws. Times include zero. The commute is the
elapsed time to visit the target ball and then be back at the initial point.
-/
namespace OMA.S_mo_239889
open MeasureTheory
open scoped ENNReal NNReal
abbrev PathR := C(ℝ≥0, ℝ)
instance : MeasurableSpace PathR := borel PathR

def hit (ε b : ℝ) (t : ℝ≥0) : Set PathR := {w | ∃ s < t, w s ∈ Metric.ball b ε}

noncomputable def commute (ε a b : ℝ) (w : PathR) : ℝ≥0∞ :=
  sInf {u | ∃ (s t : ℝ≥0), s ≤ t ∧ w s ∈ Metric.ball b ε ∧ w t = a ∧ u = (t : ℝ≥0∞)}

/-- Both proposals collapse positive geodesic distances below the ball radius if
normalized to vanish on the diagonal, so neither separates points. -/
theorem main : ∀ (P : ℝ → Measure PathR) [∀ a, IsProbabilityMeasure (P a)],
    (∀ a, ∀ᵐ w ∂P a, w 0 = a) → ∀ (ε : ℝ), 0 < ε →
    ∀ (T : ℝ≥0), 0 < T → ∀ (g : ℝ → ℝ) (h : ℝ≥0∞ → ℝ) (f : ℝ≥0∞ → ℝ),
    let D := fun a b => g ε * h (∫⁻ w, commute ε a b w ∂P a)
    let Q := fun a b => f (P a (hit ε b T))
    ∀ d ∈ ({D, Q} : Set (ℝ → ℝ → ℝ)),
      ¬ (∀ a b, d a b = 0 ↔ a = b) ∧
      ((∀ a, d a a = 0) → ∀ a b, 0 < dist a b → dist a b < ε → d a b = 0) := by sorry
end OMA.S_mo_239889
