import Mathlib

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff

namespace OMA.S_mo_182841

/-- Positive part of the logarithmic energy kernel, with infinite diagonal value. -/
noncomputable def positiveKernel (d : ℝ) : ℝ≥0∞ :=
  if d = 0 then ∞ else ENNReal.ofReal (-Real.log d)

/-- Logarithmic energy is the integral of minus the logarithm of distance. -/
noncomputable def energy (μ : Measure ℂ) : EReal :=
  ((∫⁻ z : ℂ × ℂ, positiveKernel (dist z.1 z.2) ∂μ.prod μ : ℝ≥0∞) : EReal) -
    ((∫⁻ z : ℂ × ℂ, ENNReal.ofReal (Real.log (dist z.1 z.2)) ∂μ.prod μ : ℝ≥0∞) : EReal)

/-- Inner logarithmic capacity, by compact subsets and probability measures on them. -/
noncomputable def capacity (E : Set ℂ) : ℝ≥0∞ :=
  ⨆ K : {K : Set ℂ // IsCompact K ∧ K ⊆ E},
    ⨆ μ : {μ : Measure ℂ // IsProbabilityMeasure μ ∧ μ (K.val)ᶜ = 0},
      EReal.exp (-energy μ.val)

/-- At each boundary point the set locally lies above a Lipschitz graph in rigid coordinates. -/
def lipschitzBoundary (E : Set ℂ) : Prop :=
  ∀ x ∈ frontier E, ∃ (r : ℝ) (u : ℂ ≃ₗᵢ[ℝ] ℂ) (g : ℝ → ℝ) (L : ℝ≥0),
    0 < r ∧ LipschitzWith L g ∧ g 0 = 0 ∧
    (∀ y ∈ Metric.ball x r, g (u (y - x)).re < (u (y - x)).im → y ∈ E) ∧
    (∀ y ∈ Metric.ball x r, y ∈ E → g (u (y - x)).re ≤ (u (y - x)).im)

/--
https://mathoverflow.net/questions/182841

The question asks what conditions on a nonnegative, compactly supported
planar function f ensure that the superlevel set S of f at a positive level a
can be approximated from inside, in logarithmic capacity, by sets with
regular (say Lipschitz) boundary; in particular, "is continuity a
sufficient condition? Does more regularity help?"

The statement below is the claim that infinite differentiability of f (with
compact support, f nonnegative, a positive) is sufficient. It is FALSE, and
it is proved false. Since a smooth function is continuous, this answers both
precise sub-questions: continuity is not sufficient, and more regularity of
f does not help, not even C-infinity (a compactly supported real-analytic
function is zero, so C-infinity is the most regularity available). The
general request for sufficient conditions is open-ended and is not
addressed; the obstruction found suggests that a condition on the set S
itself (such as being the closure of its interior) is needed, not on f.

The counterexample is elementary: a smooth bump whose superlevel set at
level one is exactly the line segment from 0 to 1. The segment has positive
logarithmic capacity but empty interior, and a set with Lipschitz boundary in
the sense below that lies inside it must be empty, so every approximating
set has capacity zero.

Conventions. The plane is the complex plane with its Euclidean metric.
Capacity is the supremum over compact subsets and probability measures
supported there of the exponential of minus the logarithmic energy (inner
capacity; for a compact set this is the usual logarithmic capacity). A set
has Lipschitz boundary when at each frontier point it locally contains the
strict epigraph of a Lipschitz graph, in rotated coordinates, and lies in
the closed epigraph.

This question had no answer on MathOverflow when formalized.
Credit: @mjkang-estrella
-/
theorem main :
    ∀ (f : ℂ → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      ∀ a : ℝ, 0 < a →
        ∃ S : ℕ → Set ℂ,
          (∀ n, S n ⊆ {z | a ≤ f z} ∧ lipschitzBoundary (S n)) ∧
          Tendsto (fun n => capacity (S n)) atTop (𝓝 (capacity {z | a ≤ f z})) := by
  sorry

end OMA.S_mo_182841
