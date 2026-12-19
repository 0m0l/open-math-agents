import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Can the limiting pair-difference densities vanish on the original set?

Source: https://mathoverflow.net/questions/390226, Dustin G. Mixon, CC BY-SA.
Credit: @davidNbreslauer.

A pair of points is sampled uniformly among a < b < t from the given positive
discrete set, subject to b - a < s. Weak convergence to a continuous distribution
on the real line is expressed by convergence of cumulative probabilities at every
real threshold. A continuously differentiable cumulative distribution function has
a continuous density on the real line. This uses continuity through the moving
cutoff s, as distinct from continuity only in the relative interior (0,s).

There is no set with the stated whole-line density property simultaneously for
all positive s. Finite nonempty sampling is imposed precisely where the uniform
conditional probability must eventually be defined.
-/

namespace OMA.S_mo_390226

open Set Filter
open scoped Topology

/-- Ordered pairs sampled before the observation horizon, with a strict separation cutoff. -/
def pairs (A : Set ℝ) (s t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 < t ∧ p.2-p.1 < s}

noncomputable def count (A : Set ℝ) (s t : ℝ) : ℝ := ((pairs A s t).ncard : ℝ)

/-- For every fixed cutoff the uniform finite experiment is eventually defined. -/
def Samplable (A : Set ℝ) : Prop :=
  ∀ s > 0, ∀ᶠ t in (atTop : Filter ℝ), (pairs A s t).Finite ∧ (pairs A s t).Nonempty

/-- Probability that the uniformly sampled difference is strictly less than x. -/
noncomputable def empirical (A : Set ℝ) (s t x : ℝ) : ℝ :=
  count A (min x s) t / count A s t

/-- At a continuous limiting CDF, weak convergence on the real line is equivalent to
convergence of the empirical strict cumulative probabilities at every real threshold.
A globally continuous probability density is the derivative of that CDF. -/
def HasLimitDensity (A : Set ℝ) (s : ℝ) (density : ℝ → ℝ) : Prop :=
  Continuous density ∧ (∀ x, 0 ≤ density x) ∧ ∃ F : ℝ → ℝ,
    (∀ x, Tendsto (fun t => empirical A s t x) atTop (𝓝 (F x))) ∧
    ∀ x, HasDerivAt F (density x) x

end OMA.S_mo_390226

namespace OMA.S_mo_390226

theorem main :
    ¬ ∃ A : Set ℝ, A ⊆ Set.Ioi 0 ∧ DiscreteTopology A ∧ Samplable A ∧
      ∀ s > 0, ∃ density : ℝ → ℝ, HasLimitDensity A s density ∧ ∀ a ∈ A, density a = 0 := by
  sorry

end OMA.S_mo_390226
