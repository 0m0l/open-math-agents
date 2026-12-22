import Mathlib

/-!
# Monotone subsets of uncountable plane sets, under the Continuum Hypothesis
Source: https://mathoverflow.net/questions/356220

The asker considers an uncountable set `S` of points of the plane that has no uncountable
upward-monotone subset (every two points determine a line of non-negative slope) and no uncountable
downward-monotone subset (every two points determine a line of negative or infinite slope), although
it contains countably infinite monotone subsets of both kinds, and asks whether such sets exist, or
whether their existence is consistent.

The claim below: the Continuum Hypothesis implies that such a set exists (a Sierpinski-type
diagonal construction).  This settles the consistency of the existence of such sets.
-/

namespace OMA.S_mo_356220

/-- Every two distinct points of `T` determine a line of non-negative slope. -/
def UpMonotone (T : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.1 ≠ q.1 ∧ 0 ≤ (q.2 - p.2) / (q.1 - p.1)

/-- Every two distinct points of `T` determine a line of negative or infinite slope. -/
def DownMonotone (T : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.1 = q.1 ∨ (q.2 - p.2) / (q.1 - p.1) < 0

theorem main : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1 →
    ∃ S : Set (ℝ × ℝ), ¬ S.Countable ∧
      (∀ T ⊆ S, UpMonotone T → T.Countable) ∧
      (∀ T ⊆ S, DownMonotone T → T.Countable) ∧
      (∃ T ⊆ S, T.Infinite ∧ T.Countable ∧ UpMonotone T) ∧
      (∃ T ⊆ S, T.Infinite ∧ T.Countable ∧ DownMonotone T) := by
  sorry

end OMA.S_mo_356220
