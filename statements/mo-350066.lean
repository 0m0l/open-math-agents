import Mathlib

/-!
Source: https://mathoverflow.net/questions/350066
Credit: @Kay0k1

Common subdivision for two straight triangulations of an interval, encoded by finite breakpoint sets containing both endpoints. Union is the least refinement and its exact size accounts for all shared vertices. Not a reference or a higher-dimensional theorem.
-/

namespace OMA.S_mo_350066

theorem main :
  ∀ (s t : Finset ℝ), 0 ∈ s → 1 ∈ s → 0 ∈ t → 1 ∈ t →
    (∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ t, x ∈ Set.Icc (0 : ℝ) 1) →
    ∃ u : Finset ℝ, s ⊆ u ∧ t ⊆ u ∧ (∀ x ∈ u, x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v, s ⊆ v → t ⊆ v → u ⊆ v) ∧ u.card + (s ∩ t).card = s.card + t.card ∧
      u.card + 2 ≤ s.card + t.card := by
  sorry

end OMA.S_mo_350066
