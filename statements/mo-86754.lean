import Mathlib

/-!
Source: https://mathoverflow.net/questions/86754
Credit: @Kay0k1

Real diagonal operators on a countable basis: finite-coordinate perturbations of arbitrary eigenvalue sequences give finite-support differences of bounded transforms, and the transforms have norm pointwise at most one. No classification of KK relations.
-/

namespace OMA.S_mo_86754

theorem main :
  ∀ (a b : ℕ → ℝ) (N : ℕ), (∀ n, N ≤ n → a n = b n) →
    let F := fun x : ℝ => x / Real.sqrt (1+x^2)
    (∀ x, |F x| < 1) ∧ Set.Finite {n | F (a n) - F (b n) ≠ 0} := by
  sorry

end OMA.S_mo_86754
