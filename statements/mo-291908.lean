import Mathlib

/-!
# Large gaps between consecutive squarefree numbers

Source: https://mathoverflow.net/questions/291908
Reference: https://doi.org/10.5486/pmd.1951.2.2.04 (Erdős, inequality (20))
Credit: @hbghlyj

This states the classical lower bound for the squarefree part of the question.
Each pair of consecutive squarefree numbers witnesses a lower bound for the
maximal gap up to its right endpoint.
-/

namespace OMA.S_mo_291908

theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ a b : ℕ, 3 ≤ a ∧ N ≤ a ∧ a < b ∧ Squarefree a ∧ Squarefree b ∧
        (∀ m : ℕ, a < m → m < b → ¬ Squarefree m) ∧
        (1 - ε) * (Real.pi ^ 2 / 6) *
            (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) < (b : ℝ) - (a : ℝ) := by
  sorry

end OMA.S_mo_291908
