import Mathlib

/-!
# The exponent choices in Cabré's proof of boundedness of stable solutions

Source: arXiv:1907.05253 (X. Cabré, a new proof of the boundedness results for stable solutions
to semilinear elliptic equations), proof of the main theorem: the conditions on the exponent `α`
labelled `(choice)` (radial case) and `(choiceead)` (general case). For a dimension `n ≥ 2` one
needs a real `α` with `n - 2 < α < n - 1` and

* radial case: `(α - 2)^2 / 4 < n - 1`; the paper notes such an `α` exists for `2 ≤ n ≤ 9`;
* general case: `(α - 2)^2 / 4 < (n - 1 - α)^2 / (n - 1)`; the paper notes this can be done for
  `n = 3` or `n = 4` (taking `α = n - 2 + ε`).

Stated here: these are exactly the dimensions where such an `α` exists, i.e. for `n ≥ 2` the
radial condition is satisfiable iff `n ≤ 9`, and the general one iff `n = 3` or `n = 4`.
This is an elementary step inside the paper's proof, not its main theorem.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1907_05253

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((∃ α : ℝ, (n : ℝ) - 2 < α ∧ α < (n : ℝ) - 1 ∧ (α - 2) ^ 2 / 4 < (n : ℝ) - 1) ↔ n ≤ 9) ∧
      ((∃ α : ℝ, (n : ℝ) - 2 < α ∧ α < (n : ℝ) - 1 ∧
          (α - 2) ^ 2 / 4 < ((n : ℝ) - 1 - α) ^ 2 / ((n : ℝ) - 1)) ↔ n = 3 ∨ n = 4) := by
  sorry

end OMA.S_arxiv_1907_05253
