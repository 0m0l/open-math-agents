import Mathlib

/-!
Source: https://mathoverflow.net/questions/330218
Credit: @Kay0k1

Conditional Eilenberg-Moore collapse criterion: for a page supported in columns zero and one, all cohomological differentials of length at least two vanish, for arbitrary internal grading. Does not construct or prove convergence of a virtual Morava spectral sequence.
-/

namespace OMA.S_mo_330218

theorem main :
  ∀ (E : ℤ → ℤ → Type) [∀ p q, AddCommGroup (E p q)],
    (∀ p q, p < 0 ∨ 1 < p → ∀ x : E p q, x = 0) →
    ∀ (r : ℤ), 2 ≤ r → ∀ (p q : ℤ)
      (d : E p q →+ E (p+r) (q-r+1)), d = 0 := by
  sorry

end OMA.S_mo_330218
