import Mathlib

/-!
Source: https://mathoverflow.net/questions/436174
Credit: @Kay0k1

Projector criterion in an abstract correspondence ring: a quasi-idempotent scaled by an invertible central scalar yields an idempotent with the same image as a right ideal. Applies before realization; no algebraicity claim for arbitrary comparison data.
-/

namespace OMA.S_mo_436174

theorem main :
  ∀ (R : Type) [Ring R] (a c u : R), c * u = 1 → u * c = 1 → a * u = u * a →
    a * a = c * a → ∃ e : R, e * e = e ∧ ∀ x : R, (∃ y, e * y = x) ↔ ∃ y, a * y = x := by
  sorry

end OMA.S_mo_436174
