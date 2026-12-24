import Mathlib
/- Source: https://mathoverflow.net/questions/111361
Credit: @Kay0k1
Collapse mechanism for an externally countable family of dense requirements: a descending refinement sequence meeting them all. Abstract forcing lemma only, not independence or interpretability in second-order arithmetic.
-/

namespace OMA.S_mo_111361

theorem main :
  ∀ (P : Type) [PartialOrder P] (D : ℕ → Set P),
    (∀ n p, ∃ q, q ≤ p ∧ q ∈ D n) →
    ∀ p : P, ∃ f : ℕ → P, f 0 = p ∧ Antitone f ∧ ∀ n, f (n+1) ∈ D n := by
  sorry

end OMA.S_mo_111361
