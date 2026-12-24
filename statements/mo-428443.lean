import Mathlib

/-!
Source: https://mathoverflow.net/questions/428443
Credit: @Kay0k1

Rigid threefold obstruction at the Hodge-number level. A positive diagonal h11 cannot exchange with zero h21 within the positive class. On rank two, a nilpotent logarithm with fourth power zero cannot have nonzero cube (given its quadratic Cayley-Hamilton relation). No geometric realization asserted.
-/

namespace OMA.S_mo_428443

theorem main :
  ∀ (h k : ℕ), 0 < h → 0 < k →
    ¬ (h = 0 ∨ k = 0) ∧
    ∀ (N : Matrix (Fin 2) (Fin 2) ℂ), N ^ 4 = 0 →
      (∀ a b : ℂ, N ^ 2 = a • N + b • (1 : Matrix (Fin 2) (Fin 2) ℂ) →
        N ^ 3 = 0) := by
  sorry

end OMA.S_mo_428443
