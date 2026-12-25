import Mathlib

/-!
Source: https://mathoverflow.net/questions/409486
Credit: @Kay0k1

Restricted-product model only: binary local choices at infinitely many places give infinitely many finite-support packets even after an even-parity constraint. No automorphic realization or cuspidality is asserted.
-/

namespace OMA.S_mo_409486

theorem main :
  Set.Infinite {s : Finset ℕ | Even s.card} := by
  sorry

end OMA.S_mo_409486
