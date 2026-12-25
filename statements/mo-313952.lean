import Mathlib

/-!
Source: https://mathoverflow.net/questions/313952
Credit: @Kay0k1

Irreducibility over the rationals of the explicit discriminant -15 Hilbert class polynomial. Its identification by complex multiplication is input, not derived. No bibliography.
-/

namespace OMA.S_mo_313952

theorem main :
  open Polynomial in
    Irreducible (X^2 + C (191025 : ℚ)*X - C 121287375) := by
  sorry

end OMA.S_mo_313952
