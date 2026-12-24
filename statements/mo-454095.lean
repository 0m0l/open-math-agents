import Mathlib

/-!
Source: https://mathoverflow.net/questions/454095
Credit: @Kay0k1

Linear function on the affine line at twist parameter one: d/dx + 1 is bijective on polynomials, hence both twisted cohomology groups vanish. No comparison theorem for varying parameter or singular fibers.
-/

namespace OMA.S_mo_454095

theorem main :
  Function.Bijective (fun p : Polynomial ℚ => Polynomial.derivative p + p) := by
  sorry

end OMA.S_mo_454095
