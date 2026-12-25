import Mathlib

/-!
Source: https://mathoverflow.net/questions/161219
Credit: @Kay0k1

Genus-one nonsplit multiplicative component model: for odd valuation of the short Weierstrass discriminant, inversion fixes exactly one cyclic component. Assumes the standard cyclic inversion model, does not construct a Neron model.
-/

namespace OMA.S_mo_161219

theorem main :
  ∀ (A B : ℤ) (v : ℤ → ℕ),
    let n := v (-16 * (4*A^3 + 27*B^2))
    Odd n → ∃! x : ZMod n, -x = x := by
  sorry

end OMA.S_mo_161219
