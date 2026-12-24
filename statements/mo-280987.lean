import Mathlib

/-!
Source: https://mathoverflow.net/questions/280987
Credit: @Kay0k1

At a two-in two-out vertex over any field, the incidence variety is exactly the union of the two strand routings. This is the local resolution calculation, not a comparison of homology theories.
-/

namespace OMA.S_mo_280987

theorem main :
  ∀ (K : Type) [Field K] (a b c d : K),
    (a+b=c+d ∧ a*b=c*d) ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  sorry

end OMA.S_mo_280987
