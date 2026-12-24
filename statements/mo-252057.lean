import Mathlib

/-!
Source: https://mathoverflow.net/questions/252057
Credit: @Kay0k1

Finite discrete reduced analytic spaces over a point. Subsets of X times T are represented by the power set of X, naturally under arbitrary changes of finite discrete test space. No infinitesimal tests or Picard assertion.
-/

namespace OMA.S_mo_252057

theorem main :
  ∀ (X T : Type) [Fintype X] [Fintype T],
    ∃ e : Set (X × T) ≃ (T → Set X), ∀ (U : Type) [Fintype U]
      (f : U → T) (Z : Set (X × T)) (u : U),
      {x | (x, f u) ∈ Z} = e Z (f u) := by
  sorry

end OMA.S_mo_252057
