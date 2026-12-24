import Mathlib

/-!
Source: https://mathoverflow.net/questions/145010
Credit: @Kay0k1

Multisegment combinatorics only: for two linked integer segments the union/intersection move increases covering ranks by exactly a rectangle indicator. This does not identify the historical Fundamental Lemmas or establish any transfer theorem.
-/

namespace OMA.S_mo_145010

theorem main :
  ∀ a b c d i j : ℤ, a < c → c ≤ b → b < d → i ≤ j →
    let r := fun l u : ℤ => if l ≤ i ∧ j ≤ u then (1 : ℤ) else 0
    r a d + r c b - (r a b + r c d) =
      if a ≤ i ∧ i < c ∧ b < j ∧ j ≤ d then 1 else 0 := by
  sorry

end OMA.S_mo_145010
