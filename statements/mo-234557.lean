import Mathlib

/-!
Source: https://mathoverflow.net/questions/234557
Credit: @Kay0k1

Two-cell Thom spectrum criterion on stable stems. Given exactness at the bottom cell, injectivity in every degree is equivalent to vanishing of every attaching map on stems. The topological exact sequence is input, not constructed.
-/

namespace OMA.S_mo_234557

theorem main :
  ∀ (A B C : ℕ → Type) [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]
    (a : ∀ n, A n →+ B n) (i : ∀ n, B n →+ C n),
    (∀ n x, i n x = 0 ↔ ∃ y, a n y = x) →
    ((∀ n, Function.Injective (i n)) ↔ ∀ n, a n = 0) := by
  sorry

end OMA.S_mo_234557
