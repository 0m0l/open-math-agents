import OMAStatements.S_oeis_a396018
import Mathlib

/-!
Reduction R1 for OEIS A396018: the least `m` such that
`m(m+1)(m+2)(m+3)(m+4)` has exactly `n` distinct prime factors is increasing in `n`.

The conjecture is split at `n = 18`, the last index whose first witness (`357643`) is listed in
the entry and was checked numerically below `400000`.

* `H1` is the initial part: for `3 ≤ n ≤ 18` and every `k > n`, the least witness of `n` is
  smaller than the least witness of `k`. This is a finite check. Since the least witness of
  `n ≤ 18` is at most `a(18) = 357643`, it suffices to verify for the finitely many `m` up to
  `357643` that `m` is not a witness for any `k > 18`, and that the first witnesses are the
  listed values `1, 3, 7, 10, 19, 55, 91, 217, 493, 985, 1767, 7564, 24307, 44251, 99382, 357643`.
* `H2` is the remaining infinite part: all pairs with `18 < n < k`.
-/

namespace OMA.R_oeis_a396018_R1

open OMA.S_oeis_a396018

/-- The initial segment: the conjecture for `3 ≤ n ≤ 18` against every larger `k`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → n ≤ 18 → n < k →
    ∀ a b : ℕ, IsLeast {m : ℕ | IsWitness n m} a →
      IsLeast {m : ℕ | IsWitness k m} b → a < b

/-- The remaining infinite part: the conjecture for `18 < n < k`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 18 < n → n < k →
    ∀ a b : ℕ, IsLeast {m : ℕ | IsWitness n m} a →
      IsLeast {m : ℕ | IsWitness k m} b → a < b

/-- The two halves cover all pairs `3 ≤ n < k`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396018.main := by
  intro h1 h2 n k hn hnk a b ha hb
  by_cases h : n ≤ 18
  · exact h1 n k hn h hnk a b ha hb
  · exact h2 n k (by omega) hnk a b ha hb

end OMA.R_oeis_a396018_R1
