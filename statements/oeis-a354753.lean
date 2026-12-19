import Mathlib

namespace OMA.S_oeis_a354753

/-- Store the terms newest first. Only the adjacent products, rather than
the terms themselves, must be new. A sufficiently large multiple of the
last term supplies a finite bound on the search. -/
def history : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2, 1]
  | n + 2 =>
    let seen := history (n + 1)
    let prev := seen.headD 2
    let products := List.zipWith (· * ·) seen seen.tail
    let cap := prev * (products.sum + 1)
    let next := (List.range' 2 (cap - 1)).find? fun k =>
      1 < Nat.gcd prev k && !(products.contains (k * prev))
    next.getD cap :: seen

/-- A354753 is indexed starting at 1. -/
def term (n : ℕ) : ℕ := (history (n - 1)).headD 1

/-- The conjecture that A354753 permutes the positive integers. -/
theorem main : Set.BijOn term {n : ℕ | 0 < n} {n : ℕ | 0 < n} := by
  sorry

end OMA.S_oeis_a354753
