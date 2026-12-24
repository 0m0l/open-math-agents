import Mathlib

/-!
# A390367: The final prime number in the base n sequence when starting from 2 and creating the smallest unused prime number, when read in base n, by either removing or changing or adding a single digit, from 0 to n-1, anywhere in the base n value of the previous number. If the base n sequence does not terminate, a(n) = -1.

Source: https://oeis.org/A390367
Credit: @GodGMN

For a base `n ≥ 2` (the offset of the entry) consider the following process: start from `2`; the
next term is the smallest prime, not used before, that is obtained from the base-`n` expansion of
the current term by removing one digit, changing one digit to any of `0..n-1`, or inserting one
digit `0..n-1` anywhere ("On removing the leading digit, any subsequent leading zeros are also
removed"). The process stops when no such prime exists; A390367(n) is then the final prime, and
`-1` if the process never stops. The entry states: "It is conjectured that the sequence of primes
in base n terminates for all n." We state this conjecture for every base `n ≥ 2`, i.e. that no
term of A390367 is `-1`.

Conventions (the same as in `statements/oeis-a390366.lean`, which states this conjecture for the
companion entry A390366): a number is represented by `Nat.digits b` (least significant digit
first); a removal is `List.eraseIdx`, a change is `List.set` and an insertion is `List.insertIdx`,
read back with `Nat.ofDigits b`, so leading zeros disappear. Removing the only digit gives `0`,
which is not prime. The process terminates iff there is a finite list `l` starting at `2` in which
each later term is the least admissible prime for its predecessor (not among the earlier terms)
and the last term has no admissible prime. Simulating this definition gives final primes
13, 53, 12239, 653, 5059, 5861 for `b = 2, 3, 5, 7, 11, 13`, as in the DATA of the entry.
-/

namespace OMA.S_oeis_a390367

/-- The numbers obtained from `m` by removing, changing or inserting one base-`b` digit. -/
def nbrs (b m : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.digits b m).length).image fun i =>
      Nat.ofDigits b ((Nat.digits b m).eraseIdx i)) ∪
    ((Finset.range (Nat.digits b m).length ×ˢ Finset.range b).image fun p =>
      Nat.ofDigits b ((Nat.digits b m).set p.1 p.2)) ∪
    ((Finset.range ((Nat.digits b m).length + 1) ×ˢ Finset.range b).image fun p =>
      Nat.ofDigits b ((Nat.digits b m).insertIdx p.1 p.2))

/-- The admissible next terms after `m`: primes among `nbrs b m` not in the list `used`. -/
def cand (b : ℕ) (used : List ℕ) (m : ℕ) : Finset ℕ :=
  (nbrs b m).filter fun p => p.Prime ∧ p ∉ used

/-- The base-`b` process terminates: some finite run from `2` follows the rule and gets stuck. -/
def Terminates (b : ℕ) : Prop :=
  ∃ l : List ℕ, l.head? = some 2 ∧
    (∀ k, k + 1 < l.length →
      IsLeast (cand b (l.take (k + 1)) (l.getD k 0) : Set ℕ) (l.getD (k + 1) 0)) ∧
    ∀ x ∈ l.getLast?, cand b l x = ∅

theorem main : ∀ b : ℕ, 2 ≤ b → Terminates b := by
  sorry

end OMA.S_oeis_a390367
