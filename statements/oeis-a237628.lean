import Mathlib

/-!
# A237628: the least integer whose prime factors realise Goldbach sums for every even number from 6 to 2n

Source: https://oeis.org/A237628
Credit: @pankajarm

What is stated: the entry defines a(n), for n at least 3, as the smallest product of primes such that every
even number from 6 to 2n is a sum of two prime factors of it (the same factor may be used twice), and lists
the thirty terms a(3), ..., a(32). The theorem says that each listed term is right: for every index i below
30, the i-th listed value (`listedTerms.getD i 0`) is the least element of the set of natural numbers m such
that `GoldbachUpTo (i + 3) m` holds, that is, it has the property and no smaller natural number has it.
`GoldbachUpTo n m` says that every even e with 6 ≤ e ≤ 2n equals p + q for some p and q in the set of
prime factors of m, where p = q is allowed.

Reading choices: the words (all numbers from 6 and 2n) are read as all even numbers from 6 to 2n, as the
comment and the examples of the entry make clear. A product of primes is any positive integer; candidates
are all natural numbers m, and `Nat.primeFactors 0` is empty, so 0 never qualifies and cannot interfere.
Minimality is among all natural numbers, not only squarefree ones or ones built by the program in the
entry (that program only extends earlier prime sets by one prime at a time, so its output is not by itself
a proof of minimality). The offset is 3, so position i of the list is a(i + 3).

Asks left out: the further terms a(33), ..., a(79) of the linked table are not covered; an independent
exhaustive search disagrees with that table at n = 59 and n = 60, so only the displayed data are stated.
-/

namespace OMA.S_oeis_a237628

/-- Every even number from 6 to `2 * n` is a sum of two (possibly equal) prime factors of `m`. -/
def GoldbachUpTo (n m : ℕ) : Prop :=
  ∀ e : ℕ, Even e → 6 ≤ e → e ≤ 2 * n →
    ∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, p + q = e

/-- The thirty terms a(3), ..., a(32) displayed in the entry. -/
def listedTerms : List ℕ :=
  [3, 15, 15, 105, 105, 1155, 1155, 1365, 15015, 15015, 15015, 255255, 255255,
   596505, 4849845, 4849845, 4849845, 10140585, 10140585, 179444265, 229474245,
   229474245, 242777535, 640049865, 5898837945, 7357214865, 7357214865, 7357214865,
   13350001665, 196656364905]

theorem main :
    ∀ i : ℕ, i < 30 →
      IsLeast {m : ℕ | GoldbachUpTo (i + 3) m} (listedTerms.getD i 0) := by sorry

end OMA.S_oeis_a237628
