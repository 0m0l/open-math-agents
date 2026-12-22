import Mathlib

/-!
# A338073: Rearrangement of positive integers except 3 defined by A083758.

Source: https://oeis.org/A338073
Credit: @K0-3A

The entry (by N. J. A. Sloane, Oct 20 2020) is `A338073(n) = PrimePi(A083758(n))` (`n ≥ 1`), where
`PrimePi = A000720` is the prime-counting function and A083758 (Amarnath Murthy and Meenakshi
Srikanth, May 2003) is the lexicographically earliest infinite sequence of distinct primes such
that the decimal concatenation of the first `n` terms is prime for every `n ≥ 1`:
`A083758 = 2, 3, 11, 7, 41, 31, 17, 163, ...` (`2`, `23`, `2311`, `23117`, `2311741`, ... are prime),
so `A338073 = 1, 2, 5, 4, 13, 11, 7, 38, ...`. Its comment states the conjecture:

  This is conjectured to be a permutation of all positive integers except 3.

(`3 = PrimePi(5)`: no term of A083758 after the first can be `5`, since the concatenation would
then end in the digit `5`; the matching conjecture in A083758 is "every prime except 5 is a term".)

We state it as: `a` is injective and its set of values is exactly `{m | 0 < m ∧ m ≠ 3}`.

Conventions.
* `concat10 x y = x * 10 ^ (number of decimal digits of y) + y` is the decimal concatenation
  `x || y`, and `concatList` concatenates a list left to right. These definitions and `seqRev` are
  copied from the merged statement `statements/oeis-a083758.lean`.
* A083758 is built greedily, as in the entry's Mathematica and PARI programs: the first term is `2`
  (the least prime, which is what the rule gives with an empty prefix), and each later term is the
  least prime not used before whose concatenation to the previous terms is prime. Such a prime is
  not known to always exist; if none existed, `sInf` of the empty set would make the term `0`, so
  `a` would take the value `PrimePi(0) = 0` and the statement below would be false. Hence the
  statement implies that the greedy construction never stops, and then the greedy sequence is the
  lexicographically earliest infinite sequence of the definition (every greedy prefix extends to an
  infinite valid sequence, namely the greedy one).
* `PrimePi(x)` is `Nat.primeCounting x`, the number of primes `≤ x`.
* Indexing starts at `0`: `a083758 n = A083758(n + 1)` and `a n = A338073(n + 1)` (the OEIS offset
  is `1`). Being a bijection onto `{m | 0 < m ∧ m ≠ 3}` does not depend on this shift.
* Numerical check: a Python transcription of these definitions reproduces the first 220 terms of
  the A083758 b-file and the 66 listed terms of A338073.
-/

namespace OMA.S_oeis_a338073

/-- Decimal concatenation `x || y = x * 10 ^ (number of digits of y) + y`. -/
def concat10 (x y : ℕ) : ℕ :=
  x * 10 ^ (Nat.digits 10 y).length + y

/-- Decimal concatenation of the entries of a list, from left to right (`0` for the empty list). -/
def concatList (L : List ℕ) : ℕ :=
  L.foldl concat10 0

/-- The first `n + 1` terms of A083758, most recent first: start with `2`, then repeatedly add the
least prime `p` not used so far such that the concatenation of all terms followed by `p` is prime. -/
noncomputable def seqRev : ℕ → List ℕ
  | 0 => [2]
  | n + 1 =>
    let prev := seqRev n
    let pref := concatList prev.reverse
    let next := sInf {p : ℕ | Nat.Prime p ∧ p ∉ prev ∧ Nat.Prime (concat10 pref p)}
    next :: prev

/-- `a083758 n = A083758(n + 1)`: `2, 3, 11, 7, 41, 31, 17, 163, 23, 79, ...` -/
noncomputable def a083758 (n : ℕ) : ℕ :=
  (seqRev n).headD 2

/-- `a n = A338073(n + 1) = PrimePi(A083758(n + 1))`: `1, 2, 5, 4, 13, 11, 7, 38, 9, 22, ...` -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.primeCounting (a083758 n)

/-- Conjecture in OEIS A338073: the sequence is a permutation of the positive integers other
than `3`, i.e. it takes no value twice and its values are exactly the `m` with `0 < m` and `m ≠ 3`. -/
theorem main :
    Function.Injective a ∧ Set.range a = {m : ℕ | 0 < m ∧ m ≠ 3} := by
  sorry

end OMA.S_oeis_a338073
