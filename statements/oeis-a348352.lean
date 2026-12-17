import Mathlib

/-!
# A348352: primes matched with Lyndon words in reversed binary

Source: https://oeis.org/A348352 (Thomas Scheuerle, 2021)
Credit: @btodder

A328596 lists the positive integers whose reversed binary expansion (least significant bit first) is
a Lyndon word, i.e. a nonempty word that is lexicographically strictly smaller than each of its
nontrivial cyclic rotations, with $0 < 1$. It begins $1, 2, 4, 6, 8, 12, 14, \dots$

A348352 lists the primes $p$ such that $p - 1$ is in A328596 and there are as many terms of A328596
below $p - 1$ as there are primes below $p$; equivalently, if $p$ is the $m$-th prime then $p - 1$ is
the $m$-th term of A328596. Its known terms are $2, 3, 5, 7, 13, 233, 433, 27361, 121553, 30536929$.
The entry asks what would follow if this sequence is infinite; whether it is infinite is open.

`main` states that the sequence is infinite. `Nat.bits n` is the binary expansion of `n` with the
least significant bit first, which is the reversed binary expansion; `Nat.bits 0 = []` is not a
Lyndon word, so $0$ is not in A328596. Both `Nat.nth` enumerations below start at index $0$.
-/

namespace OMA.S_oeis_a348352

/-- A word is a Lyndon word: it is nonempty and lexicographically strictly smaller than each of its
nontrivial cyclic rotations. -/
def IsLyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ k, 0 < k → k < w.length → w < w.rotate k

/-- `n` is in A328596: its reversed binary expansion is a Lyndon word. -/
def IsA328596 (n : ℕ) : Prop :=
  IsLyndon n.bits

/-- `p` is in A348352: `p` is the `m`-th prime and `p - 1` is the `m`-th term of A328596. -/
def IsA348352 (p : ℕ) : Prop :=
  ∃ m : ℕ, Nat.nth Nat.Prime m = p ∧ Nat.nth IsA328596 m = p - 1

/-- The sequence A348352 is infinite. -/
theorem main : {p : ℕ | IsA348352 p}.Infinite := by
  sorry

end OMA.S_oeis_a348352
