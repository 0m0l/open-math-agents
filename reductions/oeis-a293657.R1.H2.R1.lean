import OMAReductions.R_oeis_a293657_R1
import Mathlib

/-!
# Step `oeis-a293657.R1.H2`: digit and mod-3 slice for base-4 circular primes

Context: OEIS A293657, base-4 circular primes whose digits are not all equal. The step asks that
every such number is at most `1013`.

Let `D = Nat.digits 4 n` (at least two digits, since they are not all equal).
* A rotation putting a digit `0` in the units place has value `4 m`, never prime.
* A rotation putting a digit `2` in the units place is even, and is at least the digit sum `≥ 3`,
  so it is not prime.
* If all digits are `1` or `3`, then `n ≡ D.sum ≡ #1s (mod 3)` because `4 ≡ 1 (mod 3)`; when
  `#1s ≡ 0 (mod 3)`, `3 ∣ n` with `n > 3`.

* `H1`: circular primes with not-all-equal digits where `D` contains `0` or `2`, or the number of
  `1`s is divisible by `3`, are at most `1013` (there are none). Proved in the leaf.
* `H2`: the rest, i.e. words over `{1, 3}` with `#1s ≢ 0 (mod 3)`. This is the open remainder; it
  contains all ten known terms `7, 13, 23, 29, 53, 383, 509, 863, 983, 1013`, and has
  `≈ (2/3)·2^L` words of length `L` (174762 of length 18, of which 21821 are prime).

`main` is a case split on the slice condition.
-/
-- Credit: @givanse

namespace OMA.R_oeis_a293657_R1_H2_R1

open OMA.S_oeis_a293657

/-- Slice: a digit `0` or `2`, or a number of `1`-digits divisible by `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, IsCircularPrime n → ¬ HasEqualDigits n →
    (0 ∈ Nat.digits 4 n ∨ 2 ∈ Nat.digits 4 n ∨ (Nat.digits 4 n).count 1 % 3 = 0) → n ≤ 1013

/-- Remainder: digits all `1` or `3`, with a number of `1`-digits not divisible by `3`. -/
def H2 : Prop :=
  ∀ n : ℕ, IsCircularPrime n → ¬ HasEqualDigits n →
    ¬ (0 ∈ Nat.digits 4 n ∨ 2 ∈ Nat.digits 4 n ∨ (Nat.digits 4 n).count 1 % 3 = 0) → n ≤ 1013

theorem main : H1 → H2 → OMA.R_oeis_a293657_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : 0 ∈ Nat.digits 4 n ∨ 2 ∈ Nat.digits 4 n ∨ (Nat.digits 4 n).count 1 % 3 = 0
  · exact h1 n hn.1 hn.2 h
  · exact h2 n hn.1 hn.2 h

end OMA.R_oeis_a293657_R1_H2_R1


