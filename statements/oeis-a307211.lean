import Mathlib

/-!
# A307211: a(n) = the maximum first open number for prime(n).

Source: https://oeis.org/A307211
Credit: @moopmopper

Conjectures in the entry:
Conjecture 1: a(n) <= prime(n)^1.75.
Conjecture 2: a(n) <= prime(n) * (prime(n) - 1) / 2, n >= 5.

Conventions:
* Definition from the entry: let P = prime(n). A positive integer d is open for c and P if d has
  no remainder which is the same as, or is the negative of, the remainder of c modulo any prime
  p <= P, i.e. d is congruent neither to c nor to -c modulo every prime p <= P. The first open
  number for c is the least open d >= 1, and a(n) is the largest first open number over all
  positive integers c.
* `firstOpen P c` is an `sInf`; an open d always exists (by the Chinese remainder theorem, as at
  most two residues are excluded modulo each prime p, and only one modulo 2), so this is a
  genuine minimum. `a n` is an `sSup` over c >= 1; first open numbers depend only on c modulo
  the product of the primes <= P, so the set is finite and this is a genuine maximum.
* Offset 1: prime(n) = `Nat.nth Nat.Prime (n - 1)`. Conjecture 1 is stated for every n >= 1
  (no range is given in the entry), with prime(n)^1.75 = prime(n)^(7/4) as a real power.
  Conjecture 2 is stated for n >= 5; prime(n) * (prime(n) - 1) is even, so the division by 2
  is exact.
* The entry states two conjectures; the statement is their conjunction.
-/

namespace OMA.S_oeis_a307211

/-- `d` is open for `c` and `P`: for every prime `p ≤ P`, `d` is congruent neither to `c` nor to
`-c` modulo `p`. -/
def IsOpen (P c d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ P → ¬ d ≡ c [MOD p] ∧ ¬ p ∣ d + c

/-- The first open number for `c` and `P`: the least `d ≥ 1` that is open for `c` and `P`. -/
noncomputable def firstOpen (P c : ℕ) : ℕ := sInf {d : ℕ | 1 ≤ d ∧ IsOpen P c d}

/-- A307211 (offset 1): the maximum, over all positive integers `c`, of the first open number
for `c` and `P = prime(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {x : ℕ | ∃ c : ℕ, 1 ≤ c ∧ firstOpen (Nat.nth Nat.Prime (n - 1)) c = x}

theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ ((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) ^ (7 / 4 : ℝ)) ∧
    (∀ n : ℕ, 5 ≤ n →
      a n ≤ Nat.nth Nat.Prime (n - 1) * (Nat.nth Nat.Prime (n - 1) - 1) / 2) := by
  sorry

end OMA.S_oeis_a307211
