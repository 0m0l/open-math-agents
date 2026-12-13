import Mathlib

/-!
# A234962: Primes missing from the tree generated at A234960.

Source: https://oeis.org/A234962
Credit: @moopmopper

Comment in the entry: According to the conjecture at A234961, the limiting relative density of
these primes is 1. (A234960 states it as: Conjecture: the limiting relative density of
generated primes is 0.)

Conventions:
* The tree T of A234960: 2 is in T; if p is in T, then the greatest prime < 2p and the least
  prime > 2p are in T. It is encoded as the inductive predicate `InTree` (the least set closed
  under these rules). For p >= 2 a prime < 2p exists, so `prevPrime (2 * p)` (computed with
  `Nat.findGreatest`) is the intended prime.
* The terms are the primes p with p not in T. Relative density among the primes: the number of
  terms <= N divided by primepi(N) (`Nat.primeCounting N`) tends to 1 as N tends to infinity.
-/

namespace OMA.S_oeis_a234962

open Filter

/-- The greatest prime `< m` (meaningful for `m ≥ 3`). -/
def prevPrime (m : ℕ) : ℕ := Nat.findGreatest Nat.Prime (m - 1)

/-- The least prime `> m`. -/
def nextPrime (m : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (m + 1))

/-- Membership in the tree of primes of A234960: `2` is in it, and with `p` it contains the
greatest prime below `2 * p` and the least prime above `2 * p`. -/
inductive InTree : ℕ → Prop
  | base : InTree 2
  | down {p : ℕ} : InTree p → InTree (prevPrime (2 * p))
  | up {p : ℕ} : InTree p → InTree (nextPrime (2 * p))

open Classical in
theorem main :
    Tendsto (fun N : ℕ =>
        (Nat.count (fun p => p.Prime ∧ ¬ InTree p) (N + 1) : ℝ) / (Nat.primeCounting N : ℝ))
      atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a234962
