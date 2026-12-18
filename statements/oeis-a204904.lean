import Mathlib

/-!
# The first pair of odd primes whose difference is divisible by n

Source: https://oeis.org/A204904
Credit: @holoiii

The PARI program in A204904 searches first by increasing larger prime, then by
increasing smaller prime. Robert Israel's conditional claim compares this
difference with A109043, defined by https://oeis.org/A109043 as the lcm of n and 2.
-/

namespace OMA.S_oeis_a204904

/-- Every positive even integer is the gap between arbitrarily large consecutive primes. -/
def Polignac : Prop :=
  ∀ k : ℕ, 0 < k → ∀ bound : ℕ, ∃ p : ℕ,
    bound < p ∧ p.Prime ∧ (p + 2 * k).Prime ∧
      ∀ r : ℕ, p < r → r < p + 2 * k → ¬ r.Prime

/-- The larger prime is p and the smaller prime is q. -/
def eligible (n p q : ℕ) : Prop :=
  2 < q ∧ q < p ∧ q.Prime ∧ p.Prime ∧ n ∣ (p - q)

theorem main : Polignac → ∀ n : ℕ, 0 < n → ∃ p q : ℕ,
    eligible n p q ∧
    (∀ p' q' : ℕ, eligible n p' q' → p < p' ∨ (p = p' ∧ q ≤ q')) ∧
    p - q = Nat.lcm n 2 := by
  sorry

end OMA.S_oeis_a204904
