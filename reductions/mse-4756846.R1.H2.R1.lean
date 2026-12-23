import OMAReductions.R_mse_4756846_R1
import Mathlib

/-!
Small prime exponents first, then the tail.

Credit: @bigdegenenergy

The step `R1.H2` asks for a Fibonacci witness at every prime exponent `p = 2 * m + 1` for which
the index-two quotient `(2 ^ p + 1) / 3` is not prime. Below `128` the primes with a prime
index-two quotient are exactly the fourteen exponents of `R1.base_two_cases`, so the remaining
primes below `128` form an explicit list of sixteen exponents.

* `H1`: witnesses at `p = 71, 83, 109`. The quotients at `n = 8, 3, 4` are prime, with
  107, 39 and 76 digits.
* `H2`: witnesses at the other thirteen exponents below `128`. Probable-prime quotients are known,
  for example at `(p, n) = (29, 24), (37, 37), (41, 129), (47, 17), (59, 37), (89, 8), (97, 14),
  (103, 15)`.
* `H3`: the prime exponents from `128` on.

The split below `128` is checked case by case.
-/

namespace OMA.R_mse_4756846_R1_H2_R1

/-- Fibonacci witnesses at the exponents `71`, `83` and `109`. -/
def H1 : Prop := ∀ p ∈ ([71, 83, 109] : List ℕ), ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

/-- Fibonacci witnesses at the other prime exponents below `128` that are not base-two cases. -/
def H2 : Prop := ∀ p ∈ ([29, 37, 41, 47, 53, 59, 67, 73, 89, 97, 103, 107, 113] : List ℕ),
  ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ p + Nat.fib (n + 1) ^ p) / (Nat.fib n + Nat.fib (n + 1))).Prime

/-- The prime exponents from `128` on. -/
def H3 : Prop := ∀ m : ℕ, 1 ≤ m → 128 ≤ 2 * m + 1 → (2 * m + 1).Prime →
  ¬ ((2 ^ (2 * m + 1) + 1) / 3).Prime → ∃ n : ℕ, 1 < n ∧
  ((Nat.fib n ^ (2 * m + 1) + Nat.fib (n + 1) ^ (2 * m + 1)) /
    (Nat.fib n + Nat.fib (n + 1))).Prime

/-- Every odd prime below `128` is a base-two case or lies in one of the two lists. -/
private theorem small_split (m : ℕ) (hm : 1 ≤ m) (hb : 2 * m + 1 < 128) (hp : (2 * m + 1).Prime) :
    2 * m + 1 ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 31, 43, 61, 79, 101, 127] : List ℕ) ∨
    2 * m + 1 ∈ ([71, 83, 109] : List ℕ) ∨
    2 * m + 1 ∈ ([29, 37, 41, 47, 53, 59, 67, 73, 89, 97, 103, 107, 113] : List ℕ) := by
  have hm' : m < 64 := by omega
  interval_cases m <;> first
    | (left; decide)
    | (right; left; decide)
    | (right; right; decide)
    | (exfalso; norm_num at hp)

theorem main : H1 → H2 → H3 → OMA.R_mse_4756846_R1.H2 := by
  intro h1 h2 h3 m hm hp hw
  by_cases hb : 2 * m + 1 < 128
  · rcases small_split m hm hb hp with h | h | h
    · exact absurd (OMA.R_mse_4756846_R1.base_two_cases h) hw
    · exact h1 _ h
    · exact h2 _ h
  · exact h3 m hm (by omega) hp hw

end OMA.R_mse_4756846_R1_H2_R1
