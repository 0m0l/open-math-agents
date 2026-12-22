import OMAReductions.R_oeis_a103960_R1

namespace OMA.R_oeis_a103960_R1_H2_R1

open OMA.S_oeis_a103960

/-- Modulo-6 and both-factor exclusion sieve for `prime n * p - 2` (`n > 10000`): whenever `p = 3` or `(3 < p ∧ p % 3 = prime n % 3)` with `p.Prime ∧ p ≤ prime n`, `prime n * p - 2` has no divisor among `{2, 3, p, prime n}`, reducing primality to primes `5 ≤ q` (`q ≠ p`, `q ≠ prime n`) up to `√(prime n * p - 2)`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 10000 < n → p.Prime → p ≤ prime n →
    (p = 3 ∨ (3 < p ∧ p % 3 = prime n % 3)) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p → q ≠ prime n →
      q ^ 2 ≤ prime n * p - 2 → ¬ q ∣ prime n * p - 2) →
    (prime n * p - 2).Prime

/-- Existence of an admissible prime `p ≤ prime n` (`n > 10000`) surviving prime trial division for `5 ≤ q ≤ √(prime n * p - 2)` outside `{p, prime n}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    ∃ p : ℕ, p.Prime ∧ p ≤ prime n ∧
      (p = 3 ∨ (3 < p ∧ p % 3 = prime n % 3)) ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p → q ≠ prime n →
        q ^ 2 ≤ prime n * p - 2 → ¬ q ∣ prime n * p - 2)

theorem main : H1 → H2 → OMA.R_oeis_a103960_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨p, hp, hle, hmod3, hsieve⟩ := h2 n hn
  exact ⟨p, hp, hle, h1 n p hn hp hle hmod3 hsieve⟩

end OMA.R_oeis_a103960_R1_H2_R1
