import OMAReductions.R_oeis_a103959_R1

namespace OMA.R_oeis_a103959_R1_H2_R1

open OMA.S_oeis_a103959

/-- Modulo-6 admissibility and self-factor exclusion for `prime n * p - 2` (`n > 3000`): whenever `p = 3` or `(3 < p ∧ p % 3 = prime n % 3)` with `p.Prime`, `prime n * p - 2` is coprime to `2, 3, p` and is prime iff no prime `5 ≤ q` (`q ≠ p`, `q^2 ≤ prime n * p - 2`) divides it. -/
def H1 : Prop :=
  ∀ n p : ℕ, 3000 < n → p.Prime → p ≤ prime n →
    (p = 3 ∨ (3 < p ∧ p % 3 = prime n % 3)) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p →
      q ^ 2 ≤ prime n * p - 2 → ¬ q ∣ prime n * p - 2) →
    (prime n * p - 2).Prime

/-- Existence of an odd prime `p ≤ prime n` (`n > 3000`) with `p = 3` or `p ≡ prime n (mod 3)` surviving trial division by primes `5 ≤ q ≤ √(prime n * p - 2)` (`q ≠ p`). -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    ∃ p : ℕ, p.Prime ∧ p ≤ prime n ∧
      (p = 3 ∨ (3 < p ∧ p % 3 = prime n % 3)) ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → q ≠ p →
        q ^ 2 ≤ prime n * p - 2 → ¬ q ∣ prime n * p - 2)

theorem main : H1 → H2 → OMA.R_oeis_a103959_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨p, hp, hle, hmod3, hsieve⟩ := h2 n hn
  exact ⟨p, hp, hle, h1 n p hn hp hle hmod3 hsieve⟩

end OMA.R_oeis_a103959_R1_H2_R1
