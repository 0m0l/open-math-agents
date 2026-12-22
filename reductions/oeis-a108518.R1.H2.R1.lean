import OMAReductions.R_oeis_a108518_R1

namespace OMA.R_oeis_a108518_R1_H2_R1

open Nat

/-- Factorial prime-offset sieve: for `n ≥ 3` and any prime `m` in `(10^n, (10^n + 1)^2)`, `(10^n)! + m` has no prime divisor `≤ 10^n` and is prime whenever no prime `q > 10^n` with `q^2 ≤ (10^n)! + m` divides it. -/
def H1 : Prop :=
  ∀ n m : ℕ, 3 ≤ n → m.Prime → 10 ^ n < m → m < (10 ^ n + 1) ^ 2 →
    (∀ q : ℕ, q.Prime → 10 ^ n < q → q ^ 2 ≤ (10 ^ n)! + m → ¬ q ∣ (10 ^ n)! + m) →
    ((10 ^ n)! + m).Prime

/-- Existence of either `((10^n)! + 1).Prime` or a prime offset `10^n < m < (10^n + 1)^2` surviving prime division above `10^n` for `n ≥ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((10 ^ n)! + 1).Prime ∨
    ∃ m : ℕ, m.Prime ∧ 10 ^ n < m ∧ m < (10 ^ n + 1) ^ 2 ∧
      (∀ q : ℕ, q.Prime → 10 ^ n < q → q ^ 2 ≤ (10 ^ n)! + m → ¬ q ∣ (10 ^ n)! + m)

theorem main : H1 → H2 → OMA.R_oeis_a108518_R1.H2 := by
  intro h1 h2 n hn
  rcases h2 n hn with h_one | ⟨m, hm, hgt, hlt, hsieve⟩
  · refine ⟨1, ?_, h_one⟩
    have : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by decide)
    nlinarith
  · exact ⟨m, hlt, h1 n m hn hm hgt hlt hsieve⟩

end OMA.R_oeis_a108518_R1_H2_R1
