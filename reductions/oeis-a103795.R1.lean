import OMAStatements.S_oeis_a103795

-- Reduction oeis-a103795.R1 of oeis-a103795.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (2 ≤ n, n ≤ 11); H2 is the open tail n > 11.
-- H1 (n ≤ 11, primes 3..31) is a finite witness check: b = 2 works except prime(10) = 29, where b = 7 gives a 24-digit prime. Local PARI/GP finds a witness b for every n ≤ 40 (prime(40) = 173), largest 326 digits; BPSW, not a certificate

namespace OMA.R_oeis_a103795_R1

open OMA.S_oeis_a103795

/-- Finite range: the statement for `2 ≤ n` and `n ≤ 11`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 11 → ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime n + 1) ∧ Nat.Prime ((b ^ nthPrime n + 1) / (b + 1))

/-- Open tail: the statement for every `n > 11`. -/
def H2 : Prop := ∀ n : ℕ, 11 < n → ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime n + 1) ∧ Nat.Prime ((b ^ nthPrime n + 1) / (b + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103795.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 11
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a103795_R1
