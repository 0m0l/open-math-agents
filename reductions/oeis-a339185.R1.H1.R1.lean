import OMAReductions.R_oeis_a339185_R1

-- Reduction oeis-a339185.R1.H1.R1 of step oeis-a339185.R1.H1
-- Credit: @AaronChapman
-- Split the finite H1 range at n = 8: small consecutive-prime windows (≤ 4289) vs larger ones
-- (up to ~1.05e6 for n = 13). Each band is an independent existential witness chase.

namespace OMA.R_oeis_a339185_R1_H1_R1

open OMA.S_oeis_a339185

/-- Small band: `2 < n ≤ 8` (witness primes ≤ 4289). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 8 → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

/-- Large band: `8 < n ≤ 14` (witness primes up to ~1.05e6). -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 14 → ∃ i : ℕ, (consecSum i n).primeFactorsList.length = n

theorem main : H1 → H2 → OMA.R_oeis_a339185_R1.H1 := by
  intro h1 h2 n hn hn14
  by_cases h : n ≤ 8
  · exact h1 n hn h
  · exact h2 n (by omega) hn14

end OMA.R_oeis_a339185_R1_H1_R1

-- retrigger check-proof
