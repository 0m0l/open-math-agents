import OMAStatements.S_oeis_a371512

-- Reduction oeis-a371512.R1 of oeis-a371512.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 < n, n ≤ 40); H2 is the open tail n > 40.
-- Numerically checked for every 3 < n ≤ 60: the least Good prime has n-1 base-n digits (all of 1..n-2 plus one repeat d; d = 2 iff n ≡ 3 mod 4), so its digit sum matches; primes for n ≤ 40 proven with PARI/GP isprime, smaller candidates rejected by Miller-Rabin compositeness.

namespace OMA.R_oeis_a371512_R1

open OMA.S_oeis_a371512

/-- Finite range: the statement for `3 < n` and `n ≤ 40`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 40 → (Nat.digits n (a n)).sum = (if n % 4 = 3 then 2 else 1) + (n - 2) * (n - 1) / 2

/-- Open tail: the statement for every `n > 40`. -/
def H2 : Prop := ∀ n : ℕ, 40 < n → (Nat.digits n (a n)).sum = (if n % 4 = 3 then 2 else 1) + (n - 2) * (n - 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a371512.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 40
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a371512_R1
