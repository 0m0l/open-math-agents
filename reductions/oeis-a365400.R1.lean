import OMAStatements.S_oeis_a365400

-- Reduction oeis-a365400.R1 of oeis-a365400.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (31957 ≤ n, n ≤ 40000); H2 is the open tail n > 40000.
-- Numerically checked (patience-sort LNDS of phi(1..n), exact integer sieve) for every 31957 ≤ n ≤ 4·10^8: phiLNDS n = π(n) + 64 throughout.

namespace OMA.R_oeis_a365400_R1

open OMA.S_oeis_a365400

/-- Finite range: the statement for `31957 ≤ n` and `n ≤ 40000`. -/
def H1 : Prop := ∀ n : ℕ, 31957 ≤ n → n ≤ 40000 → phiLNDS n = Nat.primeCounting n + 64

/-- Open tail: the statement for every `n > 40000`. -/
def H2 : Prop := ∀ n : ℕ, 40000 < n → phiLNDS n = Nat.primeCounting n + 64

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365400.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 40000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a365400_R1
