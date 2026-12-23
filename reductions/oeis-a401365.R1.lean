import OMAStatements.S_oeis_a401365

-- Reduction oeis-a401365.R1 of oeis-a401365.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 100000); H2 is the open tail n > 100000.
-- Numerically checked for every 1 ≤ n ≤ 4·10^8: S(n) = -Σ_{k≤n} λ(k)χ_{-4}(k) and the inner sum stays ≥ 1, so S(n) < 0 throughout.

namespace OMA.R_oeis_a401365_R1

open OMA.S_oeis_a401365

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 100000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100000 → S n < 0

/-- Open tail: the statement for every `n > 100000`. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → S n < 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401365.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a401365_R1
