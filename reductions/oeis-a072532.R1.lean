import OMAStatements.S_oeis_a072532

-- Reduction oeis-a072532.R1 of oeis-a072532.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 ≤ n, n ≤ 20); H2 is the open tail n > 20.
-- H1 (n ≤ 20) is a finite check: local PARI/GP computes a(n) for n ≤ 60 (a(60) has 88 digits; BPSW primality, all smaller k composite) and finds k < a(n−1) every time; for n ≤ 20, a(n) has at most 18 digits and k ≤ 26

namespace OMA.R_oeis_a072532_R1

open OMA.S_oeis_a072532

/-- Finite range: the statement for `3 ≤ n` and `n ≤ 20`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 20 → ∀ k : ℕ, a n = k * a (n - 1) - 1 → k < a (n - 1)

/-- Open tail: the statement for every `n > 20`. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → ∀ k : ℕ, a n = k * a (n - 1) - 1 → k < a (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072532.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a072532_R1
