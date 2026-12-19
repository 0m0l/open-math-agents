import OMAStatements.S_oeis_a018890

-- Reduction oeis-a018890.R1 of oeis-a018890.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (8042 < n, n ≤ 20000); H2 is the open tail n > 20000.
-- Search (batch3.py, cube DP): every 8042 < n ≤ 10^6 is a sum of at most 7 positive cubes; H1 witnesses are explicit lists of at most 7 cubes (cheap to check).
-- Note: Siksek (2016, Algebra & Number Theory 10) proved every integer > 454 is a sum of at most seven positive cubes, which implies the registered statement; H2 would be a formalization of that theorem. Joshua decision 5:16 PM PT Sun Nov 29: file this as the finite/tail split so H1 is a cheap explicit-cube step.

namespace OMA.R_oeis_a018890_R1

open OMA.S_oeis_a018890

/-- Finite range: the statement for `8042 < n` and `n ≤ 20000`. -/
def H1 : Prop := ∀ n : ℕ, 8042 < n → n ≤ 20000 → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

/-- Open tail: the statement for every `n > 20000`. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a018890.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a018890_R1
