import OMAStatements.S_oeis_a399903

-- Reduction oeis-a399903.R1 of A399903: Partial sums missed by the greedy grasshopper infinite barrycade (recursively defined family of permutations of the positive integ
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a399903_R1

open OMA.S_oeis_a399903

/-- Existence of the greedy table: at each blocked target, an eligible helper exists. -/
def H1 : Prop :=
  ∃ rows cuts : ℕ → ℕ → ℕ, IsConstruction rows cuts

/-- The global missed-sum assertion for any table satisfying the greedy rules. -/
def H2 : Prop :=
  ∀ rows cuts : ℕ → ℕ → ℕ, IsConstruction rows cuts →
    {s : ℕ | 0 < s ∧ ∀ r c : ℕ, 0 < c → sumPrefix rows r c ≠ s}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399903.main := by
  intro hconstruct hmissed
  obtain ⟨rows, cuts, hrows⟩ := hconstruct
  exact ⟨rows, cuts, hrows, hmissed rows cuts hrows⟩

end OMA.R_oeis_a399903_R1
