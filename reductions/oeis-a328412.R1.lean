import OMAStatements.S_oeis_a328412

-- Reduction oeis-a328412.R1 of A328412: Number of solutions to (Z/mZ)* = C2 X C(2n), where (Z/mZ)* is the multiplicative group of integers modulo m.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A328412: the two conjectures in the entry, separated

The entry states two independent conjectures about `c n`, the number of `m` with
`(Z/mZ)* = C_2 x C_(2n)`:

1. every natural number occurs as some `c n` (A328416 > 0 everywhere);
2. the sequence is unbounded (A328417 and A328418 are infinite).

The pinned statement is their conjunction, so it splits with no loss into `H1` and `H2` below.
They are logically independent: an unbounded sequence may still miss values, and a sequence taking
every value may be bounded (e.g. `n |-> n mod 2` takes both values and is bounded), so neither
hypothesis follows from the other and neither is implied by the target's own definition.
-/

namespace OMA.R_oeis_a328412_R1

open OMA.S_oeis_a328412

/-- `H1`: every natural number occurs, `∀ v, ∃ n ≥ 1, c n = v` (A328416 is positive everywhere). -/
def H1 : Prop := ∀ v : ℕ, ∃ n : ℕ, 1 ≤ n ∧ c n = v

/-- `H2`: the sequence is unbounded, `∀ B, ∃ n ≥ 1, B < c n` (A328417, A328418 infinite). -/
def H2 : Prop := ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < c n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328412.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a328412_R1
