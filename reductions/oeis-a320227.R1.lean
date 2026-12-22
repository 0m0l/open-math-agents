import OMAStatements.S_oeis_a320227

-- Reduction oeis-a320227.R1 of A320227: Number of pairs of coprime terms in the finite Collatz trajectory of n.
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The target is a conditional statement: IF every positive integer has a finite trajectory to 1, THEN
-- the fibers of the pair count have a specific shape (even q: only finitely many starts outside the
-- explicit family, the two largest of them 1 apart; odd q: a finite fiber whose two largest starts
-- are 2 apart). Three independent parts:
-- H1: the assumption, that is the Collatz problem for the map n -> n / 2, n -> 3n + 1.
-- H2: the conclusion about the even q, under that assumption.
-- H3: the conclusion about the odd q, under that assumption.
-- main: feed H1 into H2 and H3.

open OMA.S_oeis_a320227

namespace OMA.R_oeis_a320227_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ xs, Trajectory n xs

def H2 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ xs, Trajectory n xs) → ∀ q : ℕ, 12 ≤ q → Even q →
    (fiber q \ evenFamily q).Finite ∧ lastGap (fiber q \ evenFamily q) 1

def H3 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ xs, Trajectory n xs) → ∀ q : ℕ, 11 ≤ q → Odd q →
    (fiber q).Finite ∧ lastGap (fiber q) 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a320227.main := by
  intro h1 h2 h3
  exact fun _ => ⟨h2 h1, h3 h1⟩

end OMA.R_oeis_a320227_R1
