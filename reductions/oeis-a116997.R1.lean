import OMAStatements.S_oeis_a116997
import Mathlib

/-!
# Reduction oeis-a116997.R1: the first seven iterations, and the tail

A116997 conjectures that the chains `m ↦ m - g(m)` (with `g` the number of unordered
Goldbach representations of `m`) are arbitrarily long: for every `L` some even `2n`
keeps `L` consecutive iterates even.

This file proves the base case `L ≤ 7` outright: the chain from `50` is
`50, 46, 42, 38, 36, 32, 30`, whose entries are all even, so `n = 25` witnesses every
`L ≤ 7`.  The kernel checks each step by `decide`.

What is left is the open tail `L > 7`.  It is split into the odd and the even values of
`L` (`H1` and `H2`); each of the two is strictly weaker than the target, and together
they are exactly the target with the base case removed.  The difficulty of the problem
-- controlling the parity of the Goldbach count along the chain -- is untouched.
-/

-- Credit: @hafidh561

namespace OMA.R_oeis_a116997_R1
open OMA.S_oeis_a116997

/-- One step of the chain from 50. -/
theorem goldbachStep_50 : goldbachStep 50 = 46 := by decide

/-- One step of the chain from 50. -/
theorem goldbachStep_46 : goldbachStep 46 = 42 := by decide

/-- One step of the chain from 50. -/
theorem goldbachStep_42 : goldbachStep 42 = 38 := by decide

/-- One step of the chain from 50. -/
theorem goldbachStep_38 : goldbachStep 38 = 36 := by decide

/-- One step of the chain from 50. -/
theorem goldbachStep_36 : goldbachStep 36 = 32 := by decide

/-- One step of the chain from 50. -/
theorem goldbachStep_32 : goldbachStep 32 = 30 := by decide

/-- The base case: every `L ≤ 7` is witnessed by `n = 25`, since the seven iterates
`50, 46, 42, 38, 36, 32, 30` of `goldbachStep` are all even. -/
theorem base (L : ℕ) (hL : L ≤ 7) :
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n)) := by
  refine ⟨25, by norm_num, fun k hk => ?_⟩
  have hk7 : k < 7 := by omega
  interval_cases k <;> decide

/-- The open tail at odd `L`. -/
def H1 : Prop :=
  ∀ L : ℕ, 7 < L → L % 2 = 1 →
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n))

/-- The open tail at even `L`. -/
def H2 : Prop :=
  ∀ L : ℕ, 7 < L → L % 2 = 0 →
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a116997.main := by
  intro h1 h2 L
  by_cases hL : L ≤ 7
  · exact base L hL
  · have h7 : 7 < L := by omega
    rcases Nat.mod_two_eq_zero_or_one L with h | h
    · exact h2 L h7 h
    · exact h1 L h7 h

end OMA.R_oeis_a116997_R1
