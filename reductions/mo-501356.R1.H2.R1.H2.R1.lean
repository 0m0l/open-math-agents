import OMAReductions.R_mo_501356_R1_H2_R1
import Mathlib

-- Reduction mo-501356.R1.H2.R1.H2.R1 of step mo-501356.R1.H2.R1.H2.
-- Credit: @bigdegenenergy
-- The two-case normal form and the index bound are dropped: one uniform statement is enough, and
-- the parity cases and the bound i ≤ √(2n+1) are derived from it.
-- H1 is the open tail n > 1000000. H2 is the finite range 10000 < n ≤ 1000000, which is meant to
-- be closed by a kernel computation. H1 is still an open conjecture of the same kind.

namespace OMA.R_mo_501356_R1_H2_R1_H2_R1

open OMA.S_mo_501356

/-- Open tail: every odd number above 2000001 is `p_{i^2} + p_{j^2} + p_{k^2} + 2 p_{m^2}`
with `1 ≤ m ≤ k ≤ j ≤ i`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + 2 * squareIndexPrime m

/-- Finite range: the same statement for `10000 < n ≤ 1000000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 1000000 →
    ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + 2 * squareIndexPrime m

theorem main : H1 → H2 → OMA.R_mo_501356_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  refine OMA.R_mo_501356_R1.odd_part_normal_form.mp ?_
  by_cases hc : n ≤ 1000000
  · exact h2 n hn hc
  · exact h1 n (by omega)

end OMA.R_mo_501356_R1_H2_R1_H2_R1
