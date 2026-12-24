import OMAReductions.R_mo_501356_R1_H1_R1
import Mathlib

-- Reduction mo-501356.R1.H1.R1.H2.R1 of step mo-501356.R1.H1.R1.H2.
-- Credit: @bigdegenenergy
-- The disjunction (two odd square-index primes + 4, or four odd ones) and the index bound are
-- dropped: one uniform four-term statement is enough, and the bound i ≤ √(2n) is derived here.
-- H1 is the open tail n > 1000000. H2 is the finite range 10286 < n ≤ 1000000, which is meant to
-- be closed by a kernel computation. H1 is still an open conjecture of the same kind.

namespace OMA.R_mo_501356_R1_H1_R1_H2_R1

open OMA.S_mo_501356

/-- Open tail: every even number above 2000000 is a sum of four odd square-index primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    ∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m

/-- Finite range: the same four-term statement for 10286 < n ≤ 1000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 10286 < n → n ≤ 1000000 →
    ∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m

theorem main : H1 → H2 → OMA.R_mo_501356_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  have h : ∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + squareIndexPrime m := by
    by_cases hc : n ≤ 1000000
    · exact h2 n hn hc
    · exact h1 n (by omega)
  obtain ⟨i, j, k, m, hm, hmk, hkj, hji, heq⟩ := h
  refine Or.inr ⟨i, j, k, m, hm, hmk, hkj, hji, ?_, heq⟩
  rw [Nat.le_sqrt]
  have hsq : i ^ 2 + 1 ≤ squareIndexPrime i :=
    OMA.R_mo_501356_R1.squareIndexPrime_ge_sq (by omega)
  nlinarith

end OMA.R_mo_501356_R1_H1_R1_H2_R1
