import OMAReductions.R_mo_501356_R1
import Mathlib

-- Reduction mo-501356.R1.H1.R1 of step mo-501356.R1.H1.
-- Credit: @bigdegenenergy
-- Split of the parity-normalized even conjecture at the threshold 10286: a finite range
-- 3286 < n ≤ 10286 (closable by a kernel computation of the square-index primes up to 20572)
-- and the open tail 10286 < n.

namespace OMA.R_mo_501356_R1_H1_R1

open OMA.S_mo_501356

/-- Finite range `3286 < n ≤ 10286` of the even normal form. -/
def H1 : Prop :=
  ∀ n : ℕ, 3286 < n → n ≤ 10286 →
    (∃ i j : ℕ, 2 ≤ j ∧ j ≤ i ∧ i ≤ (2 * n).sqrt ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + 4) ∨
    (∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ (2 * n).sqrt ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m)

/-- Open tail `10286 < n` of the even normal form. -/
def H2 : Prop :=
  ∀ n : ℕ, 10286 < n →
    (∃ i j : ℕ, 2 ≤ j ∧ j ≤ i ∧ i ≤ (2 * n).sqrt ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + 4) ∨
    (∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ (2 * n).sqrt ∧
      2 * n = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m)

theorem main : H1 → H2 → OMA.R_mo_501356_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10286
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_mo_501356_R1_H1_R1
