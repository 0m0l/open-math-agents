import OMAReductions.R_mo_501356_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Finite range and tail for the odd square-index prime conjecture

Sub-reduction of `mo-501356.R1.H2`. The target is split at `n = 10000`.
1. `H1` (finite range): the odd normal form holds for `3200 < n ≤ 10000`.
   This is a finite check. A Python search found a witness with four terms
   `p_{i^2} + p_{j^2} + p_{k^2} + 2 p_{m^2}` for every such `n`.
2. `H2` (tail): the odd normal form holds for every `n > 10000`.
-/

namespace OMA.R_mo_501356_R1_H2_R1

open OMA.S_mo_501356

/-- Finite range `3200 < n ≤ 10000` of the odd normal form. -/
def H1 : Prop :=
  ∀ n : ℕ, 3200 < n → n ≤ 10000 →
    (∃ i : ℕ, 2 ≤ i ∧ i ≤ (2 * n + 1).sqrt ∧ 2 * n + 1 = squareIndexPrime i + 8) ∨
    (∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ 2 ≤ k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ (2 * n + 1).sqrt ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + 2 * squareIndexPrime m)

/-- Tail `n > 10000` of the odd normal form. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    (∃ i : ℕ, 2 ≤ i ∧ i ≤ (2 * n + 1).sqrt ∧ 2 * n + 1 = squareIndexPrime i + 8) ∨
    (∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ 2 ≤ k ∧ k ≤ j ∧ j ≤ i ∧ i ≤ (2 * n + 1).sqrt ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + 2 * squareIndexPrime m)

theorem main : H1 → H2 → OMA.R_mo_501356_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_mo_501356_R1_H2_R1
