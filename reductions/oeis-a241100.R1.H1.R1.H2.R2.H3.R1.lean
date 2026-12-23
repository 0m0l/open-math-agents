import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H3.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H3
-- Credit: @Pampasgras

/-
  Finite settlement for 30 < n <= 150, leaving the unbounded tail n > 150 as a leftover
  (same pattern as reduction oeis-a241100.R1.H1.R1.H2.R1 on the other route).

  H1 is a finite computation: for each such n one explicit prime with n - 1 digits 1 and leading
  digit 1 lies below 1333...3 (a near-repunit 11...1e1...1), certified by a Pocklington primality
  certificate. It is a candidate below 2 * 10^(n-1), so the hypothesis of H3 fails at these lengths.
  H2 is the same claim for n > 150; it is still open (C. Wu's conjecture on A241100).
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1

open OMA.S_oeis_a241100
open Finset

/-- For 30 < n <= 150: at a length with no candidate starting with 1, one of the eight numbers
a11...1 (a = 2, ..., 9) is a prime below or equal to a given candidate. -/
def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 150 → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

/-- For n > 150: at a length with no candidate starting with 1, one of the eight numbers
a11...1 (a = 2, ..., 9) is a prime below or equal to a given candidate. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2.H3 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1
