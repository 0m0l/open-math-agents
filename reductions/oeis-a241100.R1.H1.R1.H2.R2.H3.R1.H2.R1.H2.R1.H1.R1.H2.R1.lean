import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @Pampasgras

/-
  The finite claim for 215 < n <= 230, split into 215 < n <= 225 and 225 < n <= 230.

  Each part is a finite computation: for each n in its range one explicit prime with n - 1 digits 1
  and leading digit 1 (a near-repunit 11...1e1...1 below 1333...3), with a primality certificate.
  It is a candidate below 2 * 10^(n-1), so the hypothesis of the claim fails at these lengths.
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a241100
open Finset

/-- For 215 < n <= 225: at a length with no candidate starting with 1, one of the eight numbers
a11...1 (a = 2, ..., 9) is a prime below or equal to a given candidate. -/
def H1 : Prop :=
  ∀ n : ℕ, 215 < n → n ≤ 225 → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

/-- For 225 < n <= 230: at a length with no candidate starting with 1, one of the eight numbers
a11...1 (a = 2, ..., 9) is a prime below or equal to a given candidate. -/
def H2 : Prop :=
  ∀ n : ℕ, 225 < n → n ≤ 230 → (∀ t : ℕ, IsCandidate n t → 2 * 10 ^ (n - 1) ≤ t) →
    ∀ q : ℕ, IsCandidate n q → ∃ a : ℕ, 2 ≤ a ∧ a < 10 ∧
      (a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j).Prime ∧
      a * 10 ^ (n - 1) + ∑ j ∈ range (n - 1), 10 ^ j ≤ q

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn hn'
  rcases Nat.lt_or_ge 225 n with h | h
  · exact h2 n h hn'
  · exact h1 n hn h

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
