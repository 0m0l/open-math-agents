import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @Pampasgras

/-
  Finite settlement for 200 < n <= 341, leaving the unbounded tail n > 341 as a leftover
  (continuing the finite split pattern of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1).

  H1 is a finite computation. For 200 < n <= 341 the number 1dd...d (d = 3, 7, 9) has a prime
  factor below 2000 or fails the base-2 Fermat test, except for d = 9 at n = 237 and n = 249.
  At those two lengths one explicit prime with n - 1 digits 1 and leading digit 1 lies below
  1333...3 (a near-repunit 11...1e1...1, certified by a Pocklington primality certificate);
  it is a candidate below 1999...9.
  H2 is the same claim for n > 341; it is still open (C. Wu's conjecture on A241100). The next
  base-2 probable prime of the form 1dd...d is 1333...3 with n = 342.
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a241100
open Finset

/-- For 200 < n <= 341: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 341 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- For n > 341: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H2 : Prop :=
  ∀ n : ℕ, 341 < n → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 341 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
