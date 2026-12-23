import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2
-- Credit: @Pampasgras

/-
  Finite settlement for 150 < n <= 200, leaving the unbounded tail n > 200 as a leftover
  (continuing the finite split pattern of reduction oeis-a241100.R1.H1.R1.H2.R2.H1.R1).

  H1 is a finite computation: for each such n one explicit prime with n - 1 digits 1 and leading
  digit 1 lies below 1333...3 (a near-repunit 11...1e1...1), certified by a Pocklington primality
  certificate. Such a prime is a candidate of length n.
  H2 is the same claim for n > 200; it is still open (C. Wu's conjecture on A241100).
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a241100

/-- For 150 < n <= 200 some prime of length n has all but at most one decimal digit equal. -/
def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 200 → ∃ q : ℕ, IsCandidate n q

/-- For n > 200 some prime of length n has all but at most one decimal digit equal. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → ∃ q : ℕ, IsCandidate n q

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H1_R1_H2_R1
