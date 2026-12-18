import OMAReductions.R_oeis_a241100_R1_H1_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R1 of step oeis-a241100.R1.H1.R1.H2
-- Credit: @Pampasgras

/-
  Finite settlement of the 1-heavy least-candidate claim for 30 < n <= 70,
  leaving the unbounded tail n > 70 as a leftover.

  H1 is a finite computation: for each n the least candidate a(n) is a
  near-repunit with n - 1 digits 1 (a(31) = 1111111111111111111111141111111,
  ..., a(70) = 1111111111111111111111111111111111111111111111111111111111111117111111);
  it needs a primality certificate for a(n) and a compositeness witness for
  every smaller n-digit number with n - 1 equal digits.
  H2 is the open part of C. Wu's conjecture.
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R1

open OMA.S_oeis_a241100

/-- A least 1-heavy n-digit candidate exists on the finite range 30 < n <= 70. -/
def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 70 → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧
      n - 1 ≤ (Nat.digits 10 p).count 1

/-- A least 1-heavy n-digit candidate exists for every n > 70. -/
def H2 : Prop :=
  ∀ n : ℕ, 70 < n → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧
      n - 1 ≤ (Nat.digits 10 p).count 1

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 70 n with hgt | hle
  · exact h2 n hgt
  · exact h1 n hn hle

end OMA.R_oeis_a241100_R1_H1_R1_H2_R1
