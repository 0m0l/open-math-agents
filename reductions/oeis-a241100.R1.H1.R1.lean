import OMAReductions.R_oeis_a241100_R1

/-
  Finite settlement of the 1-heavy least-candidate claim for 1 <= n <= 30,
  leaving the unbounded tail n > 30 as a leftover.
-/

namespace OMA.R_oeis_a241100_R1_H1_R1

open OMA.S_oeis_a241100

/-- A least 1-heavy n-digit candidate exists on the finite range 1 <= n <= 30. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 30 → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧
      n - 1 ≤ (Nat.digits 10 p).count 1

/-- A least 1-heavy n-digit candidate exists for every n > 30. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧
      n - 1 ≤ (Nat.digits 10 p).count 1

theorem main : H1 → H2 → OMA.R_oeis_a241100_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 30 n with hgt | hle
  · exact h2 n hgt
  · exact h1 n hn hle

end OMA.R_oeis_a241100_R1_H1_R1
