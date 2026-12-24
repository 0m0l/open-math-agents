import OMAReductions.R_oeis_a353408_R1_H1_R1
import Mathlib

/-
  Threshold split for H1 of oeis-a353408.R1.H1.R1 at N = 1000.
  For N ≤ 1000, q = 1031 is prime and (11 + 1031) / 2 = 521 is prime.
  The leftover is the same statement for N > 1000.
-/

namespace OMA.R_oeis_a353408_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 1000 → ∃ q : ℕ, N < q ∧ q.Prime ∧ ((11 + q) / 2).Prime

def H2 : Prop :=
  ∀ N : ℕ, 1000 < N → ∃ q : ℕ, N < q ∧ q.Prime ∧ ((11 + q) / 2).Prime

theorem H1_holds : H1 := by
  intro N hN
  exact ⟨1031, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a353408_R1_H1_R1.H1 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 1000 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_oeis_a353408_R1_H1_R1_H1_R1
