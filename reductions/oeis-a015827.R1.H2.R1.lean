import OMAReductions.R_oeis_a015827_R1
import Mathlib

/-
  Threshold split for H2 of oeis-a015827.R1 at N = 1000.
  For N ≤ 1000, primes p = 2039 and q = 1021 satisfy p + 3 = 2 * q.
  The leftover is the same statement for N > 1000.
-/

namespace OMA.R_oeis_a015827_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 1000 → ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧ (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

def H2 : Prop :=
  ∀ N : ℕ, 1000 < N → ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧ (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

theorem H1_holds : H1 := by
  intro N hN
  exact ⟨2039, 1021, by omega, by omega, by norm_num, by norm_num, Or.inr (Or.inl (by norm_num))⟩

theorem main : H1 → H2 → OMA.R_oeis_a015827_R1.H2 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 1000 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_oeis_a015827_R1_H2_R1
