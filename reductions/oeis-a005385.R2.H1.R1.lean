import OMAReductions.R_oeis_a005385_R2
import Mathlib

/-!
  Threshold split for H1 of oeis-a005385.R2 at m = 2002.
  For every m ≤ 2002, q = 2003 satisfies m < q, q.Prime, and (2 * q + 1) = 4007 is prime.
  The leftover is every m > 2002.
-/

namespace OMA.R_oeis_a005385_R2_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 2002 → ∃ q : ℕ, m < q ∧ q.Prime ∧ (2 * q + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 2002 < m → ∃ q : ℕ, m < q ∧ q.Prime ∧ (2 * q + 1).Prime

theorem H1_holds : H1 := by
  intro m hm
  exact ⟨2003, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a005385_R2.H1 := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 2002 m with h | h
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a005385_R2_H1_R1
