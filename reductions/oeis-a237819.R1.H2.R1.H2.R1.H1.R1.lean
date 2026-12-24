import OMAReductions.R_oeis_a237819_R1_H2_R1_H2_R1
import Mathlib

/-
  Threshold split for H1 of oeis-a237819.R1.H2.R1.H2.R1 at K = 1000.
  For K ≤ 1000, the Sophie Germain prime q = 1013 (2q + 1 = 2027) witnesses H1.
  The leftover is the same statement for K > 1000.
-/

namespace OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 1000 → ∃ q : ℕ, K < q ∧ q.Prime ∧ (2 * q + 1).Prime

def H2 : Prop :=
  ∀ K : ℕ, 1000 < K → ∃ q : ℕ, K < q ∧ q.Prime ∧ (2 * q + 1).Prime

theorem H1_holds : H1 := by
  intro K hK
  exact ⟨1013, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 K
  rcases Nat.lt_or_ge 1000 K with h | h
  · exact h2 K h
  · exact h1 K h

end OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1
