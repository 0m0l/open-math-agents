import OMAReductions.R_oeis_a083139_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a083139.R1 at B = 2.
  For every B ≤ 2, L = 3 and p = 151 satisfy L > B, Odd L, p.Prime,
  palindrome 151, (Nat.digits 10 151).length = 3, and 3 ∣ 150.
  The leftover is every B > 2.
-/

namespace OMA.R_oeis_a083139_R1_H2_R1

open OMA.S_oeis_a083139

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 2 → ∃ L > B, Odd L ∧ ∃ p : ℕ,
    p.Prime ∧ palindrome p ∧ (Nat.digits 10 p).length = L ∧ L ∣ p - 1

def H2 : Prop :=
  ∀ B : ℕ, 2 < B → ∃ L > B, Odd L ∧ ∃ p : ℕ,
    p.Prime ∧ palindrome p ∧ (Nat.digits 10 p).length = L ∧ L ∣ p - 1

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨3, by omega, ⟨1, by norm_num⟩, 151, by norm_num, by unfold palindrome; decide, by decide, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a083139_R1.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 2 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a083139_R1_H2_R1
