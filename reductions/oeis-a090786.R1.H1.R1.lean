import OMAReductions.R_oeis_a090786_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a090786.R1 at n = 8.
  For each n ≤ 8, we exhibit k ≤ n^2 such that n! + n + k + 1 is prime.
  The leftover is every n > 8.
-/

namespace OMA.R_oeis_a090786_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, n ≤ 8 → ∃ k ≤ n ^ 2, (n.factorial + n + k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 8 < n → ∃ k ≤ n ^ 2, (n.factorial + n + k + 1).Prime

theorem H1_holds : H1 := by
  intro n hn
  interval_cases n
  · exact ⟨0, by norm_num, by rw [show (0 : ℕ).factorial + 0 + 0 + 1 = 2 by decide]; norm_num⟩
  · exact ⟨0, by norm_num, by rw [show (1 : ℕ).factorial + 1 + 0 + 1 = 3 by decide]; norm_num⟩
  · exact ⟨0, by norm_num, by rw [show (2 : ℕ).factorial + 2 + 0 + 1 = 5 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show (3 : ℕ).factorial + 3 + 1 + 1 = 11 by decide]; norm_num⟩
  · exact ⟨0, by norm_num, by rw [show (4 : ℕ).factorial + 4 + 0 + 1 = 29 by decide]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [show (5 : ℕ).factorial + 5 + 1 + 1 = 127 by decide]; norm_num⟩
  · exact ⟨0, by norm_num, by rw [show (6 : ℕ).factorial + 6 + 0 + 1 = 727 by decide]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [show (7 : ℕ).factorial + 7 + 3 + 1 = 5051 by decide]; norm_num⟩
  · exact ⟨14, by norm_num, by rw [show (8 : ℕ).factorial + 8 + 14 + 1 = 40343 by decide]; norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a090786_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 8 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a090786_R1_H1_R1
