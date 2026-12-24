import OMAReductions.R_oeis_a233150_R1_H1_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a233150.R1.H1.R1 at t = 4.
  For each t ≤ 4, we exhibit a prime p ≥ 7 with Nat.count Nat.Prime p < 6*t+9
  such that 2^(6*t+9 - Nat.count Nat.Prime p) + p is prime.
  The leftover is every t > 4.
-/

namespace OMA.R_oeis_a233150_R1_H1_R1_H1_R1

def H1 : Prop := ∀ t : ℕ, t ≤ 4 → ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ Nat.count Nat.Prime p < 6 * t + 9 ∧ (2 ^ (6 * t + 9 - Nat.count Nat.Prime p) + p).Prime

def H2 : Prop := ∀ t : ℕ, 4 < t → ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ Nat.count Nat.Prime p < 6 * t + 9 ∧ (2 ^ (6 * t + 9 - Nat.count Nat.Prime p) + p).Prime

theorem H1_holds : H1 := by
  intro t ht
  interval_cases t
  · refine ⟨7, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show Nat.count Nat.Prime 7 = 3 by decide]; norm_num
    · rw [show Nat.count Nat.Prime 7 = 3 by decide]; norm_num
  · refine ⟨23, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show Nat.count Nat.Prime 23 = 8 by decide]; norm_num
    · rw [show Nat.count Nat.Prime 23 = 8 by decide]; norm_num
  · refine ⟨7, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show Nat.count Nat.Prime 7 = 3 by decide]; norm_num
    · rw [show Nat.count Nat.Prime 7 = 3 by decide]; norm_num
  · refine ⟨11, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show Nat.count Nat.Prime 11 = 4 by decide]; norm_num
    · rw [show Nat.count Nat.Prime 11 = 4 by decide]; norm_num
  · refine ⟨83, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show Nat.count Nat.Prime 83 = 22 by decide]; norm_num
    · rw [show Nat.count Nat.Prime 83 = 22 by decide]; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a233150_R1_H1_R1.H1 := by
  intro h1 h2 t
  rcases Nat.lt_or_ge 4 t with h | h
  · exact h2 t h
  · exact h1 t h

end OMA.R_oeis_a233150_R1_H1_R1_H1_R1
