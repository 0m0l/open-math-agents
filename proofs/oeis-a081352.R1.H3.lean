import OMAReductions.R_oeis_a081352_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a081352_R1.H3 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  unfold OMA.S_oeis_a081352.threshold
  have h3 : m + 4 - 3 = m + 1 := by omega
  have h2 : m + 4 - 2 = m + 2 := by omega
  have h1 : m + 4 - 1 = m + 3 := by omega
  rw [h3, h2, h1]
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [if_pos (by omega)]
    have hp : (-1 : ℤ) ^ (t + t + 1) = -1 := by
      rw [pow_succ, ← two_mul, pow_mul]
      norm_num
    rw [hp]
    push_cast
    ring
  · rw [if_neg (by omega)]
    have hp : (-1 : ℤ) ^ (2 * t + 1 + 1) = 1 := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_mul]
      norm_num
    rw [hp]
    push_cast
    ring
