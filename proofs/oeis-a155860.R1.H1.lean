import OMAReductions.R_oeis_a155860_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a155860_R1.H1 := by
  have h : ∀ m, m ≤ 300 → 10 < m → m % 2 = 1 → ∃ x < 9, ∃ y < 8, 1 ≤ x ∧ 1 ≤ y ∧
      2 ^ x + 3 * 2 ^ y ≤ m ∧ (m - (2 ^ x + 3 * 2 ^ y)).Prime ∧ m - (2 ^ x + 3 * 2 ^ y) ≠ 2 := by
    decide +kernel
  intro m a o b
  obtain ⟨x, -, y, -, c, d, e, f, g⟩ := h m a b (Nat.odd_iff.1 o)
  exact ⟨_, x, y, f, g, c, d, by rw [add_assoc]; exact Nat.sub_add_cancel e⟩
