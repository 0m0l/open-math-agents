import OMAStatements.S_mo_441379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  obtain ⟨a, ha, b, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) C
  obtain ⟨x, y⟩ := b
  have h00 := h (0, 0) (by simp)
  have h10 := h (1, 0) (by simp)
  have h01 := h (0, 1) (by simp)
  have h11 := h (1, 1) (by simp)
  have e00 : a • ((0 : ℕ), (0 : ℕ)) + (x, y) = (x, y) := by
    ext <;> simp
  have e10 : a • ((1 : ℕ), (0 : ℕ)) + (x, y) = (x + a, y) := by
    ext <;> simp [add_comm]
  have e01 : a • ((0 : ℕ), (1 : ℕ)) + (x, y) = (x, y + a) := by
    ext <;> simp [add_comm]
  have e11 : a • ((1 : ℕ), (1 : ℕ)) + (x, y) = (x + a, y + a) := by
    ext <;> simp [add_comm]
  rw [e00] at h00
  rw [e10] at h10
  rw [e01] at h01
  rw [e11] at h11
  exact ⟨x, y, a, ha, by rw [h00, h10], by rw [h00, h01], by rw [h00, h11]⟩
