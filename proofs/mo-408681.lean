import OMAStatements.S_mo_408681
import Mathlib

open OMA.S_mo_408681

theorem OMA.solution : type_of% @OMA.S_mo_408681.main := by
  intro K _ s t F l
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    simp [arrows] at h₀ h₁
    have diag (x y : K) : F (x, y) = (x * l 0, y * l 1) := by
      have e : (x, y) = x • ((1, 0) : K × K) + y • ((0, 1) : K × K) := by
        simp
      rw [e, map_add, map_smul, map_smul, h₀, h₁]
      simp
    have h₂ := h 2
    have h₃ := h 3
    simp [arrows, diag] at h₂ h₃
    refine ⟨l 2, ?_, ?_, ?_⟩
    · have eq : l 2 * s = l 2 * t := by
        rw [mul_comm (l 2) s, ← h₂.2, h₃.2, ← h₃.1, h₂.1, h₂.2]
      exact mul_eq_mul_left_iff.mp eq
    · rintro ⟨x, y⟩
      simp [diag, h₂.1, h₂.2, mul_comm]
    · intro i
      fin_cases i
      · exact h₂.1
      · exact h₂.2
      · rfl
      · exact h₃.1.symm.trans h₂.1
  · rintro ⟨c, hc, hF, hl⟩ i
    rw [hF, hl]
    rcases hc with rfl | rfl
    · rfl
    · simp
