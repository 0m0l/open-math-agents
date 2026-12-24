import OMAStatements.S_mo_429634
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429634.main := by
  intro x y hxy
  have key : ∀ u v : ℝ, max |x| |y| + max |u| |v| ≤ 1 ↔
      |u| ≤ 1 - max |x| |y| ∧ |v| ≤ 1 - max |x| |y| := by
    intro u v
    rw [← max_le_iff]
    constructor <;> intro h <;> linarith
  refine ⟨key, ?_, ?_⟩
  · intro h
    have h0 : 0 ≤ 1 - max |x| |y| := by linarith
    have := h (1 - max |x| |y|) 0 ((key _ _).2 ⟨(abs_of_nonneg h0).le, by simpa using h0⟩)
    linarith [this.1]
  · intro h u v huv
    rw [key, h, sub_self] at huv
    exact ⟨abs_nonpos_iff.1 huv.1, abs_nonpos_iff.1 huv.2⟩
