import OMAStatements.S_mo_362769
import Mathlib

open OMA.S_mo_362769 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362769.main) := by
  intro h
  have := h 0 0 le_rfl ![0, 0, 1] (by intro j; fin_cases j <;> norm_num) (1 / 2) (by norm_num)
  have w1 : ¬ Wins (Function.update ![0, 0, 1] 0 (1 / 2)) 0 := by
    rintro ⟨-, h2⟩
    have h3 := h2 2 (by decide)
    simp [Function.update_apply] at h3
    norm_num at h3
  have w0 : ¬ Wins (Function.update ![0, 0, 1] 0 0) 0 := by
    rintro ⟨-, h2⟩
    have h3 := h2 2 (by decide)
    simp [Function.update_apply] at h3
    norm_num at h3
  unfold utility at this
  rw [if_neg w1, if_neg w0] at this
  unfold secondBid at this
  simp [Function.update_apply] at this
  norm_num at this
