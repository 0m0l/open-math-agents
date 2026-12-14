import OMAStatements.S_mo_396056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, ?_⟩
  intro x hx _
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hx
    linarith
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · rw [deriv_abs_neg hneg]
    norm_num
  · rw [deriv_abs_pos hpos]
    norm_num
