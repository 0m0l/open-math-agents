import OMAStatements.S_mo_498046
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_498046.main := by
  intro t r s hr hs
  have key : (s - r) * (s * (1 + r) + 1) * (s * r + r + 1) = 0 := by
    linear_combination (r * (1 + r)) * hs + (-s ^ 2 - s) * hr
  have hr0 : r ≠ 0 := by
    rintro rfl; norm_num at hr
  have hr1 : 1 + r ≠ 0 := by
    intro h
    have : r = -1 := by linear_combination h
    subst this; ring_nf at hr; norm_num at hr
  have hmem : r ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) :=
    IntermediateField.mem_adjoin_simple_self ℚ r
  have h1 : (1 : ℂ) ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) := one_mem _
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · have : s = r := by linear_combination h
      rw [this]; exact hmem
    · have : s = -(1 / (1 + r)) := by
        field_simp; linear_combination h
      rw [this]
      exact neg_mem (div_mem h1 (add_mem h1 hmem))
  · have : s = -((r + 1) / r) := by
      field_simp; linear_combination h
    rw [this]
    exact neg_mem (div_mem (add_mem hmem h1) hmem)
