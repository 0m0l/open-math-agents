import OMAStatements.S_mo_507295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507295.main := by
  intro U _ ⟨x, hx⟩ ⟨A, C, _, hA, hC, h⟩
  have := h x hx
  unfold OMA.S_mo_507295.curl at this
  rw [hA x hx, hA x hx, hC x hx, hC x hx] at this
  norm_num at this
