import OMAStatements.S_mo_507295
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_507295.main := by
  intro U _ hne ⟨A, C, _, hA, hC, h⟩
  obtain ⟨x, hx⟩ := hne
  have := h x hx
  simp [OMA.S_mo_507295.curl, hA x hx, hC x hx] at this
