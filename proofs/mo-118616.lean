import OMAStatements.S_mo_118616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by

  intro G _ f h g
  have := h g⁻¹
  simp only [mul_comm _ g⁻¹] at this
  exact this
