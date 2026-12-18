import OMAStatements.S_mo_371839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371839.main := by
  intro K _ _ _ ⟨n, f, h0, h1⟩
  obtain ⟨g0, L0, -, -⟩ := h0 ⟨0, by rw [norm_zero]; exact zero_le_one⟩
  obtain ⟨g1, L1, -, -⟩ := h1 ⟨0, by rw [norm_zero]; exact zero_le_one⟩
  have e0 := L0.toLinearEquiv.finrank_eq
  have e1 := L1.toLinearEquiv.finrank_eq
  simp at e0 e1
  omega
