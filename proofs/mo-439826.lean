import OMAStatements.S_mo_439826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  refine ⟨fun v h1 h3 h => ?_, fun m hm v h1 h3 =>
    ⟨mul_left_cancel₀ hm (by rw [h1]; ring), mul_left_cancel₀ hm (by rw [h3]; ring)⟩⟩
  rw [h1, h3] at h
  have h5 : 4 * (v 0 * v 0) - 4 * (v 2 * v 2) = -2 := by linarith
  omega
