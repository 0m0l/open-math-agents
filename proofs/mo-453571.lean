import OMAStatements.S_mo_453571
import Mathlib
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_453571.main := by
  refine fun k _ => ⟨fun ⟨act, h⟩ => ?_, fun ⟨act, h⟩ => ?_⟩
  · have h0 := h 0 derivative'
    have h1 := h X derivative'
    simp [derivative'] at h0 h1
    simp [h0] at h1
  · have := (h derivative' X 0 (by simp)).symm.trans (h 0 X 0 (by simp))
    simp [derivative'] at this
