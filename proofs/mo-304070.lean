import OMAStatements.S_mo_304070
import Mathlib

open OMA.S_mo_304070


theorem OMA.solution : type_of% @OMA.S_mo_304070.main := by
  intro K _
  refine ⟨fun u v => by simp only [pairing]; ring, fun u v w => by simp [pairing, mul] <;> ring, fun u h => ?_⟩
  have h0 := h ![0,0,0,1]
  have h1 := h ![0,0,1,0]
  have h2 := h ![0,1,0,0]
  have h3 := h ![1,0,0,0]
  simp [pairing] at h0 h1 h2 h3
  funext i; fin_cases i <;> simp [*]
