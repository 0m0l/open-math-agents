import OMAStatements.S_mo_133070
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133070.main) := by
  intro h
  obtain ⟨a, f, g, -, -, -, -, hF⟩ := h (fun _ => 1) contDiff_const
  have := hF 0
  simp at this
