import OMAStatements.S_wpc_final_state_conjecture
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_final_state_conjecture.main) := by
  intro h
  obtain ⟨s, hs, _⟩ := h ⟨Unit, fun _ => True, fun _ => True, fun _ => True, fun _ _ => False⟩ ()
    ⟨trivial, trivial, trivial⟩
  exact hs
