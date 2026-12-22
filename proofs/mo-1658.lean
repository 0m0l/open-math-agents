import OMAStatements.S_mo_1658
import Mathlib

open OMA.S_mo_1658

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_1658.main) := by
  intro h
  have h0 : IsSignomial (fun _ : ℝ => (0 : ℝ)) :=
    ⟨fun _ => 0, fun _ => 0, fun _ => le_refl 0, fun _ _ => by simpa using hasSum_zero⟩
  obtain ⟨_, _, hpos⟩ := h (fun _ => 0) (fun _ => 0) h0 h0
  have h1 := (hpos 1 zero_lt_one).1
  exact lt_irrefl (0 : ℝ) h1
