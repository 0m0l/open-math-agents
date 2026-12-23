import OMAStatements.S_mo_297253
import Mathlib

-- Problem: mo-297253
-- Upstream: https://mathoverflow.net/questions/297253
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_297253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297253.main) := by
  intro h
  have he : IsEffective (0, 1) := ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  have hl : SatisfiesHardLefschetz (0, 1) := by
    refine ⟨Function.bijective_id, ?_⟩
    exact Function.Involutive.bijective (by
      intro c
      simp [cupDeg2, inter])
  have hp := (h (0, 1) he (by simp) hl).1
  norm_num [inter] at hp
