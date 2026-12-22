import OMAStatements.S_mo_350878
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  have h1 := (h ℂ (0 : ℂ →L[ℂ] ℂ)).2 (by
    intro z v hv hz
    simp only [map_zero, add_zero, ContinuousLinearMap.zero_apply] at hz
    have : z = 0 := by
      rcases smul_eq_zero.mp hz.symm with h | h
      · exact h
      · exact absurd h hv
    simp [this]) 1 one_pos
  simp at h1
