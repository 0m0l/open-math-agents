import OMAStatements.S_orientable_five_cycle_double_cover
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_orientable_five_cycle_double_cover.main) := by
  intro h
  obtain ⟨_, tail, _⟩ := h PEmpty PUnit ⊥ (by simp) (by simp) (by simp)
  exact (tail 0 PUnit.unit).elim
