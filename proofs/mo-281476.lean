import OMAStatements.S_mo_281476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281476.main := by
  intro E _ _ _ x
  exact ⟨by simp, Submodule.norm_starProjection_apply ⊤ trivial⟩
