import OMAStatements.S_mo_297142
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297142.main := by
  refine ⟨fun g n h ↦ ⟨by omega, by omega⟩,
          fun g₁ n₁ g₂ n₂ h1 h2 ↦ ⟨by omega, by push_cast; omega⟩,
          fun g n h ↦ ⟨by omega, by push_cast; omega⟩⟩
