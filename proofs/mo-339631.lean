import OMAStatements.S_mo_339631
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_339631.main := by
  intro X Y _ _ _ _ hX _ e
  obtain ⟨K, ⟨f⟩⟩ := hX
  exact ⟨K, K.complex, K.complex, ⟨f⟩, ⟨f.trans e⟩,
    ⟨rfl, fun s hs => ⟨s, hs, le_rfl⟩⟩, ⟨rfl, fun s hs => ⟨s, hs, le_rfl⟩⟩⟩
