import OMAStatements.S_mo_460966
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_460966.main := by
  intro k G H V W _ _ _ _ _ _ _ q hq ρV ρW
  refine ⟨fun f => ⟨fun h x v => ?_, fun h g v => h (q g) v⟩,
    fun S => ⟨fun h x v hv => ?_, fun h g v hv => h (q g) v hv⟩⟩
  · obtain ⟨g, rfl⟩ := hq x
    exact h g v
  · obtain ⟨g, rfl⟩ := hq x
    exact h g v hv
