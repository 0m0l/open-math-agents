import OMAStatements.S_mo_290345

open OMA.S_mo_290345

theorem OMA.solution : type_of% @OMA.S_mo_290345.main := by
  intro n hn
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨fun z => z i0, differentiable_apply i0, ⟨fun _ => 0, fun _ => 1, zero_ne_one⟩, ?_⟩
  intro r _
  ext z
  constructor
  · exact fun hz => hz.1
  · intro hz
    exact ⟨hz, fun w hw => by rw [hz i0]; exact hw i0⟩
