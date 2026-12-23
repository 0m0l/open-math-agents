import OMAStatements.S_mo_478996
open OMA.S_mo_478996

set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_478996.main := by
  refine ⟨⟨fun i a => if i = 0 ∧ a = 0 ∨ i = 1 ∧ a = 15 then 1 else 0, 1⟩, ⟨fun i a => if i = 0 ∧ (a = 0 ∨ a = 15) ∨ i = 1 ∧ (a = 3 ∨ a = 12) then 1 else 0, 2⟩, ?_, ?_, ⟨?_, 0, 1, ?_⟩, ⟨?_, 0, 5, ?_⟩, ?_, ?_⟩ <;> decide +kernel
