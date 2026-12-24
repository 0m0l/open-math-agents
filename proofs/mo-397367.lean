import OMAStatements.S_mo_397367

open OMA.S_mo_397367

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_397367.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
