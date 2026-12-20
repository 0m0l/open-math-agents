import OMAStatements.S_mo_448792

-- Original proof: @zarnab222-dev.
set_option maxHeartbeats 20000000 in
open OMA.S_mo_448792 in
theorem OMA.solution : type_of% @OMA.S_mo_448792.main := by
  constructor
  · unfold HasType136
    decide +kernel
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    unfold HasType136
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide +kernel
