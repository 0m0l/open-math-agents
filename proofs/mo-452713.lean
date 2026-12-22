import OMAStatements.S_mo_452713
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_452713.main := fun Ω h M =>
  ⟨M.exp/volume.real Ω, by fun_prop, by
    simp [abs_div, abs_of_pos h, mul_div_cancel₀ _ h.ne']
    linarith [M.add_one_le_exp]⟩
