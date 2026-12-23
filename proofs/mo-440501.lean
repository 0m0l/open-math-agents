import OMAStatements.S_mo_440501
open OMA.S_mo_440501
theorem OMA.solution : type_of% @OMA.S_mo_440501.main := by
  intro V _ _ _ d A θ hd hθ
  unfold GITStable PhaseStable
  simp only [OMA.S_mo_440501.slope, hθ, Int.cast_zero, zero_div]
  apply forall_congr'
  intro U
  apply forall_congr'
  intro hU
  apply forall_congr'
  intro hp
  simp [div_lt_iff₀ (show (0 : ℝ) < mass (dims U) by exact_mod_cast hp)]
