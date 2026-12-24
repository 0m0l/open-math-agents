import OMAStatements.S_mo_227601

open OMA.S_mo_227601
open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_227601.main := by
  refine ⟨cantor, fun _ _ h ↦ power_le_power_left two_ne_zero h, ?_⟩
  intro κ hκ
  exact ⟨lt_power_cof_ord hκ, lt_cof_ord_power hκ (by simp)⟩
