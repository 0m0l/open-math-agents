import OMAStatements.S_mo_426239

open OMA.S_mo_426239

theorem OMA.solution : type_of% @OMA.S_mo_426239.main := by
  refine ⟨fun i => i.val == 3, fun i => i.val == 3,
    ![false, false, true, true], ![false, true, false, true],
    fun _ => false, fun _ => false, fun _ => false, fun _ => false, ?_⟩
  dsimp only
  unfold chain countEvent
  decide +kernel

