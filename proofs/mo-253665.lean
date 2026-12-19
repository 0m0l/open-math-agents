import OMAStatements.S_mo_253665

open OMA.S_mo_253665

theorem OMA.solution : type_of% @OMA.S_mo_253665.main := by
  intro h
  have key := h (fun _ => 1) (fun y => y) (fun _ => 1) (fun _ => 0) 0
    contDiff_const contDiff_id contDiff_const contDiff_const rfl rfl
  simp [tangentBracket] at key
