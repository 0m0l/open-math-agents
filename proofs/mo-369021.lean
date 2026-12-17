import OMAStatements.S_mo_369021

open OMA.S_mo_369021

theorem OMA.solution : type_of% @OMA.S_mo_369021.main :=
  let m : Fin 4 → Fin 4 → Fin 4 := fun a b => ![![0,0,0,0],![0,1,2,3],![0,2,3,1],![0,3,1,2]] a b
  ⟨fun c x => x 0 ^^^ m c.succ (x 1) ^^^ m (m c.succ c.succ) (x 2), by unfold IsMOLH; decide +kernel⟩
