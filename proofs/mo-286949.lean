import OMAStatements.S_mo_286949

open OMA.S_mo_286949
open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_286949.main := by
  constructor
  · intro X _ U ι V
    exact inf_iSup_eq U V
  · intro X Y _ _ f hf
    let comap : FrameHom (Opens Y) (Opens X) := Opens.comap ⟨f, hf⟩
    exact ⟨comap, map_bot comap, map_top comap, map_inf comap,
      fun _ V => map_iSup comap V⟩
