import OMAStatements.S_mo_43555
open OMA.S_mo_43555 in
theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  classical
  intro n p history actual maxSize pastCost T B _ _ _ _ h
  obtain ⟨b0, hb0⟩ := h
  have hne : (Finset.univ.filter (fun b : Fin n => feasible actual b maxSize pastCost T B)).Nonempty :=
    ⟨b0, by simpa using hb0⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image _ (fun b => relativeEntropyAfter p history b) hne
  refine ⟨b, by simpa using hb, fun b' hb' => hmax b' (by simpa using hb')⟩
