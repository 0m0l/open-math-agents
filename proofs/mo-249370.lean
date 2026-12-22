import OMAStatements.S_mo_249370

theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, _, hInf, _, hPrime⟩
  let m := sInf F
  have hm : m ∈ F := hInf F (fun _ hx => hx)
  have hSup : sSup (Set.Iio m) = m := by
    refine le_antisymm (sSup_le fun _ hx => le_of_lt (Set.mem_Iio.mp hx)) ?_
    refine le_of_not_gt fun h => ?_
    obtain ⟨x, hSupx, hxm⟩ := exists_between h
    exact (not_lt_of_ge (le_sSup (show x ∈ Set.Iio m from hxm))) hSupx
  obtain ⟨x, hxm, hxF⟩ := hPrime (Set.Iio m) (by rwa [hSup])
  exact (not_lt_of_ge (sInf_le hxF)) (Set.mem_Iio.mp hxm)
