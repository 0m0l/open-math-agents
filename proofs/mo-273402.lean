import OMAStatements.S_mo_273402
open OMA.S_mo_273402

-- Chain rule plus LinearMap.map_eq_top_iff; witness H = Prod.snd.
theorem OMA.solution : type_of% @OMA.S_mo_273402.main :=
  ⟨fun n F q hF hs => by
    erw [(hF.hasFDerivAt.comp q (hasFDerivAt_prodMk_left _ _)).fderiv, ← LinearMap.range_eq_top, LinearMap.range_comp, LinearMap.map_eq_top_iff (LinearMap.range_eq_top.2 hs)]; rfl,
   Prod.snd, contDiff_snd, fun x y => ⟨(0,y), by erw [fderiv_snd]; rfl⟩, by ext ⟨a, b⟩; simp [z, eq_comm], fun q h => by simpa [z] using h 1⟩
