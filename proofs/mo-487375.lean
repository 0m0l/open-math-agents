import OMAStatements.S_mo_487375

theorem OMA.solution : type_of% @OMA.S_mo_487375.main := by
  intro K V _ _ _ r g σ x
  have h : (PiTensorProduct.map (fun _ : Fin r => g.toLinearMap)).comp
      (PiTensorProduct.reindex K (fun _ : Fin r => V) σ).toLinearMap =
      (PiTensorProduct.reindex K (fun _ : Fin r => V) σ).toLinearMap.comp
      (PiTensorProduct.map (fun _ : Fin r => g.toLinearMap)) := by
    ext v
    simp [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
  exact LinearMap.congr_fun h x
