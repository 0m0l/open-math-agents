import OMAStatements.S_mo_278429

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_278429.main :=
  ⟨fun M N L _ _ _ => ⟨⟨fun f => LinearMap.toAddMonoidHom'.comp
      ((mk ℕ M N).compr₂ f.toNatLinearMap).toAddMonoidHom, (liftAddHom · (by simp)),
      fun _ => AddMonoidHom.toNatLinearMap_injective (ext' fun _ _ => rfl), fun _ => rfl⟩,
    fun _ _ _ => rfl⟩,
  fun M N _ _ => ⟨(equivOfCompatibleSMul ℤ ℕ ℕ M N).toAddEquiv, fun _ _ => rfl⟩⟩
