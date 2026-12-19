import OMAStatements.S_mo_80960

-- L is Units.map of left multiplication (injective by Units.map_injective); trace invariance is simp via LinearMap.trace_conj.
theorem OMA.solution : type_of% @OMA.S_mo_80960.main :=
  ⟨fun _ _ _ => inferInstance, fun A _ _ _ =>
    let L := Units.map ↑(Algebra.lmul ℂ A)
    ⟨L, Units.map_injective Algebra.lmul_injective, fun _ _ => rfl, fun _ _ _ ρ => ⟨L.comp ρ, fun _ => rfl, by simp⟩⟩⟩
