import OMAStatements.S_mo_347924

-- H is the edgeless graph on ULift Bool and K = G; a vertex a goes to the constant
-- homomorphism at a, written as one anonymous-constructor term.
theorem OMA.solution : type_of% @OMA.S_mo_347924.main := fun V G =>
  ⟨ULift Bool, V, ⊥, G, inferInstance, ⟨⟨⟨fun a => ⟨fun _ => a, nofun⟩, fun _ _ h => congr($h ⟨true⟩)⟩,
    ⟨(·.2 ⟨true⟩), fun h => ⟨mt (congrArg (· ⟨true⟩)) h.ne, fun _ => h⟩⟩⟩⟩⟩
