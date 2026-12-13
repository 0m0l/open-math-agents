import OMAStatements.S_mo_298489

-- simp turns (iota (lid (phi x 1)))^n = 0 into phi x 1 = 0 and n /= 0 directly, so no lift to C is needed.
theorem OMA.solution : type_of% @OMA.S_mo_298489.main :=
  fun _ _ _ _ _ _ _ => ⟨inferInstance, fun _ ⟨_, _, _⟩ => by ext; simp_all⟩
