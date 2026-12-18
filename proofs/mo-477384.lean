import OMAStatements.S_mo_477384

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_477384.main := by
  intro P _
  refine ⟨fun x y => inferInstance, fun x₀ => ⟨?_, ?_⟩, fun x₁ => ⟨?_, ?_⟩⟩
  · rintro ⟨h⟩ y
    exact leOfHom (h.to y)
  · intro h
    exact ⟨IsInitial.ofUniqueHom (fun y => homOfLE (h y)) fun _ _ => Subsingleton.elim _ _⟩
  · rintro ⟨h⟩ y
    exact leOfHom (h.from y)
  · intro h
    exact ⟨IsTerminal.ofUniqueHom (fun y => homOfLE (h y)) fun _ _ => Subsingleton.elim _ _⟩
