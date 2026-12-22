import OMAStatements.S_mo_85628

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by
  intro h
  let L : Discrete PUnit ⥤ Fin 2 := (Functor.const _).obj 0
  let R : Fin 2 ⥤ Discrete PUnit := Functor.star _
  let adj : L ⊣ R := Adjunction.mkOfUnitCounit
    { unit := { app := fun _ => 𝟙 _ }
      counit := { app := fun d => homOfLE (Fin.zero_le d) } }
  let R' : Discrete PUnit ⥤ Fin 2 := (Functor.const _).obj 1
  let adj' : R ⊣ R' := Adjunction.mkOfUnitCounit
    { unit := { app := fun d => homOfLE (Fin.le_last d) }
      counit := { app := fun _ => 𝟙 _ } }
  have hf : L.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hl : R.IsLeftAdjoint := ⟨R', ⟨adj'⟩⟩
  have := h _ _ L R adj hf hl 1 ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨X, ⟨e⟩⟩ := this
  have h01 : (0 : Fin 2) = 1 := e.to_eq
  exact absurd h01 (by decide)
