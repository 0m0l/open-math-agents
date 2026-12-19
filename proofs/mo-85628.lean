import OMAStatements.S_mo_85628

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by
  intro h
  let L : Discrete PUnit ⥤ Fin 2 := (Functor.const _).obj 0
  let R : Fin 2 ⥤ Discrete PUnit := (Functor.const _).obj ⟨⟨⟩⟩
  let R' : Discrete PUnit ⥤ Fin 2 := (Functor.const _).obj 1
  let adj : L ⊣ R := Adjunction.mkOfUnitCounit
    { unit := { app := fun x => ⟨⟨Subsingleton.elim _ _⟩⟩ }
      counit := { app := fun d => homOfLE (Fin.zero_le _) } }
  let adj2 : R ⊣ R' := Adjunction.mkOfUnitCounit
    { unit := { app := fun d => homOfLE (Fin.le_last d) }
      counit := { app := fun x => ⟨⟨Subsingleton.elim _ _⟩⟩ } }
  have hf : L.Faithful := ⟨fun {_ _} f g _ => Subsingleton.elim f g⟩
  have hR : R.IsLeftAdjoint := ⟨_, ⟨adj2⟩⟩
  have hepi : Epi (adj.counit.app (1 : Fin 2)) := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨x, ⟨e⟩⟩ := h _ _ L R adj hf hR 1 hepi
  have := leOfHom e.inv
  simp [L] at this
