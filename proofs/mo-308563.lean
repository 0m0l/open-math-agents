import OMAStatements.S_mo_308563

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308563.main) := by
  intro h
  let X : (Fin 2)ᵒᵖ × Fin 2 := (Opposite.op 0, 0)
  let Y : (Fin 2)ᵒᵖ × Fin 2 := (Opposite.op 0, 1)
  let f : X ⟶ Y :=
    (𝟙 (Opposite.op (0 : Fin 2)), homOfLE (by decide : (0 : Fin 2) ≤ 1))
  obtain ⟨F⟩ := h (Fin 2) (yoneda.obj (0 : Fin 2) ⋙ typeToCat)
    (CategoryTheory.Prod.snd _ _) X Y f
  let a : Discrete ((0 : Fin 2) ⟶ 0) := ⟨𝟙 _⟩
  let b : Discrete ((1 : Fin 2) ⟶ 0) := F.obj a
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom b.as)
