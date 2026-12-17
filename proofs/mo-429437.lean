import OMAStatements.S_mo_429437

open OMA.S_mo_429437 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_429437.main := by
  intro D _
  refine ⟨{
    toFun := fun F =>
      ⟨F.obj (SingleObj.star IdemMon),
        ⟨F.map (IdemMon.idem : SingleObj.star IdemMon ⟶ SingleObj.star IdemMon), by
          rw [← F.map_comp]
          rfl⟩⟩
    invFun := fun ⟨X, ⟨e, he⟩⟩ =>
      { obj := fun _ => X
        map := fun
          | IdemMon.one => 𝟙 X
          | IdemMon.idem => e
        map_id := fun _ => rfl
        map_comp := fun f g => by
          cases f <;> cases g
          · exact (Category.id_comp (𝟙 X)).symm
          · exact (Category.id_comp e).symm
          · exact (Category.comp_id e).symm
          · exact he.symm }
    left_inv := fun F => by
      refine CategoryTheory.Functor.ext (fun x => by cases x; rfl) (fun x y f => ?_)
      cases x; cases y; cases f
      · simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact (F.map_id (SingleObj.star IdemMon)).symm
      · simp
    right_inv := fun ⟨X, ⟨e, he⟩⟩ => rfl
  }⟩
