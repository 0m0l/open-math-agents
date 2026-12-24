import OMAStatements.S_mo_354473

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_354473.main := by
  constructor
  · intro G H _ _
    refine ⟨{
      toFun := fun F =>
        { toFun := fun g => F.map g
          map_one' := F.map_id (SingleObj.star G)
          map_mul' := fun x y => by
            simpa [SingleObj.comp_as_mul] using F.map_comp y x }
      invFun := fun f => SingleObj.mapHom G H f
      left_inv := fun F => by
        refine CategoryTheory.Functor.ext ?_ ?_
        · intro x
          cases x
          rfl
        · intro x y f
          cases x; cases y
          simp [SingleObj.mapHom]
      right_inv := fun f => by
        ext g
        rfl
    }⟩
  · intro P Q _ _
    refine ⟨{
      toFun := fun F => ⟨F.obj, fun _ _ h => leOfHom (F.map (homOfLE h))⟩
      invFun := fun f => f.monotone.functor
      left_inv := fun F => by
        refine CategoryTheory.Functor.ext ?_ ?_
        · intro x; rfl
        · intro x y f; apply Subsingleton.elim
      right_inv := fun f => by
        ext x; rfl
    }⟩
