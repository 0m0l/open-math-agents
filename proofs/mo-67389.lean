import OMAStatements.S_mo_67389

open CategoryTheory OMA.S_mo_67389

theorem OMA.solution : type_of% @OMA.S_mo_67389.main := by
  let i : Discrete PEmpty.{1} ⥤ Discrete Unit := Functor.empty (Discrete Unit)
  refine ⟨Discrete PEmpty.{1}, Discrete Unit, inferInstance, inferInstance, i, ?_, ?_, ?_⟩
  · intro c
    exact c.as.elim
  · intro hFull
    let F : (Discrete Unit)ᵒᵖ ⥤ Type := (Functor.const (Discrete Unit)ᵒᵖ).obj Unit
    let G : (Discrete Unit)ᵒᵖ ⥤ Type := (Functor.const (Discrete Unit)ᵒᵖ).obj Empty
    let η : (restrict i).obj F ⟶ (restrict i).obj G :=
      { app := fun c => c.unop.as.elim
        naturality := fun {X} _ _ => X.unop.as.elim }
    have hpre := hFull.map_surjective η
    rcases hpre with ⟨α, _⟩
    exact (α.app (Opposite.op ⟨()⟩) ()).elim
  · intro hFaithful
    let F : (Discrete Unit)ᵒᵖ ⥤ Type := (Functor.const (Discrete Unit)ᵒᵖ).obj Bool
    let α : F ⟶ F := 𝟙 F
    let β : F ⟶ F :=
      { app := fun _ => TypeCat.ofHom Bool.not
        naturality := fun _ _ _ => rfl }
    have hmap : (restrict i).map α = (restrict i).map β := by
      ext c
      exact c.unop.as.elim
    have heq : α = β := hFaithful.map_injective hmap
    have htrue : α.app (Opposite.op ⟨()⟩) true = β.app (Opposite.op ⟨()⟩) true :=
      congrArg (fun f : F ⟶ F => f.app (Opposite.op ⟨()⟩) true) heq
    exact Bool.noConfusion htrue
