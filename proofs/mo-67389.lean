import OMAStatements.S_mo_67389

open CategoryTheory OMA.S_mo_67389

theorem OMA.solution : type_of% @OMA.S_mo_67389.main := by
  refine ⟨Discrete PEmpty.{1}, Discrete Unit, _, _, Functor.empty _, fun c => c.as.elim, fun h => ?_, fun h => ?_⟩
  · obtain ⟨α, -⟩ := h.map_surjective (X := (Functor.const _).obj Unit) (Y := (Functor.const _).obj Empty)
      ⟨fun c => c.unop.as.elim, fun {X} => X.unop.as.elim⟩
    exact (α.app (.op ⟨()⟩) ()).elim
  · exact Bool.noConfusion (congrArg (·.app (.op ⟨()⟩) true) (h.map_injective
      (X := (Functor.const (Discrete Unit)ᵒᵖ).obj Bool) (a₁ := 𝟙 _)
      (a₂ := ⟨fun _ => TypeCat.ofHom not, fun _ _ _ => rfl⟩) (by ext c; exact c.unop.as.elim)))
