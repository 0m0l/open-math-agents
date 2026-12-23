-- Credit: @zhibuzhibu
import OMAStatements.S_mo_406700

theorem OMA.solution : type_of% @OMA.S_mo_406700.main := by
  intro A B _ _ _ constants evaluation f
  have hsurj : Function.Surjective (evaluation.comp f) := by
    intro x
    refine ⟨constants x, ?_⟩
    exact Real.ringHom_apply ((evaluation.comp f).comp constants) x
  haveI : IsLocalHom (evaluation.comp f) :=
    IsLocalHom.of_surjective (evaluation.comp f) hsurj
  exact isLocalHom_of_comp f evaluation
