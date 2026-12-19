import OMAStatements.S_mo_500554

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_500554.main := by
  intro A B C _ _ _ _ R U F F' adj adj' h
  constructor
  intro Z g k eq
  ext X
  have he : Epi (adj.counit.app (R.obj X)) := by
    constructor
    intro Y f g e
    exact Cofork.IsColimit.hom_ext (h (R.obj X)) e
  apply (cancel_epi (adj.counit.app (R.obj X))).1
  exact congrArg (fun t => t.app X) eq
