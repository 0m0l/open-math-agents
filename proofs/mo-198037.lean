import OMAStatements.S_mo_198037

open CategoryTheory CategoryTheory.Limits OMA.S_mo_198037

theorem OMA.solution : type_of% @OMA.S_mo_198037.main := by
  have empty (s : Fork f0 f1) (x : s.pt) : False := by
    have h := congrArg (fun k : s.pt ⟶ TwoCat => k.toFunctor.obj x) s.condition
    change IndiscreteBool.f = IndiscreteBool.t at h
    cases h
  refine ⟨Fork.IsLimit.mk _ (fun s => ?_) ?_ ?_⟩
  · exact { toFunctor :=
      { obj := fun x => (empty s x).elim
        map := fun {x _} _ => (empty s x).elim
        map_id := fun x => (empty s x).elim
        map_comp := fun {x _ _} _ _ => (empty s x).elim } }
  · intro s
    apply Cat.ext
    apply Functor.ext <;> intro x <;> exact (empty s x).elim
  · intro s m _
    apply Cat.ext
    apply Functor.ext <;> intro x <;> exact (empty s x).elim
