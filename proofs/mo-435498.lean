import OMAStatements.S_mo_435498

open OMA.S_mo_435498

theorem OMA.solution : type_of% @OMA.S_mo_435498.main := by
  constructor
  intro F
  have h (i : Fin 2) : i = F.middle.1 := by
    have e := congrArg (fun f : Operator.Hom mixed (diagonal.obj twoOnes) => f.base i)
      F.factors
    change (F.left.base i).bind F.right.2 = some i at e
    obtain ⟨j, hj, _⟩ := Option.bind_eq_some_iff.mp e
    exact F.inert.2 i j hj
  exact zero_ne_one ((h 0).trans (h 1).symm)
