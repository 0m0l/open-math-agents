import OMAStatements.S_mo_422140

/-!
Proof for MathOverflow 422140: `Over T ≌ C` via `Over.equivalenceOfIsTerminal`, and binary
products `X ⨯ Y` form pullback squares over a terminal object `T`.
Credit: @yhay81
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_422140.main := by
  intro C _ T hT
  refine ⟨⟨Over.equivalenceOfIsTerminal hT⟩, ?_⟩
  intro _ X Y f g
  refine ⟨⟨hT.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk (hT.hom_ext _ _)
    (fun s => prod.lift s.fst s.snd)
    (fun s => prod.lift_fst s.fst s.snd)
    (fun s => prod.lift_snd s.fst s.snd)
    (fun s m hm1 hm2 => prod.hom_ext
      (hm1.trans (prod.lift_fst s.fst s.snd).symm)
      (hm2.trans (prod.lift_snd s.fst s.snd).symm))⟩⟩
