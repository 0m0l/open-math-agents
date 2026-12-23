import OMAStatements.S_mo_482098

/-- The universal property of Kähler differentials and their finiteness for essentially finite type algebras, both from Mathlib. -/
theorem OMA.solution : type_of% @OMA.S_mo_482098.main := by
  refine ⟨?_, ?_⟩
  · intro R S M _ _ _ _ _ _ _
    refine ⟨⟨KaehlerDifferential.linearMapEquivDerivation R S⟩, fun d => ?_⟩
    refine ⟨d.liftKaehlerDifferential, fun x => d.liftKaehlerDifferential_comp_D x, ?_⟩
    intro f hf
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    simp [hf x]
  · intro R S _ _ _ _
    infer_instance
