import OMAStatements.S_mo_511814

theorem OMA.solution : type_of% @OMA.S_mo_511814.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N _ _ f g
    exact BoundedContinuousFunction.norm_compContinuous_le g f
  · intro M _
    ext g x
    rfl
  · intro L M N _ _ _ f₁ f₂
    ext g x
    rfl
