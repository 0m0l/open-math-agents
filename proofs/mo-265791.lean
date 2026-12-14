import OMAStatements.S_mo_265791

open OMA.S_mo_265791

theorem OMA.solution : type_of% @OMA.S_mo_265791.main := by
  have finiteSimple (K L : Type) [Field K] [Field L] [Algebra K L]
      [Algebra.IsAlgebraic K L] (x : L) :
      FiniteDimensional K (IntermediateField.adjoin K ({x} : Set L)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  constructor
  · intro K L _ _ _ _ x
    exact ⟨_, finiteSimple K L x, IntermediateField.mem_adjoin_simple_self K x⟩
  · intro K L _ _ _ _ x
    let E := IntermediateField.adjoin K ({x} : Set L)
    letI : FiniteDimensional K E := finiteSimple K L x
    refine ⟨IntermediateField.normalClosure K E L, inferInstance, inferInstance, ?_⟩
    exact IntermediateField.le_normalClosure E (IntermediateField.mem_adjoin_simple_self K x)
