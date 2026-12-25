import OMAStatements.S_mo_265791
import Mathlib

-- Problem: mo-265791
-- Upstream: https://mathoverflow.net/questions/265791
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_265791.main := by
  constructor
  · intro K L _ _ _ _ x
    exact ⟨IntermediateField.adjoin K {x},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
      IntermediateField.mem_adjoin_simple_self K x⟩
  · intro K L _ _ _ _ x
    let E := IntermediateField.adjoin K ({x} : Set L)
    have : FiniteDimensional K E :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    exact ⟨IntermediateField.normalClosure K E L, inferInstance, isGalois_iff.mpr ⟨inferInstance, inferInstance⟩,
      E.le_normalClosure (IntermediateField.mem_adjoin_simple_self K x)⟩
