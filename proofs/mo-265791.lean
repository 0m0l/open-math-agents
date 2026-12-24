import OMAStatements.S_mo_265791
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure

theorem OMA.solution : type_of% @OMA.S_mo_265791.main := by
  constructor
  · intro K L _ _ _ _ x
    refine ⟨IntermediateField.adjoin K {x}, ?_, IntermediateField.subset_adjoin K {x} rfl⟩
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  · intro K L _ _ _ _ x
    let F : IntermediateField K L := IntermediateField.adjoin K {x}
    have : FiniteDimensional K F :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    let E : IntermediateField K L := IntermediateField.normalClosure K F L
    have : FiniteDimensional K E := inferInstance
    have : Normal K E := inferInstance
    have : Algebra.IsSeparable K E := Algebra.IsSeparable.of_algHom _ _ E.val
    refine ⟨E, inferInstance, ⟨⟩, ?_⟩
    exact IntermediateField.le_normalClosure F (IntermediateField.subset_adjoin K {x} rfl)
