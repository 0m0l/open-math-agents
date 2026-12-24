-- Credit: @zhibuzhibu
import OMAStatements.S_mo_192108

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_192108.main := by
  intro A _ _ _ _ _
  classical
  let R := Subring.center A
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R A
  let b := Pi.basisFun R (Fin n)
  let bK := (Submodule.basisOfPid b (LinearMap.ker f)).2
  letI : Projective (ModuleCat.of R (Fin n → R)) :=
    ModuleCat.projective_of_free b
  letI : Projective (ModuleCat.of R (LinearMap.ker f)) :=
    ModuleCat.projective_of_free bK
  apply (projectiveDimension_le_iff _ 1).2
  exact
    (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃
      1 (by infer_instance) (by infer_instance)
