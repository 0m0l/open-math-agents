import OMAStatements.S_mo_196088

open OMA.S_mo_196088

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196088.main) := by
  intro h
  let data : KnotData Unit :=
    { fiberedKnotsInHomologySphere := fun _ => True
      inequivalentOrientationPreserving := fun _ => True
      complementsOrientationHomeomorphic := fun _ => True }
  exact h data () True.intro True.intro True.intro
