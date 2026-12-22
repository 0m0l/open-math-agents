import OMAStatements.S_mo_155501

open OMA.S_mo_155501

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155501.main) := by
  intro h
  let data : ResolutionData Unit := ⟨fun _ => True, fun _ => True, fun _ => False⟩
  exact h data () True.intro True.intro
