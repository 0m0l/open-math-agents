import OMAStatements.S_mo_442646

open OMA.S_mo_442646

theorem OMA.solution : type_of% @OMA.S_mo_442646.main := by
  intro A inst
  exact ⟨norm_star, star_smul, star_star, fun _ => CStarRing.norm_star_mul_self⟩
