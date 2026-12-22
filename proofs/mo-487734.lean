import OMAStatements.S_mo_487734

open OMA.S_mo_487734

theorem OMA.solution : type_of% @OMA.S_mo_487734.main := by
  intro Fixed Sec D x₁ x₂ hlim hx₁
  exact (D.corrPreserves x₂).mpr
    (D.transport hlim ((D.corrPreserves x₁).mp hx₁))
