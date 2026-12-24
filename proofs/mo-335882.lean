import OMAStatements.S_mo_335882

/-!
Source: https://mathoverflow.net/questions/335882
Credit: @Kay0k1

Explicit nonlinear two-chart neighborhood model for O(-1) plus O(-1): a quadratic shear in the second transition is removed by polynomial chart automorphisms fixing the zero section. Not arbitrary analytic neighborhoods.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335882.main := by
  intro a b
  refine ⟨fun z u => Equiv.addRight (a*z^2*u^2),
    fun w u => Equiv.addRight (-b*w^2*u^2), ?_, ?_⟩
  · intro z; simp
  · intro z hz u v
    simp only [Equiv.coe_addRight]
    field_simp
    <;> ring
