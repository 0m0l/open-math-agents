import OMAStatements.S_mo_492113

/-!
Source: https://mathoverflow.net/questions/492113
Credit: @Kay0k1

Split quadratic generic Hecke algebra K[T]/((T-a)(T-b)): count distinct geometric branches via roots, including collision. No level asymptotics or realization theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_492113.main := by
  intro K _ _ a b
  refine ⟨{a,b}, ?_, ?_⟩
  · intro x
    rw [show x^2-(a+b)*x+a*b = (x-a)*(x-b) by ring]
    simp [mul_eq_zero, sub_eq_zero]
  · by_cases h : a = b <;> simp [h]
