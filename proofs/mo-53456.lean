import OMAStatements.S_mo_53456

-- Problem: MO 53456 (Legendre's formula: (p - 1) * v_p(n!) = n - digit sum of n base p)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_53456.main := by
  intro p n hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact sub_one_mul_padicValNat_factorial n
