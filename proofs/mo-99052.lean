import OMAStatements.S_mo_99052

-- Problem: mo-99052
-- Statement: statements/mo-99052.lean (declaration OMA.S_mo_99052.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    have hz : z = -(x + y) := by linear_combination h
    subst hz
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_eq_mul_self X
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_eq_mul_self Y
    subst hx hy
    have h2 : (x * x + y * y - Z - 2 * x * y) * (x * x + y * y - Z + 2 * x * y) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · refine ⟨x, -y, y - x, by ring, by ring, by ring, ?_⟩
      linear_combination h3
    · refine ⟨x, y, -(x + y), by ring, by ring, by ring, ?_⟩
      linear_combination h3
