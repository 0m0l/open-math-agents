import OMAStatements.S_mo_234749

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  have key : ∀ t : ℝ, ((1-t) • A + t • C) * ((1-t) • B + t • D) - ((1-t) • B + t • D) * ((1-t) • A + t • C) =
      (t * (1 - t)) • (A * D + C * B - (B * C + D * A)) := by
    intro t
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAB, hCD]
    module
  constructor
  · intro h
    have h1 := key (1/2)
    rw [h (1/2), sub_self] at h1
    rcases smul_eq_zero.mp h1.symm with hc | hx
    · norm_num at hc
    · exact sub_eq_zero.mp hx
  · intro h t
    have h1 := key t
    rw [h, sub_self, smul_zero, sub_eq_zero] at h1
    exact h1
