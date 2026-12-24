import OMAStatements.S_mo_143165

open PowerSeries OMA.S_mo_143165

theorem OMA.solution : type_of% @OMA.S_mo_143165.main := by
  constructor
  · intro R _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g
      apply PowerSeries.ext
      intro n
      simp only [thetaOp, coeff_mk, map_add, mul_add]
    · intro r f
      apply PowerSeries.ext
      intro n
      simp only [thetaOp, coeff_mk, map_smul, smul_eq_mul]
      exact mul_left_comm _ _ _
    · intro f g
      apply PowerSeries.ext
      intro n
      simp only [thetaOp, map_add, coeff_mk, coeff_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.mem_antidiagonal.mp hp, Nat.cast_add, add_mul,
        mul_assoc, mul_left_comm (p.2 : R)]
    · intro n
      apply PowerSeries.ext
      intro m
      by_cases h : m = n <;> simp [thetaOp, coeff_X_pow, h]
  · intro R _ _ _ f
    constructor
    · intro h
      refine ⟨coeff 0 f, PowerSeries.ext fun n => ?_⟩
      rw [coeff_C]
      split
      · subst n
        rfl
      · rename_i hn
        have he := congrArg (coeff n) h
        simp only [thetaOp, coeff_mk, map_zero] at he
        exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn)
    · rintro ⟨c, rfl⟩
      apply PowerSeries.ext
      intro n
      by_cases h : n = 0 <;> simp [thetaOp, coeff_C, h]
