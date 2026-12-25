import OMAStatements.S_mo_167877

open OMA.S_mo_167877

theorem OMA.solution : type_of% @OMA.S_mo_167877.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ a b p q
    refine ⟨?_, ?_, ?_⟩
    · unfold nrd qmul
      ring
    · simp only [qmul, qconj, nrd, Prod.mk.injEq]
      constructor
      · ring
      · exact ⟨by ring, by ring, by ring⟩
    · simp only [qmul, qconj, nrd, Prod.mk.injEq]
      constructor
      · ring
      · exact ⟨by ring, by ring, by ring⟩
  · intro K _ a b p hp
    let d := nrd a b p
    have hd : d ≠ 0 := hp
    refine ⟨(p.1 / d, -p.2.1 / d, -p.2.2.1 / d, -p.2.2.2 / d), ?_, ?_⟩
    all_goals
      simp only [qmul, Prod.mk.injEq]
      constructor
      · field_simp [hd]
        unfold d nrd
        ring
      · refine ⟨?_, ?_, ?_⟩ <;> field_simp [hd] <;> ring
  · intro K _ h
    dsimp only
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨t, x, y, z⟩ ⟨u, v, w, s⟩ he
      have h00 := congrFun (congrFun he 0) 0
      have h01 := congrFun (congrFun he 0) 1
      have h10 := congrFun (congrFun he 1) 0
      have h11 := congrFun (congrFun he 1) 1
      change t + x = u + v at h00
      change y + z = w + s at h01
      change y - z = w - s at h10
      change t - x = u - v at h11
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        apply mul_left_cancel₀ h
        first | linear_combination h00 + h11 | linear_combination h00 - h11 | linear_combination h01 + h10 | linear_combination h01 - h10
    · intro M
      refine ⟨((M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2,
        (M 0 1 + M 1 0) / 2, (M 0 1 - M 1 0) / 2), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp <;> field_simp [h] <;> ring
    · intro p q
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, qmul] <;> ring
    · intro p
      simp [Matrix.det_fin_two, nrd]
      ring
    · constructor
      · intro he
        exact one_ne_zero (congrArg Prod.fst he)
      · norm_num [nrd]
  · rintro ⟨t, x, y, z⟩
    simp only [nrd, Prod.mk.injEq]
    constructor
    · intro h
      have ht : t ^ 2 = 0 := by nlinarith [sq_nonneg t, sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg t, sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg t, sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hz : z ^ 2 = 0 := by nlinarith [sq_nonneg t, sq_nonneg x, sq_nonneg y, sq_nonneg z]
      exact ⟨eq_zero_of_pow_eq_zero ht, eq_zero_of_pow_eq_zero hx,
        eq_zero_of_pow_eq_zero hy, eq_zero_of_pow_eq_zero hz⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      norm_num
