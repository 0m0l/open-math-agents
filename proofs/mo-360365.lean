import OMAStatements.S_mo_360365

open Matrix OMA.S_mo_360365

theorem OMA.solution : type_of% @OMA.S_mo_360365.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S _ A w p hA
    ext i j
    simp only [laplace, ones, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      diagonal_apply, one_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hA]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_ite, mul_zero, sub_zero, one_mul]
      calc
        (∑ x : S, w x * ∑ j : Fin n, A x i j)
            = ∑ x : S, ∑ j : Fin n, w x * A x i j := by
              congr 1; ext x; rw [Finset.mul_sum]
        _ = ∑ j : Fin n, ∑ x : S, w x * A x i j := Finset.sum_comm
        _ = ∑ j : Fin n, (if i = j then 0 else p) := by
              congr 1; ext j; exact hA i j
        _ = ∑ j : Fin n, (p - if i = j then p else 0) := by
              congr 1; ext j; split_ifs <;> ring
        _ = (n : ℝ) * p - p := by
              rw [Finset.sum_sub_distrib]
              simp [nsmul_eq_mul]
        _ = p * ((n : ℝ) * 1) - p * 1 := by ring
    · simp only [hij, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_sub]
      ring
  · intro e t
    rcases e with ⟨b1, b2, b3⟩
    cases b1 <;> cases b2 <;> cases b3 <;>
    · simp only [middle, largest, count, Bool.toNat_true, Bool.toNat_false]
      refine ⟨by norm_num, by norm_num, ?_⟩
      simp [laplace, adjThree, edge, Fin.sum_univ_three, Matrix.det_fin_three]
      try ring
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · simp [Fintype.sum_prod_type, Fintype.sum_bool, weight, middle, count]
      try ring
    · simp [Fintype.sum_prod_type, Fintype.sum_bool, weight, largest, count]
      try ring
    · intro t
      simp [Fintype.sum_prod_type, Fintype.sum_bool, weight, laplace, adjThree, edge,
        Fin.sum_univ_three, Matrix.det_fin_three]
      try ring