import OMAStatements.S_mo_431657

open OMA.S_mo_431657

theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  let A : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ := ![
    !![1, 0; 0, 0],
    !![0, 1; 0, 0],
    !![0, 0; 0, 1],
    0,
    0
  ]
  let b : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
  refine ⟨2, 2, 5, A, b, by omega, ?_⟩
  rintro ⟨x, y, hmin⟩
  have hval : ∀ u v : Fin 2 → ℝ,
      ∑ i : Fin 5, (b i - dotProduct u (Matrix.mulVec (A i) v)) ^ 2 =
        (1 - u 0 * v 0) ^ 2 + (u 0 * v 1) ^ 2 + (1 - u 1 * v 1) ^ 2 := by
    intro u v
    simp [Fin.sum_univ_five, A, b, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hpos : 0 < (1 - x 0 * y 0) ^ 2 + (x 0 * y 1) ^ 2 + (1 - x 1 * y 1) ^ 2 := by
    have hnn : 0 ≤ (1 - x 0 * y 0) ^ 2 + (x 0 * y 1) ^ 2 + (1 - x 1 * y 1) ^ 2 := by positivity
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have h1 : 1 - x 0 * y 0 = 0 := by nlinarith
    have h2 : x 0 * y 1 = 0 := by nlinarith
    have h3 : 1 - x 1 * y 1 = 0 := by nlinarith
    have hx0 : x 0 ≠ 0 := fun h => by rw [h, zero_mul] at h1; norm_num at h1
    have hy1 : y 1 = 0 := (mul_eq_zero.1 h2).resolve_left hx0
    rw [hy1, mul_zero] at h3
    norm_num at h3
  set S : ℝ := (1 - x 0 * y 0) ^ 2 + (x 0 * y 1) ^ 2 + (1 - x 1 * y 1) ^ 2
  set ε : ℝ := Real.sqrt (S / 2)
  have hε_pos : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε_sq : ε ^ 2 = S / 2 := Real.sq_sqrt (by positivity)
  have htest := hmin ![1, ε⁻¹] ![1, ε]
  rw [hval x y, hval ![1, ε⁻¹] ![1, ε]] at htest
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, mul_one,
    sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add, inv_mul_cancel₀ (ne_of_gt hε_pos),
    add_zero] at htest
  linarith
