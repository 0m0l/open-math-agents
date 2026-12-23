import OMAStatements.S_mo_420454
open OMA.S_mo_420454
theorem OMA.solution : type_of% @OMA.S_mo_420454.main := by
  rintro ⟨T, hT, h⟩
  let c t : Cartesian := ![0, t, 2]
  have hr t : 1 < radius (c t) := by
    simp [radius, c]; rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hT' := hT.comp_continuous (continuous_pi fun i => by fin_cases i <;> fun_prop) hr
  let f t := (t * T (c t) 1 0 + 2 * T (c t) 2 0) * (t ^ 2 + 4)
  have hf : Continuous f :=
    ((continuous_id.mul (hT'.matrix_elem 1 0)).add (continuous_const.mul (hT'.matrix_elem 2 0))).mul
      (by fun_prop)
  have he t (ht : t ≠ 0) : t * f t = -|t| := by
    have hq : radius (c t) ^ 2 = t ^ 2 + 4 := by
      simp [radius, c]; rw [Real.sq_sqrt (by positivity)]; ring
    have hh : 2 / radius (c t) * T (c t) 2 0 * -t + t / radius (c t) * T (c t) 1 0 * -t =
        |t| / radius (c t) ^ 3 := by
      simpa [evalTensor, radial, azimuthal, Fin.sum_univ_three, c, Real.sqrt_sq_eq_abs] using
        h (c t) (hr t) ht
    field_simp [(zero_lt_one.trans (hr t)).ne'] at hh
    dsimp [f]; rw [← hq]; linarith
  have h1 : Set.EqOn f (fun _ => -1) (Set.Ioi 0) := fun t (ht : 0 < t) =>
    mul_left_cancel₀ ht.ne' (by simpa [abs_of_pos ht] using he t ht.ne')
  have h2 : Set.EqOn f (fun _ => 1) (Set.Iio 0) := fun t (ht : t < 0) =>
    mul_left_cancel₀ ht.ne (by simpa [abs_of_neg ht] using he t ht.ne)
  linarith [h1.closure hf continuous_const (by simp [closure_Ioi] : (0 : ℝ) ∈ _),
    h2.closure hf continuous_const (by simp [closure_Iio] : (0 : ℝ) ∈ _)]
