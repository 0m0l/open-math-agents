import OMAStatements.S_mo_420454

open OMA.S_mo_420454

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_420454.main := by
  rintro ⟨T, hT, h⟩
  let c : ℝ → Cartesian := fun t => ![0, t, 2]
  let b : ℝ → ℝ := fun t => radius (c t)
  have hc : Continuous c := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [c] <;> fun_prop
  have hc0 (t : ℝ) : c t 0 = 0 := rfl
  have hc1 (t : ℝ) : c t 1 = t := rfl
  have hc2 (t : ℝ) : c t 2 = 2 := rfl
  have ha0 (t : ℝ) : azimuthal (c t) 0 = -t := rfl
  have ha1 (t : ℝ) : azimuthal (c t) 1 = 0 := rfl
  have ha2 (t : ℝ) : azimuthal (c t) 2 = 0 := rfl
  have hb_eq (t : ℝ) : b t = Real.sqrt (t ^ 2 + 4) := by
    norm_num [b, radius, hc0, hc1, hc2]
  have hb : Continuous b := by
    simp only [show b = fun t => Real.sqrt (t ^ 2 + 4) from funext hb_eq]
    fun_prop
  have hlarge (t : ℝ) : 1 < b t := by
    rw [hb_eq, Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith [sq_nonneg t]
  have hne (t : ℝ) : b t ≠ 0 := ne_of_gt (lt_trans zero_lt_one (hlarge t))
  have hTc : Continuous (fun t => T (c t)) :=
    hT.comp_continuous hc (fun t => hlarge t)
  let f : ℝ → ℝ := fun t =>
    -(t / b t * T (c t) 1 0 + 2 / b t * T (c t) 2 0) * b t ^ 3
  have hf : Continuous f := by
    have h1 := hTc.matrix_elem 1 0
    have h2 := hTc.matrix_elem 2 0
    exact (((continuous_id.div hb hne).mul h1).add
      ((continuous_const.div hb hne).mul h2)).neg.mul (hb.pow 3)
  have he (t : ℝ) (ht : t ≠ 0) : t * f t = |t| := by
    have hh := h (c t) (hlarge t) (by simpa only [hc1] using ht)
    calc
      t * f t = evalTensor (T (c t)) (radial (c t)) (azimuthal (c t)) * b t ^ 3 := by
        simp only [f, evalTensor, radial, Fin.sum_univ_three, hc0, hc1, hc2, ha0, ha1, ha2,
          mul_zero, zero_div, zero_mul, add_zero, zero_add]
        change t * (-(t / b t * T (c t) 1 0 + 2 / b t * T (c t) 2 0) * b t ^ 3) = _
        ring
      _ = |t| := by
        rw [hh]
        change Real.sqrt ((c t) 0 ^ 2 + (c t) 1 ^ 2) / b t ^ 3 * b t ^ 3 = |t|
        rw [div_mul_cancel₀ _ (pow_ne_zero _ (hne t))]
        simpa [hc0, hc1] using Real.sqrt_sq_eq_abs t
  have hp : Set.EqOn f (fun _ => 1) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have ht' : 0 < t := ht
    have hh := he t (ne_of_gt ht')
    rw [abs_of_pos ht'] at hh
    exact (mul_left_cancel₀ (ne_of_gt ht')) (by simpa using hh)
  have hm : Set.EqOn f (fun _ => -1) (Set.Iio (0 : ℝ)) := by
    intro t ht
    have ht' : t < 0 := ht
    have hh := he t (ne_of_lt ht')
    rw [abs_of_neg ht'] at hh
    exact (mul_left_cancel₀ (ne_of_lt ht')) (by simpa using hh)
  have hp0 : f 0 = 1 := hp.closure hf continuous_const (by simp [closure_Ioi])
  have hm0 : f 0 = -1 := hm.closure hf continuous_const (by simp [closure_Iio])
  linarith
