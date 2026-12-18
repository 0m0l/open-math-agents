import OMAStatements.S_mo_491814

open Real OMA.S_mo_491814

theorem OMA.solution : type_of% @OMA.S_mo_491814.main := fun a b ha hb => by
  have w {θ} (hs : 0 ≤ sin θ) : width a b θ = a * |cos θ| + b * sin θ := by
    have p (x y) (hx : x ∈ Set.Icc 0 a) (hy : y ∈ Set.Icc 0 b) :
        x * cos θ + y * sin θ ∈ projected a b θ := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    rcases le_total 0 (cos θ) with hc | hc
    · rw [width, IsGreatest.csSup_eq ⟨p a b ⟨ha.le, le_rfl⟩ ⟨hb.le, le_rfl⟩, by
          rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; nlinarith [hx.2, hy.2]⟩,
        IsLeast.csInf_eq ⟨p 0 0 ⟨le_rfl, ha.le⟩ ⟨le_rfl, hb.le⟩, by
          rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; nlinarith [hx.1, hy.1]⟩, abs_of_nonneg hc]; ring
    · rw [width, IsGreatest.csSup_eq ⟨p 0 b ⟨le_rfl, ha.le⟩ ⟨hb.le, le_rfl⟩, by
          rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; nlinarith [hx.1, hy.2]⟩,
        IsLeast.csInf_eq ⟨p a 0 ⟨ha.le, le_rfl⟩ ⟨le_rfl, hb.le⟩, by
          rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; nlinarith [hx.2, hy.1]⟩, abs_of_nonpos hc]; ring
  have h1 : Set.EqOn (width a b) (fun θ => a * |cos θ| + b * sin θ) (Set.uIcc 0 π) := fun θ h =>
    w (sin_nonneg_of_mem_Icc (by rwa [Set.uIcc_of_le pi_pos.le] at h))
  have hc : ∫ θ in (0 : ℝ)..π, |cos θ| = 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_congr (a := 0) (b := π / 2) (g := cos) fun θ h => by
        rw [Set.uIcc_of_le (by positivity)] at h
        exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [h.1, pi_pos], h.2⟩),
      intervalIntegral.integral_congr (a := π / 2) (b := π) (g := fun θ => -cos θ) fun θ h => by
        rw [Set.uIcc_of_le (by linarith [pi_pos])] at h
        exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h.1 (by linarith [h.2, pi_pos])),
      intervalIntegral.integral_neg, integral_cos, integral_cos]
    norm_num
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc, integral_sin]
  norm_num; ring
