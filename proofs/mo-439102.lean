import OMAStatements.S_mo_439102

theorem OMA.solution : type_of% @OMA.S_mo_439102.main := by
  intro r L θ hr hrL hθ hθpi
  have hL : 0 < L := lt_trans hr hrL
  have hlam_pos : 0 < r / L := div_pos hr hL
  have hlam_lt : r / L < 1 := (div_lt_one hL).2 hrL
  have h1m_pos : 0 < 1 - r / L := sub_pos.2 hlam_lt
  have hconc_on : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 Real.pi) Real.continuous_sin.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      Real.deriv_sin, Real.deriv_cos, Left.neg_neg_iff]
    exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, le_of_lt Real.pi_pos⟩
  have hb_mem : θ / 2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hne : (0 : ℝ) ≠ θ / 2 := by linarith
  have hconc := hconc_on.2 h0_mem hb_mem hne h1m_pos hlam_pos (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hconc
  have harg : r / L * (θ / 2) = r * θ / (2 * L) := by ring
  rw [harg] at hconc
  have hmul := mul_lt_mul_of_pos_left hconc (by linarith : (0 : ℝ) < 2 * L)
  have h_eq : 2 * L * (r / L * Real.sin (θ / 2)) = 2 * r * Real.sin (θ / 2) := by
    field_simp
  linarith
