import OMAStatements.S_mo_327379

theorem OMA.solution : type_of% @OMA.S_mo_327379.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ τ J D h_norm h_comp h_compat
  have h_ehrling :
      ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧ ∀ x : X, ‖τ x‖ ≤ ε * ‖x‖ + Cε * ‖J x‖ := by
    intro ε hε
    by_contra h_neg
    push_neg at h_neg
    have h_seq : ∀ n : ℕ, ∃ x : X, ε * ‖x‖ + ((n : ℝ) + 1) * ‖J x‖ < ‖τ x‖ := by
      intro n
      exact h_neg ((n : ℝ) + 1) (by positivity)
    choose x hx using h_seq
    have hx_pos : ∀ n : ℕ, 0 < ‖x n‖ := by
      intro n
      by_contra hle
      have h0 : ‖x n‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      have hτ0 : ‖τ (x n)‖ ≤ 0 := by
        calc ‖τ (x n)‖ ≤ ‖τ‖ * ‖x n‖ := τ.le_opNorm (x n)
          _ = 0 := by rw [h0, mul_zero]
      have h_nonneg : 0 ≤ ε * ‖x n‖ + ((n : ℝ) + 1) * ‖J (x n)‖ := by positivity
      linarith [hx n]
    let u : ℕ → X := fun n => (‖x n‖⁻¹ : ℝ) • x n
    have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := by
      intro n
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hx_pos n))]
      exact inv_mul_cancel₀ (ne_of_gt (hx_pos n))
    have hu_le : ∀ n : ℕ, ‖u n‖ ≤ 1 := fun n => le_of_eq (hu_norm n)
    have hu_ineq : ∀ n : ℕ, ε + ((n : ℝ) + 1) * ‖J (u n)‖ < ‖τ (u n)‖ := by
      intro n
      have hpos : 0 < ‖x n‖ := hx_pos n
      have hinv : 0 < ‖x n‖⁻¹ := inv_pos.mpr hpos
      have hmul := mul_lt_mul_of_pos_left (hx n) hinv
      have hτu : ‖τ (u n)‖ = ‖x n‖⁻¹ * ‖τ (x n)‖ := by
        simp only [u, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
      have hJu : ‖J (u n)‖ = ‖x n‖⁻¹ * ‖J (x n)‖ := by
        simp only [u, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
      rw [hτu, hJu]
      have hcancel : ‖x n‖⁻¹ * (ε * ‖x n‖ + ((n : ℝ) + 1) * ‖J (x n)‖) =
          ε + ((n : ℝ) + 1) * (‖x n‖⁻¹ * ‖J (x n)‖) := by
        field_simp [ne_of_gt hpos]
      linarith
    have hJ_tendsto : Filter.Tendsto (fun n => J (u n)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_upper : Filter.Tendsto (fun n : ℕ => ‖τ‖ / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      refine squeeze_zero (fun n => norm_nonneg _) ?_ h_upper
      intro n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle1 : ((n : ℝ) + 1) * ‖J (u n)‖ ≤ ‖τ‖ := by
        have h1 : ‖τ (u n)‖ ≤ ‖τ‖ := by
          calc ‖τ (u n)‖ ≤ ‖τ‖ * ‖u n‖ := τ.le_opNorm (u n)
            _ = ‖τ‖ := by rw [hu_norm n, mul_one]
        linarith [hu_ineq n]
      exact (le_div_iff₀ hn1).mpr (by linarith)
    obtain ⟨φ, y, hφ_mono, hτ_tendsto⟩ := h_comp u hu_le
    have hJ_sub : Filter.Tendsto (fun k => J (u (φ k))) Filter.atTop (nhds 0) :=
      hJ_tendsto.comp hφ_mono.tendsto_atTop
    have hy0 : y = 0 := h_compat (fun k => u (φ k)) y (fun k => hu_le (φ k)) hJ_sub hτ_tendsto
    rw [hy0] at hτ_tendsto
    have hnorm_tendsto : Filter.Tendsto (fun k => ‖τ (u (φ k))‖) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hτ_tendsto
    have hε_le : ε ≤ 0 := by
      refine ge_of_tendsto hnorm_tendsto (Filter.Eventually.of_forall fun k => ?_)
      have hnn : 0 ≤ ((φ k : ℝ) + 1) * ‖J (u (φ k))‖ := by positivity
      linarith [hu_ineq (φ k)]
    linarith
  refine ⟨h_ehrling, ?_⟩
  intro C hC
  have h2C : 0 < 2 * C := by positivity
  let ε : ℝ := (Real.sqrt (2 * C))⁻¹
  have hε : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr h2C)
  obtain ⟨Cε, hCε, h_est⟩ := h_ehrling ε hε
  refine ⟨1 + 2 * C * Cε ^ 2, by positivity, ?_⟩
  intro x
  have h1 : ‖τ x‖ ^ 2 ≤ (ε * ‖x‖ + Cε * ‖J x‖) ^ 2 := by
    have hnn : 0 ≤ ‖τ x‖ := norm_nonneg _
    have hle := h_est x
    nlinarith
  have h2 : (ε * ‖x‖ + Cε * ‖J x‖) ^ 2 ≤ 2 * (ε * ‖x‖) ^ 2 + 2 * (Cε * ‖J x‖) ^ 2 := by
    nlinarith [sq_nonneg (ε * ‖x‖ - Cε * ‖J x‖)]
  have hε_sq : 2 * C * ε ^ 2 = 1 := by
    simp only [ε, inv_pow, Real.sq_sqrt (le_of_lt h2C)]
    exact mul_inv_cancel₀ (ne_of_gt h2C)
  have h3 : C * ‖τ x‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * C * Cε ^ 2 * ‖J x‖ ^ 2 := by
    calc C * ‖τ x‖ ^ 2
        ≤ C * (2 * (ε * ‖x‖) ^ 2 + 2 * (Cε * ‖J x‖) ^ 2) := by
          exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hC)
      _ = (2 * C * ε ^ 2) * ‖x‖ ^ 2 + 2 * C * Cε ^ 2 * ‖J x‖ ^ 2 := by ring
      _ = ‖x‖ ^ 2 + 2 * C * Cε ^ 2 * ‖J x‖ ^ 2 := by rw [hε_sq, one_mul]
  linarith [h_norm x]
