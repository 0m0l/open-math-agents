import OMAStatements.S_mo_395201

open MeasureTheory Complex

theorem OMA.solution : type_of% @OMA.S_mo_395201.main := by
  rintro ⟨f, σ₀, h⟩
  obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : ℝ, σ₀ < σ ∧ 1 ≤ σ :=
    ⟨max σ₀ 0 + 1, by linarith [le_max_left σ₀ 0], by linarith [le_max_right σ₀ 0]⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∫ t in Set.Ioi (0 : ℝ), ‖exp (-((σ : ℂ) * t)) * f t‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ integral_nonneg fun t => norm_nonneg _
  have key : ∀ s : ℂ, s.re = σ → ‖sin s‖ ≤ C * ‖s ^ (1 / 2 : ℂ)‖ := fun s hs => by
    have hne : s ^ (1 / 2 : ℂ) ≠ 0 := fun h0 => by
      simp [cpow_eq_zero_iff] at h0
      simp [h0] at hs
      linarith
    have b : ‖∫ t in Set.Ioi (0 : ℝ), exp (-(s * t)) * f t‖ ≤ C := by
      rw [hC]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (Filter.Eventually.of_forall fun t => ?_)))
      dsimp only
      rw [norm_mul, norm_mul, norm_exp, norm_exp]
      simp [hs]
    rw [(h s (hs ▸ hσ0)).2, norm_div] at b
    exact (div_le_iff₀ (norm_pos_iff.2 hne)).1 b
  have hn : ∀ s : ℂ, s.re = σ → ‖s ^ (1 / 2 : ℂ)‖ ≤ 1 + (σ + |s.im|) := fun s hs => by
    have h2 : ‖s ^ (1 / 2 : ℂ)‖ ^ 2 = ‖s‖ := by rw [← norm_pow, ← cpow_nat_mul]; simp
    have h3 := norm_le_abs_re_add_abs_im s
    rw [hs, abs_of_nonneg (by linarith : 0 ≤ σ)] at h3
    nlinarith [sq_nonneg (‖s ^ (1 / 2 : ℂ)‖ - 1)]
  have hsin : ∀ s : ℂ, s.re = σ → (Real.exp s.im - Real.exp (-s.im)) / 2 ≤ ‖sin s‖ := fun s hs => by
    have e1 : ‖sin s‖ = ‖exp (-(s * I)) - exp (s * I)‖ / 2 := by
      rw [sin, norm_div, norm_mul, norm_I, mul_one]; simp
    have e2 := norm_sub_norm_le (exp (-(s * I))) (exp (s * I))
    rw [norm_exp, norm_exp] at e2
    simp at e2
    rw [e1]; linarith
  obtain ⟨T, hT0, hTe⟩ : ∃ T : ℝ, 0 ≤ T ∧ T = 4 * C + 2 * (1 + σ) := ⟨_, by linarith, rfl⟩
  have k1 := key ⟨σ, T⟩ rfl
  have k2 := hsin ⟨σ, T⟩ rfl
  have k3 := hn ⟨σ, T⟩ rfl
  rw [abs_of_nonneg hT0] at k3
  have k4 := Real.quadratic_le_exp_of_nonneg hT0
  have k5 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have k6 := mul_le_mul_of_nonneg_left k3 hC0
  nlinarith [mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ σ), sq_nonneg σ]
