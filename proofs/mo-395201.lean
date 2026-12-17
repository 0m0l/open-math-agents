import OMAStatements.S_mo_395201

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_395201.main := by
  rintro ⟨f, σ₀, h⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = max σ₀ 0 + 1 := ⟨_, rfl⟩
  have hσ0 : σ₀ < σ := by linarith [le_max_left σ₀ 0]
  have hσ1 : 1 ≤ σ := by linarith [le_max_right σ₀ 0]
  -- On the line `Re s = σ` the Laplace transform is bounded by `C`.
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-((σ : ℂ) * t)) * f t‖ :=
    ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ integral_nonneg fun t => norm_nonneg _
  have hsq : ∀ T, ((⟨σ, T⟩ : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = ⟨σ, T⟩ := fun T => by
    simp [one_div]
  have hne : ∀ T, (⟨σ, T⟩ : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := fun T h0 => by
    have := congrArg Complex.re (hsq T)
    rw [h0] at this
    simp at this
    linarith
  have key : ∀ T, ‖Complex.sin ⟨σ, T⟩‖ ≤ C * ‖(⟨σ, T⟩ : ℂ) ^ (1 / 2 : ℂ)‖ := fun T => by
    have e : ∀ t : ℝ, ‖Complex.exp (-((⟨σ, T⟩ : ℂ) * t)) * f t‖
        = ‖Complex.exp (-((σ : ℂ) * t)) * f t‖ := fun t => by
      simp [norm_mul, Complex.norm_exp]
    have b : ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((⟨σ, T⟩ : ℂ) * t)) * f t‖ ≤ C :=
      hC ▸ (norm_integral_le_integral_norm _).trans
        (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall e)))
    rw [(h ⟨σ, T⟩ hσ0).2, norm_div] at b
    exact (div_le_iff₀ (norm_pos_iff.2 (hne T))).1 b
  -- `|√s| ≤ 1 + |s|`, and `|s| ≤ σ + |T|`.
  have hn : ∀ T, ‖(⟨σ, T⟩ : ℂ) ^ (1 / 2 : ℂ)‖ ≤ 1 + (σ + |T|) := fun T => by
    have h2 : ‖(⟨σ, T⟩ : ℂ) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖(⟨σ, T⟩ : ℂ)‖ := by rw [← norm_pow, hsq]
    have h3 : ‖(⟨σ, T⟩ : ℂ)‖ ≤ |σ| + |T| := Complex.norm_le_abs_re_add_abs_im _
    rw [abs_of_nonneg (by linarith)] at h3
    nlinarith [sq_nonneg (‖(⟨σ, T⟩ : ℂ) ^ (1 / 2 : ℂ)‖ - 1)]
  -- `|sin (σ + i T)| ≥ (e^T - e^{-T}) / 2`.
  have hsin : ∀ T, (Real.exp T - Real.exp (-T)) / 2 ≤ ‖Complex.sin ⟨σ, T⟩‖ := fun T => by
    have e1 : ‖Complex.sin ⟨σ, T⟩‖ = ‖Complex.exp (-(⟨σ, T⟩ : ℂ) * Complex.I)
        - Complex.exp ((⟨σ, T⟩ : ℂ) * Complex.I)‖ / 2 := by
      rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]; simp
    have e2 := norm_sub_norm_le (Complex.exp (-(⟨σ, T⟩ : ℂ) * Complex.I))
      (Complex.exp ((⟨σ, T⟩ : ℂ) * Complex.I))
    have r1 : (-(⟨σ, T⟩ : ℂ) * Complex.I).re = T := by simp
    have r2 : ((⟨σ, T⟩ : ℂ) * Complex.I).re = -T := by simp
    rw [Complex.norm_exp, Complex.norm_exp, r1, r2] at e2
    rw [e1]; linarith
  -- Exponential growth beats the bound at `T = 4 C + 2 (1 + σ)`.
  have hT : 0 ≤ 4 * C + 2 * (1 + σ) := by linarith
  have k1 := key (4 * C + 2 * (1 + σ))
  have k2 := hsin (4 * C + 2 * (1 + σ))
  have k3 := hn (4 * C + 2 * (1 + σ))
  rw [abs_of_nonneg hT] at k3
  have k4 := Real.quadratic_le_exp_of_nonneg hT
  have k5 := Real.exp_le_one_iff.2 (by linarith : -(4 * C + 2 * (1 + σ)) ≤ 0)
  nlinarith [mul_nonneg hC0 (by linarith : 0 ≤ σ), sq_nonneg σ]
