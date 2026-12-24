import OMAStatements.S_mo_209414
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_209414.green_zero (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (f : ℝ → ℝ)
    (hf : OMA.S_mo_209414.Test f) :
    ∫ x in (0 : ℝ)..1, deriv f x * deriv g x + deriv (deriv f) x * g x = 0 := by
  obtain ⟨hf2, -, -, h0, h1⟩ := hf
  have hdf : ContDiff ℝ 1 (deriv f) := hf2.iterate_deriv' 1 1
  have hdf' : Differentiable ℝ (deriv f) := hdf.differentiable one_ne_zero
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcont1 : Continuous (deriv (deriv f)) := hdf.continuous_deriv le_rfl
  have hcont2 : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hcontf : Continuous (deriv f) := hdf.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => deriv f x * g x)]
  · simp [h0, h1]
  · intro x _
    have := (hdf' x).hasDerivAt.mul (hgd x).hasDerivAt
    rw [add_comm]; exact this
  · apply Continuous.intervalIntegrable
    exact (hcontf.mul hcont2).add (hcont1.mul hgd.continuous)

theorem OMA.solution : type_of% @OMA.S_mo_209414.main := by
  refine ⟨fun g hg => ?_, ?_⟩
  · have hall : ∀ b : ℝ × ℝ, OMA.S_mo_209414.GreenIdentity g b := by
      intro b f hf
      rw [OMA.S_mo_209414.green_zero g hg f hf]
      obtain ⟨-, -, -, h0, h1⟩ := hf
      simp [h0, h1]
    exact ⟨hall, (0, 0), (1, 0), by simp, hall _, hall _⟩
  · intro N hN ⟨C, hC0, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
    have hu : ContDiff ℝ ⊤ (fun x : ℝ => x ^ n) := contDiff_id.pow n
    have h1 := hC _ hu
    have h2 := hN _ hu
    simp only [one_pow, abs_one] at h1
    have hint : ∫ x in (0 : ℝ)..1, ((fun x : ℝ => x ^ n) x) ^ 2 = 1 / (2 * n + 1) := by
      simp only [← pow_mul]
      rw [integral_pow]
      push_cast; ring
    rw [hint] at h2
    have hpos : (0:ℝ) < 2 * n + 1 := by positivity
    have hs : C * Real.sqrt (1 / (2 * n + 1)) < 1 := by
      have hsq : (C * Real.sqrt (1 / (2 * n + 1))) ^ 2 < 1 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [← div_eq_mul_one_div, div_lt_one hpos]
        nlinarith
      nlinarith [mul_nonneg hC0 (Real.sqrt_nonneg (1 / (2 * (n:ℝ) + 1)))]
    nlinarith [mul_le_mul_of_nonneg_left h2 hC0]
