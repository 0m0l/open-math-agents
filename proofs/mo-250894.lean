import OMAStatements.S_mo_250894

theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC, hineq⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hbdiff : Differentiable ℝ b := (b.contDiff (n := 1)).differentiable one_ne_zero
  obtain ⟨A, hAe⟩ : ∃ A, A = ∫ x, b x ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B, B = ∫ x, deriv b x ^ 2 := ⟨_, rfl⟩
  have hB : 0 ≤ B := hBe ▸ MeasureTheory.integral_nonneg fun x => sq_nonneg _
  have hA : 0 < A := by
    have hcs : HasCompactSupport (fun x => b x ^ 2) :=
      b.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
    have hint : MeasureTheory.Integrable (fun x => b x ^ 2) :=
      (b.continuous.pow 2).integrable_of_hasCompactSupport hcs
    have h1 : ∫ x in Set.Icc (-1 : ℝ) 1, b x ^ 2 ≤ ∫ x, b x ^ 2 :=
      MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => sq_nonneg _)
    have h2 : ∫ x in Set.Icc (-1 : ℝ) 1, b x ^ 2 = 2 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ)) ?_]
      · simp
        norm_num
      · intro x hx
        have hb : b x = 1 := b.one_of_mem_closedBall (by
          show x ∈ Metric.closedBall (0 : ℝ) 1
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
          exact hx)
        simp [hb]
    rw [hAe]
    linarith
  have hu : ∀ c : ℝ, 0 < c → A + c * c * B ≤ C * (c * c * B) := by
    intro c hc
    have hderiv : ∀ x, deriv (fun x => b (c * x)) x = deriv b (c * x) * c := by
      intro x
      have := (hbdiff (c * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul c)
      rw [show (fun x => b (c * x)) = (⇑b ∘ HMul.hMul c) from rfl, this.deriv, mul_one]
    have h := hineq (fun x => b (c * x)) (b.contDiff.comp (contDiff_const.mul contDiff_id))
      (by simpa [smul_eq_mul] using b.hasCompactSupport.comp_smul hc.ne')
    simp only [hderiv, mul_pow] at h
    have e1 := MeasureTheory.Measure.integral_comp_mul_left (fun y => b y ^ 2) c
    have e2 := MeasureTheory.Measure.integral_comp_mul_left (fun y => deriv b y ^ 2) c
    simp only [smul_eq_mul] at e1 e2
    rw [MeasureTheory.integral_mul_const, e1, e2, abs_of_pos (inv_pos.2 hc), ← hAe, ← hBe] at h
    have h' := mul_le_mul_of_nonneg_left h hc.le
    have r1 : c * (c⁻¹ * A + c⁻¹ * B * c ^ 2) = A + c * c * B := by
      field_simp
    have r2 : c * (C * (c⁻¹ * B * c ^ 2)) = C * (c * c * B) := by
      field_simp
    rw [r1, r2] at h'
    exact h'
  have hK : 0 < (|C| + 1) * (B + 1) := by positivity
  have hc : 0 < min 1 (A / (2 * ((|C| + 1) * (B + 1)))) := lt_min one_pos (by positivity)
  have hc1 : min 1 (A / (2 * ((|C| + 1) * (B + 1)))) ≤ 1 := min_le_left _ _
  have hc2 := min_le_right 1 (A / (2 * ((|C| + 1) * (B + 1))))
  generalize min 1 (A / (2 * ((|C| + 1) * (B + 1)))) = c at hc hc1 hc2
  have h := hu c hc
  have i5 : c * (2 * ((|C| + 1) * (B + 1))) ≤ A := (le_div_iff₀ (by positivity)).1 hc2
  have hcB : 0 ≤ c * c * B := by positivity
  have i1 : C * (c * c * B) ≤ |C| * (c * c * B) := mul_le_mul_of_nonneg_right (le_abs_self C) hcB
  have i2 : c * c * B ≤ c * (B + 1) := by
    nlinarith [mul_nonneg (mul_nonneg hc.le hB) (sub_nonneg.2 hc1)]
  have i3 : |C| * (c * c * B) ≤ |C| * (c * (B + 1)) := mul_le_mul_of_nonneg_left i2 (abs_nonneg C)
  have i4 : |C| * (c * (B + 1)) ≤ c * ((|C| + 1) * (B + 1)) := by
    nlinarith [mul_pos hc (show (0 : ℝ) < B + 1 by linarith)]
  linarith
