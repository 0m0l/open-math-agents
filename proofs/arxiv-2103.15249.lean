import OMAStatements.S_arxiv_2103_15249

open Real

private lemma two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π / 2) :
    (2 / π) * x ≤ sin x :=
  Real.mul_le_sin hx0 hxpi

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15249.main := by
  intro d hd
  set n : ℕ := d - 2
  have hd_eq : (d : ℝ) = (n : ℝ) + 2 := by
    have : d = n + 2 := (Nat.sub_add_cancel hd).symm
    exact_mod_cast this
  have hpos_int : 0 < ∫ θ in (0)..π, sin θ ^ n := by
    apply intervalIntegral.integral_pos Real.pi_pos
    · exact (continuous_sin.pow n).continuousOn
    · intro θ hθ
      exact pow_nonneg (sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩) n
    · refine ⟨π / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      simp [sin_pi_div_two]
  have hid : ((n : ℝ) + 2) * ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ n =
      ∫ θ in (0)..π, sin θ ^ n := by
    have hderiv : ∀ θ ∈ Set.uIcc 0 π,
        HasDerivAt (fun x => cos x * sin x ^ (n + 1))
          (((n : ℝ) + 2) * (cos θ ^ 2 * sin θ ^ n) - sin θ ^ n) θ := by
      intro θ _
      have h1 : HasDerivAt cos (-sin θ) θ := hasDerivAt_cos θ
      have h2 : HasDerivAt (fun x => sin x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * sin θ ^ n * cos θ) θ := by
        simpa [Nat.add_sub_cancel] using (hasDerivAt_sin θ).fun_pow (n + 1)
      refine (h1.mul h2).congr_deriv ?_
      have hsc : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
      push_cast
      calc (-sin θ) * sin θ ^ (n + 1) + cos θ * (((n : ℝ) + 1) * sin θ ^ n * cos θ)
          = ((n : ℝ) + 1) * (cos θ ^ 2 * sin θ ^ n) - sin θ ^ 2 * sin θ ^ n := by ring
        _ = ((n : ℝ) + 1) * (cos θ ^ 2 * sin θ ^ n) - (1 - cos θ ^ 2) * sin θ ^ n := by
            rw [show sin θ ^ 2 = 1 - cos θ ^ 2 by linarith]
        _ = ((n : ℝ) + 2) * (cos θ ^ 2 * sin θ ^ n) - sin θ ^ n := by ring
    have hint : IntervalIntegrable
        (fun θ => ((n : ℝ) + 2) * (cos θ ^ 2 * sin θ ^ n) - sin θ ^ n)
        MeasureTheory.volume 0 π :=
      (((continuous_cos.pow 2).mul (continuous_sin.pow n)).const_mul _ |>.sub
        (continuous_sin.pow n)).intervalIntegrable 0 π
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [sin_pi, sin_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_self] at hftc
    have hint1 : IntervalIntegrable (fun θ => ((n : ℝ) + 2) * (cos θ ^ 2 * sin θ ^ n))
        MeasureTheory.volume 0 π :=
      (((continuous_cos.pow 2).mul (continuous_sin.pow n)).const_mul _).intervalIntegrable 0 π
    have hint2 : IntervalIntegrable (fun θ => sin θ ^ n) MeasureTheory.volume 0 π :=
      (continuous_sin.pow n).intervalIntegrable 0 π
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    linarith
  have hlow_pt : ∀ θ ∈ Set.Icc 0 π,
      cos θ ^ 2 * sin θ ^ n ≤ (π / 2 - θ) ^ 2 * sin θ ^ n := by
    intro θ hθ
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sin_nonneg_of_mem_Icc hθ) n)
    have h1 : |cos θ| ≤ |π / 2 - θ| := by
      rw [← sin_pi_div_two_sub]
      exact abs_sin_le_abs
    have h2 : cos θ ^ 2 ≤ (π / 2 - θ) ^ 2 := by
      nlinarith [sq_abs (cos θ), sq_abs (π / 2 - θ), abs_nonneg (cos θ), abs_nonneg (π / 2 - θ)]
    exact h2
  have hupp_pt : ∀ θ ∈ Set.Icc 0 π,
      (π / 2 - θ) ^ 2 * sin θ ^ n ≤ (π ^ 2 / 4) * (cos θ ^ 2 * sin θ ^ n) := by
    intro θ hθ
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sin_nonneg_of_mem_Icc hθ) n)
    have habs : |π / 2 - θ| ≤ π / 2 := abs_le.mpr ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩
    have hsin : (2 / π) * |π / 2 - θ| ≤ |cos θ| := by
      rw [← sin_pi_div_two_sub]
      rcases le_or_gt 0 (π / 2 - θ) with hu | hu
      · rw [abs_of_nonneg hu, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hu (by linarith [hθ.1, hθ.2]))]
        exact two_div_pi_mul_le_sin hu (by linarith [hθ.1, hθ.2])
      · rw [abs_of_neg hu]
        have h1 : 0 ≤ -(π / 2 - θ) := neg_nonneg.mpr hu.le
        have h2 : -(π / 2 - θ) ≤ π / 2 := by linarith [hθ.1, hθ.2]
        have h3 : 0 ≤ sin (-(π / 2 - θ)) := sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
        rw [sin_neg] at h3
        rw [abs_of_nonpos (by linarith)]
        have h4 := two_div_pi_mul_le_sin h1 h2
        rw [sin_neg] at h4
        linarith
    have hpi : (0 : ℝ) < π := Real.pi_pos
    have hmul : |π / 2 - θ| ≤ (π / 2) * |cos θ| := by
      have : (π / 2) * ((2 / π) * |π / 2 - θ|) ≤ (π / 2) * |cos θ| :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      have hsimp : (π / 2) * ((2 / π) * |π / 2 - θ|) = |π / 2 - θ| := by field_simp
      linarith
    have hsq : |π / 2 - θ| ^ 2 ≤ ((π / 2) * |cos θ|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hmul 2
    rw [sq_abs] at hsq
    calc (π / 2 - θ) ^ 2 ≤ ((π / 2) * |cos θ|) ^ 2 := hsq
      _ = (π ^ 2 / 4) * cos θ ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hlow_int : ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ n ≤
      ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n := by
    apply intervalIntegral.integral_mono_on Real.pi_pos.le
    · exact ((continuous_cos.pow 2).mul (continuous_sin.pow n)).intervalIntegrable 0 π
    · exact (((continuous_const.sub continuous_id).pow 2).mul (continuous_sin.pow n)).intervalIntegrable 0 π
    · exact hlow_pt
  have hupp_int : ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n ≤
      (π ^ 2 / 4) * ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on Real.pi_pos.le
    · exact (((continuous_const.sub continuous_id).pow 2).mul (continuous_sin.pow n)).intervalIntegrable 0 π
    · exact ((((continuous_cos.pow 2).mul (continuous_sin.pow n)).const_mul _)).intervalIntegrable 0 π
    · exact hupp_pt
  have hfact : ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ n =
      (1 / (4 * π ^ 2)) * ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext θ; ring
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [hd_eq, hfact]
  constructor
  · have h1 : (1 / ((n : ℝ) + 2)) * ∫ θ in (0)..π, sin θ ^ n =
        ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ n := by
      rw [← hid]; field_simp
    have h2 : (1 / ((n : ℝ) + 2)) ≤
        (1 / ∫ θ in (0)..π, sin θ ^ n) * ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n := by
      rw [one_div (∫ θ in (0)..π, sin θ ^ n), le_inv_mul_iff₀ hpos_int, mul_comm]
      linarith [h1, hlow_int]
    calc 1 / (4 * π ^ 2 * ((n : ℝ) + 2))
        = (1 / (4 * π ^ 2)) * (1 / ((n : ℝ) + 2)) := by field_simp
      _ ≤ (1 / (4 * π ^ 2)) * ((1 / ∫ θ in (0)..π, sin θ ^ n) *
            ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / ∫ θ in (0)..π, sin θ ^ n) *
            ((1 / (4 * π ^ 2)) * ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n) := by ring
  · have h1 : ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ n =
        (1 / ((n : ℝ) + 2)) * ∫ θ in (0)..π, sin θ ^ n := by
      rw [← hid]; field_simp
    have h2 : (1 / ∫ θ in (0)..π, sin θ ^ n) * ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n ≤
        (π ^ 2 / 4) * (1 / ((n : ℝ) + 2)) := by
      rw [one_div, inv_mul_le_iff₀ hpos_int]
      have h3 : (∫ θ in (0)..π, sin θ ^ n) * ((π ^ 2 / 4) * (1 / ((n : ℝ) + 2))) =
          (π ^ 2 / 4) * ((1 / ((n : ℝ) + 2)) * ∫ θ in (0)..π, sin θ ^ n) := by ring
      rw [h1] at hupp_int
      linarith [hupp_int, h3]
    calc (1 / ∫ θ in (0)..π, sin θ ^ n) *
          ((1 / (4 * π ^ 2)) * ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n)
        = (1 / (4 * π ^ 2)) * ((1 / ∫ θ in (0)..π, sin θ ^ n) *
            ∫ θ in (0)..π, (π / 2 - θ) ^ 2 * sin θ ^ n) := by ring
      _ ≤ (1 / (4 * π ^ 2)) * ((π ^ 2 / 4) * (1 / ((n : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / (16 * ((n : ℝ) + 2)) := by field_simp; ring
