import OMAStatements.S_mo_351975

-- Adapted from the Apache-2.0 open batch PR #192093 by xor2k.

/-!
Substitution by sine gives the cosine moments of the density `(1 - x²)⁻¹ᐟ²` on
`[0, 1]`. Subtracting the cosine moments of the constant density on `[0, π]`
cancels the singularity of the cosine sum kernel at zero. The remaining
oscillatory integrals tend to zero by the Riemann–Lebesgue lemma.
-/

open Filter MeasureTheory Set Real Topology
open scoped FourierTransform

namespace OMA.P_mo_351975

open OMA.S_mo_351975

private noncomputable def density (x : ℝ) : ℝ :=
  (√(1 - x ^ 2))⁻¹

private lemma density_sin (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (π / 2)) :
    density (sin x) * cos x = 1 := by
  have hp := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [hx.1, pi_pos], hx.2⟩
  rw [density, ← cos_eq_sqrt_one_sub_sin_sq (by linarith [hx.1, pi_pos]) hx.2.le]
  exact inv_mul_cancel₀ hp.ne'

private lemma sin_substitution (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..(π / 2), f (sin x)) =
      ∫ x in (0 : ℝ)..1, density x * f x := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := π / 2) (f := sin) (f' := cos)
    (g := fun x => density x * f x) continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x) (by
      rw [min_eq_left pi_div_two_pos.le, max_eq_right pi_div_two_pos.le]
      intro x hx
      exact cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2.le⟩)
  rw [sin_zero, sin_pi_div_two] at h
  rw [← h]
  apply intervalIntegral.integral_congr_Ioo_of_le pi_div_two_pos.le
  intro x hx
  simp only [Function.comp_apply]
  rw [mul_right_comm, density_sin x hx, one_mul]

private lemma density_integrable : IntervalIntegrable density volume 0 1 := by
  have h := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := 0) (b := π / 2) (f := sin) (f' := cos) (g := density)
    continuous_sin.continuousOn (fun x _ => hasDerivAt_sin x) (by
      rw [min_eq_left pi_div_two_pos.le, max_eq_right pi_div_two_pos.le]
      intro x hx
      exact cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2.le⟩)
  rw [sin_zero, sin_pi_div_two] at h
  apply h.mp
  apply (continuous_const.intervalIntegrable (μ := volume) 0 (π / 2) :
    IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (π / 2)).congr_uIoo
  rw [uIoo_of_le pi_div_two_pos.le]
  intro x hx
  exact (density_sin x hx).symm

private lemma density_mass : (∫ x in (0 : ℝ)..1, density x) = π / 2 := by
  simpa using (sin_substitution (fun _ => 1)).symm

private lemma j0_density (n : ℕ) :
    J0 n = (2 / π) * ∫ x in (0 : ℝ)..1, density x * cos ((n : ℝ) * x) := by
  let f : ℝ → ℝ := fun x => cos ((n : ℝ) * sin x)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hsymm : (∫ x in π / 2..π, f x) = ∫ x in (0 : ℝ)..(π / 2), f x := by
    calc
      (∫ x in π / 2..π, f x) = ∫ x in π / 2..π, f (π - x) := by
        apply intervalIntegral.integral_congr
        intro x _
        simp [f, sin_pi_sub]
      _ = ∫ x in (0 : ℝ)..(π / 2), f x := by
        rw [intervalIntegral.integral_comp_sub_left, sub_self, show π - π / 2 = π / 2 by ring]
  unfold J0
  change (1 / π) * (∫ x in (0 : ℝ)..π, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ (π / 2)) (hc.intervalIntegrable _ _), hsymm]
  change (1 / π) * ((∫ x in (0 : ℝ)..(π / 2), cos ((n : ℝ) * sin x)) +
    (∫ x in (0 : ℝ)..(π / 2), cos ((n : ℝ) * sin x))) = _
  rw [sin_substitution (fun x => cos ((n : ℝ) * x))]
  ring

private noncomputable def cosSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, cos ((n : ℝ) * x)

private lemma continuous_cosSum (N : ℕ) : Continuous (cosSum N) := by
  unfold cosSum
  fun_prop

private lemma cosSum_identity (N : ℕ) (x : ℝ) :
    2 * sin (x / 2) * (cosSum N x - 1 / 2) = sin (((N : ℝ) - 1 / 2) * x) := by
  induction N with
  | zero =>
    simp only [cosSum, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_sub]
    rw [neg_mul, sin_neg, show (1 / 2 : ℝ) * x = x / 2 by ring]
    ring
  | succ N ih =>
    rw [show cosSum (N + 1) x = cosSum N x + cos ((N : ℝ) * x) from Finset.sum_range_succ ..,
      Nat.cast_succ, show ((N : ℝ) + 1 - 1 / 2) * x = (N : ℝ) * x + x / 2 by ring]
    rw [show 2 * sin (x / 2) * (cosSum N x + cos ((N : ℝ) * x) - 1 / 2) =
      2 * sin (x / 2) * (cosSum N x - 1 / 2) +
      2 * sin (x / 2) * cos ((N : ℝ) * x) by ring, ih,
      show ((N : ℝ) - 1 / 2) * x = (N : ℝ) * x - x / 2 by ring, sin_sub, sin_add]
    ring

private lemma cos_integral (n : ℕ) (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..π, cos ((n : ℝ) * x)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_left cos hn', integral_cos]
  simp [sin_nat_mul_pi]

private lemma cosSum_integral (N : ℕ) (hN : 1 ≤ N) :
    (∫ x in (0 : ℝ)..π, cosSum N x) = π := by
  unfold cosSum
  rw [intervalIntegral.integral_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    exact cos_integral n hn
  · exact fun h => (h (Finset.mem_range.mpr hN)).elim
  · intro n _
    apply Continuous.intervalIntegrable
    fun_prop

private noncomputable def correction (x : ℝ) : ℝ :=
  density x * (x / ((1 + √(1 - x ^ 2)) * sinc (x / 2)))

private lemma sin_half_pos {x : ℝ} (hx : 0 < x) (hπ : x ≤ π) : 0 < sin (x / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])

private lemma correction_integrable : IntervalIntegrable correction volume 0 1 := by
  apply density_integrable.mul_continuousOn
  rw [uIcc_of_le zero_le_one]
  refine (continuous_id.continuousOn).div ?_ ?_
  · fun_prop
  · intro x hx
    apply mul_ne_zero (by positivity)
    rcases hx.1.eq_or_lt with h | h
    · simp [← h]
    · rw [sinc_of_ne_zero (by positivity)]
      exact div_ne_zero (sin_half_pos h (by linarith [hx.2, pi_gt_three])).ne' (by positivity)

private lemma correction_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    correction x = (density x - 1) / (2 * sin (x / 2)) := by
  have h0 : 0 < x := hx.1
  have h1 : x < 1 := hx.2
  have hr : 0 < 1 - x ^ 2 := by nlinarith
  have hs : 0 < √(1 - x ^ 2) := sqrt_pos.2 hr
  have hsq : (√(1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := sq_sqrt hr.le
  have hsin := sin_half_pos h0 (by linarith [pi_gt_three])
  rw [correction, sinc_of_ne_zero (by positivity), density]
  field_simp
  nlinarith

private noncomputable def tailWeight (x : ℝ) : ℝ :=
  (2 * sin (x / 2))⁻¹

private lemma tailWeight_integrable : IntervalIntegrable tailWeight volume 1 π := by
  have hπ : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hπ]
  unfold tailWeight
  exact (by fun_prop : ContinuousOn (fun x : ℝ => 2 * sin (x / 2)) (Icc 1 π)).inv₀
    (fun x hx => (mul_pos two_pos (sin_half_pos (by linarith [hx.1]) hx.2)).ne')

private lemma oscillatory_integral_tendsto_zero {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun w : ℝ => ∫ x in a..b, g x * sin (w * x)) atTop (𝓝 0) := by
  let G := (Ioc a b).indicator g
  let F : ℝ → ℂ := fun x => (G x : ℂ)
  have hF : Integrable F := (hg.1.integrable_indicator measurableSet_Ioc).ofReal
  have ht : Tendsto (fun w : ℝ => -w / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const two_pi_pos).mono_right atBot_le_cocompact
  have h := (Complex.continuous_im.tendsto 0).comp
    ((Real.tendsto_integral_exp_smul_cocompact F).comp ht)
  rw [Complex.zero_im] at h
  refine h.congr fun w => ?_
  simp only [Function.comp_apply]
  have hi : Integrable (fun x : ℝ => 𝐞 (-(x * (-w / (2 * π)))) • F x) := by
    simpa [Real.inner_apply, mul_comm] using
      (Real.fourierIntegral_convergent_iff (-w / (2 * π))).2 hF
  have him := integral_im hi
  simp only [RCLike.im_to_complex] at him
  rw [← him, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.im_mul_ofReal,
    Complex.exp_ofReal_mul_I_im, show 2 * π * -(x * (-w / (2 * π))) = w * x by
      field_simp]
  by_cases hx : x ∈ Ioc a b <;> simp [G, hx, mul_comm]

private noncomputable def oscillation (N : ℕ) (x : ℝ) : ℝ :=
  sin (((N : ℝ) - 1 / 2) * x)

private lemma continuous_oscillation (N : ℕ) : Continuous (oscillation N) := by
  unfold oscillation
  fun_prop

private lemma cosSum_sub_half (N : ℕ) {x : ℝ} (hx : 0 < x) (hπ : x ≤ π) :
    cosSum N x - 1 / 2 = oscillation N x / (2 * sin (x / 2)) := by
  apply (eq_div_iff (mul_pos two_pos (sin_half_pos hx hπ)).ne').2
  rw [mul_comm]
  exact cosSum_identity N x

private lemma partial_sum_integral (N : ℕ) :
    (∑ n ∈ Finset.range N, J0 (n : ℝ)) =
      (2 / π) * ∫ x in (0 : ℝ)..1, density x * cosSum N x := by
  simp only [j0_density, ← Finset.mul_sum]
  rw [← intervalIntegral.integral_finsetSum]
  · congr 1
    apply intervalIntegral.integral_congr
    intro x _
    exact (Finset.mul_sum ..).symm
  · intro n _
    exact density_integrable.mul_continuousOn (by fun_prop)

private lemma partial_sum_decomposition (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range N, J0 (n : ℝ)) =
      3 / 2 + (2 / π) * ((∫ x in (0 : ℝ)..1, correction x * oscillation N x) -
        ∫ x in (1 : ℝ)..π, tailWeight x * oscillation N x) := by
  have hπ : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
  have hconst : ∀ a b : ℝ, IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable
  have hdelta : IntervalIntegrable (fun x => density x - 1) volume 0 1 :=
    density_integrable.sub (hconst _ _)
  have hcos := (continuous_cosSum N).intervalIntegrable (μ := volume)
  have hosc := continuous_oscillation N
  have hleft :
      (∫ x in (0 : ℝ)..1, density x * cosSum N x) - (∫ x in (0 : ℝ)..1, cosSum N x) =
        (π / 2 - 1) * (1 / 2) + ∫ x in (0 : ℝ)..1, correction x * oscillation N x := by
    rw [← intervalIntegral.integral_sub
      (density_integrable.mul_continuousOn (continuous_cosSum N).continuousOn) (hcos _ _)]
    calc
      _ = ∫ x in (0 : ℝ)..1, (density x - 1) * (1 / 2) + correction x * oscillation N x := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro x hx
        have h := cosSum_sub_half N hx.1 (hx.2.le.trans hπ)
        dsimp only
        rw [correction_eq hx, ← div_mul_comm, ← h]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hdelta.mul_const _)
          (correction_integrable.mul_continuousOn hosc.continuousOn),
          intervalIntegral.integral_mul_const,
          intervalIntegral.integral_sub density_integrable (hconst _ _), density_mass]
        simp
  have hright :
      (∫ x in (1 : ℝ)..π, cosSum N x) =
        (π - 1) * (1 / 2) + ∫ x in (1 : ℝ)..π, tailWeight x * oscillation N x := by
    calc
      _ = ∫ x in (1 : ℝ)..π, 1 / 2 + tailWeight x * oscillation N x := by
        apply intervalIntegral.integral_congr_Ioo_of_le hπ
        intro x hx
        have h := cosSum_sub_half N (by linarith [hx.1]) hx.2.le
        dsimp only
        rw [tailWeight, ← div_eq_inv_mul, ← h]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          (tailWeight_integrable.mul_continuousOn hosc.continuousOn)]
        simp [smul_eq_mul]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hcos 0 1) (hcos 1 π)
  rw [cosSum_integral N hN] at hadd
  rw [partial_sum_integral]
  have heq :
      (∫ x in (0 : ℝ)..1, density x * cosSum N x) =
        3 * π / 4 + ((∫ x in (0 : ℝ)..1, correction x * oscillation N x) -
          ∫ x in (1 : ℝ)..π, tailWeight x * oscillation N x) := by
    linarith
  rw [heq]
  field_simp [pi_ne_zero]
  ring

theorem tendsto_partial_sums :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, J0 (n : ℝ)) atTop (𝓝 (3 / 2)) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) - 1 / 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_natCast_atTop_atTop
  have h1 := (oscillatory_integral_tendsto_zero zero_le_one correction_integrable).comp ht
  have h2 := (oscillatory_integral_tendsto_zero (by linarith [pi_gt_three])
    tailWeight_integrable).comp ht
  have h := (tendsto_const_nhds (x := (3 / 2 : ℝ))).add ((h1.sub h2).const_mul (2 / π))
  simp only [sub_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (partial_sum_decomposition N hN).symm

end OMA.P_mo_351975

theorem OMA.solution : type_of% @OMA.S_mo_351975.main :=
  ⟨3 / 2, OMA.P_mo_351975.tendsto_partial_sums⟩
