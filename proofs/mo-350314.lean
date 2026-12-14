import OMAStatements.S_mo_350314

/-!
# Proof of mo-350314 (Approximate multivariate Gaussian integration by parts)

We expand around `0 : Vector n`. Letting `r z := f z - f 0 - fderiv ℝ f 0 z`, the bound
`∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M` gives `‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ M * ‖z‖` and
`|r z| ≤ M * ‖z‖ ^ 2` by the mean value inequality on `closedBall 0 ‖z‖`.

Using `∫ ω, Z ω ∂μ = 0` and commuting `fderiv ℝ f 0` with the Bochner integral of
`(Z ω i) • Z ω`, the target difference splits into `∫ ω, Z ω i * r (Z ω) ∂μ` and
`- ∫ ω, (fderiv ℝ f (Z ω) - fderiv ℝ f 0) (∫ s, (Z s i) • Z s ∂μ) ∂μ`, each bounded by
`M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ` (using the elementary moment inequality
`(∫ ‖Z‖) * (∫ ‖Z‖ ^ 2) ≤ ∫ ‖Z‖ ^ 3` on a probability space).
-/

namespace OMA.P_mo_350314

open MeasureTheory

private theorem moment_one_two_le_three
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → ℝ} (ha0 : ∀ ω, 0 ≤ a ω)
    (ha1 : Integrable a μ)
    (ha2 : Integrable (fun ω => a ω ^ 2) μ)
    (ha3 : Integrable (fun ω => a ω ^ 3) μ) :
    (∫ ω, a ω ∂μ) * (∫ ω, a ω ^ 2 ∂μ) ≤ ∫ ω, a ω ^ 3 ∂μ := by
  set A : ℝ := ∫ ω, a ω ∂μ
  set B : ℝ := ∫ ω, a ω ^ 2 ∂μ
  set C : ℝ := ∫ ω, a ω ^ 3 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg ha0
  have hB0 : 0 ≤ B := integral_nonneg (fun ω => sq_nonneg (a ω))
  have hC0 : 0 ≤ C := integral_nonneg (fun ω => pow_nonneg (ha0 ω) 3)
  have hAB : A ^ 2 ≤ B := by
    have h_int : Integrable (fun ω => a ω ^ 2 - 2 * A * a ω + A ^ 2) μ :=
      (ha2.sub (ha1.const_mul (2 * A))).add (integrable_const (A ^ 2))
    have h_nonneg : 0 ≤ ∫ ω, (a ω ^ 2 - 2 * A * a ω + A ^ 2) ∂μ := by
      refine integral_nonneg (fun ω => ?_)
      have heq : a ω ^ 2 - 2 * A * a ω + A ^ 2 = (a ω - A) ^ 2 := by ring
      rw [heq]
      exact sq_nonneg _
    have h_eval : (∫ ω, (a ω ^ 2 - 2 * A * a ω + A ^ 2) ∂μ) = B - A ^ 2 := by
      have h1 := integral_add (ha2.sub (ha1.const_mul (2 * A))) (integrable_const (A ^ 2))
      have h2 := integral_sub ha2 (ha1.const_mul (2 * A))
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
      rw [h1, h2, integral_const_mul]
      simp only [A, B, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul]
      ring
    linarith
  rcases eq_or_lt_of_le hA0 with hA_zero | hA_pos
  · rw [← hA_zero, zero_mul]
    exact hC0
  · have hB2 : B ^ 2 ≤ A * C := by
      set c : ℝ := B / A
      have h_int : Integrable (fun ω => a ω ^ 3 - 2 * c * a ω ^ 2 + c ^ 2 * a ω) μ :=
        (ha3.sub (ha2.const_mul (2 * c))).add (ha1.const_mul (c ^ 2))
      have h_nonneg : 0 ≤ ∫ ω, (a ω ^ 3 - 2 * c * a ω ^ 2 + c ^ 2 * a ω) ∂μ := by
        refine integral_nonneg (fun ω => ?_)
        have heq : a ω ^ 3 - 2 * c * a ω ^ 2 + c ^ 2 * a ω = a ω * (a ω - c) ^ 2 := by ring
        rw [heq]
        exact mul_nonneg (ha0 ω) (sq_nonneg _)
      have h_eval :
          (∫ ω, (a ω ^ 3 - 2 * c * a ω ^ 2 + c ^ 2 * a ω) ∂μ) =
            C - 2 * c * B + c ^ 2 * A := by
        have h1 := integral_add (ha3.sub (ha2.const_mul (2 * c))) (ha1.const_mul (c ^ 2))
        have h2 := integral_sub ha3 (ha2.const_mul (2 * c))
        dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
        rw [h1, h2, integral_const_mul, integral_const_mul]
      have hquad : 0 ≤ C - 2 * c * B + c ^ 2 * A := h_eval ▸ h_nonneg
      have hsub : C - 2 * c * B + c ^ 2 * A = C - B ^ 2 / A := by
        dsimp [c]
        field_simp
        ring
      rw [hsub, sub_nonneg, div_le_iff₀ hA_pos] at hquad
      linarith
    have h_sq : (A * B) ^ 2 ≤ (A * B) * C := by
      calc
        (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
        _ ≤ B * (A * C) := mul_le_mul hAB hB2 (sq_nonneg B) hB0
        _ = (A * B) * C := by ring
    rcases eq_or_lt_of_le (mul_nonneg hA0 hB0) with h0 | hpos
    · rw [← h0]
      exact hC0
    · exact le_of_mul_le_mul_left (by simpa [sq] using h_sq) hpos

theorem main_proof : type_of% @OMA.S_mo_350314.main := by
  intro n Ω _ μ _ Z f M hZ hmean hcont2 hhess i
  have hM : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hhess 0)
  have hf1 : Differentiable ℝ f := hcont2.differentiable (by simp)
  have hdf_c1 : ContDiff ℝ 1 (fderiv ℝ f) := hcont2.fderiv_right (m := 1) (by norm_num)
  have hdf1 : Differentiable ℝ (fderiv ℝ f) := hdf_c1.differentiable (by norm_num)
  have hdf_bound : ∀ z : OMA.S_mo_350314.Vector n,
      ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ M * ‖z‖ := by
    intro z
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hdf1 x) (fun x _ => hhess x) convex_univ (Set.mem_univ 0) (Set.mem_univ z)
    simpa [sub_zero] using h
  let r : OMA.S_mo_350314.Vector n → ℝ := fun z => f z - f 0 - fderiv ℝ f 0 z
  have hr_fderiv : ∀ x : OMA.S_mo_350314.Vector n,
      fderiv ℝ r x = fderiv ℝ f x - fderiv ℝ f 0 := by
    intro x
    have h1 : HasFDerivAt (fun z => f z - f 0) (fderiv ℝ f x) x :=
      (hf1 x).hasFDerivAt.sub_const (f 0)
    have h2 : HasFDerivAt (fun z => fderiv ℝ f 0 z) (fderiv ℝ f 0) x :=
      (fderiv ℝ f 0).hasFDerivAt
    exact (h1.sub h2).fderiv
  have hr_diff : Differentiable ℝ r := fun x =>
    ((hf1 x).sub_const (f 0)).sub ((fderiv ℝ f 0).differentiableAt)
  have hr_bound : ∀ z : OMA.S_mo_350314.Vector n, |r z| ≤ M * ‖z‖ ^ 2 := by
    intro z
    have hmem0 : (0 : OMA.S_mo_350314.Vector n) ∈ Metric.closedBall (0 : OMA.S_mo_350314.Vector n) ‖z‖ :=
      Metric.mem_closedBall_self (norm_nonneg z)
    have hmemz : z ∈ Metric.closedBall (0 : OMA.S_mo_350314.Vector n) ‖z‖ := by
      simp [Metric.mem_closedBall, dist_zero_right]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hr_diff x)
      (fun x hx => by
        rw [hr_fderiv x]
        have hxnorm : ‖x‖ ≤ ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        exact (hdf_bound x).trans (mul_le_mul_of_nonneg_left hxnorm hM))
      (convex_closedBall 0 ‖z‖) hmem0 hmemz
    have hr0 : r 0 = 0 := by simp [r]
    rw [hr0, sub_zero, sub_zero] at h
    simpa [Real.norm_eq_abs, sq, mul_assoc] using h
  have hf_bound : ∀ z : OMA.S_mo_350314.Vector n,
      |f z| ≤ |f 0| + ‖fderiv ℝ f 0‖ * ‖z‖ + M * ‖z‖ ^ 2 := by
    intro z
    have hde : f z = r z + f 0 + fderiv ℝ f 0 z := by
      dsimp [r]
      ring
    calc
      |f z| = |r z + f 0 + fderiv ℝ f 0 z| := by rw [hde]
      _ ≤ |r z + f 0| + |fderiv ℝ f 0 z| := abs_add_le _ _
      _ ≤ |r z| + |f 0| + |fderiv ℝ f 0 z| := by linarith [abs_add_le (r z) (f 0)]
      _ ≤ M * ‖z‖ ^ 2 + |f 0| + ‖fderiv ℝ f 0‖ * ‖z‖ := by
          gcongr
          · exact hr_bound z
          · exact (fderiv ℝ f 0).le_opNorm z
      _ = |f 0| + ‖fderiv ℝ f 0‖ * ‖z‖ + M * ‖z‖ ^ 2 := by ring
  have hZ1 : MemLp Z 1 μ := hZ.mono_exponent (by norm_num)
  have hZ2 : MemLp Z 2 μ := hZ.mono_exponent (by norm_num)
  have hZ_int : Integrable Z μ := memLp_one_iff_integrable.mp hZ1
  have hn1 : Integrable (fun ω => ‖Z ω‖) μ := hZ_int.norm
  have hn2 : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := hZ2.integrable_norm_pow (by norm_num)
  have hn3 : Integrable (fun ω => ‖Z ω‖ ^ 3) μ := hZ.integrable_norm_pow (by norm_num)
  have hZ_meas : AEStronglyMeasurable Z μ := hZ.aestronglyMeasurable
  let proj : OMA.S_mo_350314.Vector n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hZi_le : ∀ ω, |Z ω i| ≤ ‖Z ω‖ := fun ω => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) i
  have hZi_int : Integrable (fun ω => Z ω i) μ := proj.integrable_comp hZ_int
  have hZi_mean : (∫ ω, Z ω i ∂μ) = 0 := by
    have hcomm := proj.integral_comp_comm hZ_int
    change (∫ ω, Z ω i ∂μ) = proj (∫ ω, Z ω ∂μ) at hcomm
    rw [hcomm, hmean, map_zero]
  have h_cov_int : Integrable (fun ω => (Z ω i) • Z ω) μ := by
    refine Integrable.mono' hn2
      ((proj.continuous.smul continuous_id).comp_aestronglyMeasurable hZ_meas) ?_
    filter_upwards with ω
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |Z ω i| * ‖Z ω‖ ≤ ‖Z ω‖ * ‖Z ω‖ :=
        mul_le_mul_of_nonneg_right (hZi_le ω) (norm_nonneg _)
      _ = ‖Z ω‖ ^ 2 := (sq _).symm
  set v : OMA.S_mo_350314.Vector n := ∫ s, (Z s i) • Z s ∂μ
  have h_L0_int : Integrable (fun ω => Z ω i * fderiv ℝ f 0 (Z ω)) μ := by
    have hcomp : Integrable (fun ω => fderiv ℝ f 0 ((Z ω i) • Z ω)) μ :=
      (fderiv ℝ f 0).integrable_comp h_cov_int
    simpa [map_smul, smul_eq_mul] using hcomp
  have h_L0_val : (∫ ω, Z ω i * fderiv ℝ f 0 (Z ω) ∂μ) = fderiv ℝ f 0 v := by
    have hcomm := (fderiv ℝ f 0).integral_comp_comm h_cov_int
    simpa [map_smul, smul_eq_mul, v] using hcomm
  have h_f0_int : Integrable (fun ω => Z ω i * f 0) μ := hZi_int.mul_const (f 0)
  have h_f0_val : (∫ ω, Z ω i * f 0 ∂μ) = 0 := by
    rw [integral_mul_const, hZi_mean, zero_mul]
  have h_LHS_int : Integrable (fun ω => Z ω i * f (Z ω)) μ := by
    refine Integrable.mono'
      (((hn1.const_mul |f 0|).add (hn2.const_mul ‖fderiv ℝ f 0‖)).add (hn3.const_mul M))
      ((proj.continuous.mul hcont2.continuous).comp_aestronglyMeasurable hZ_meas) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |Z ω i| * |f (Z ω)|
          ≤ ‖Z ω‖ * (|f 0| + ‖fderiv ℝ f 0‖ * ‖Z ω‖ + M * ‖Z ω‖ ^ 2) :=
            mul_le_mul (hZi_le ω) (hf_bound (Z ω)) (abs_nonneg _) (norm_nonneg _)
      _ = |f 0| * ‖Z ω‖ + ‖fderiv ℝ f 0‖ * ‖Z ω‖ ^ 2 + M * ‖Z ω‖ ^ 3 := by ring
  have h_r_int : Integrable (fun ω => Z ω i * r (Z ω)) μ := by
    have heq : (fun ω => Z ω i * r (Z ω)) =
        (fun ω => Z ω i * f (Z ω) - Z ω i * f 0 - Z ω i * fderiv ℝ f 0 (Z ω)) := by
      ext ω
      dsimp [r]
      ring
    rw [heq]
    exact (h_LHS_int.sub h_f0_int).sub h_L0_int
  have h_LHS_eq :
      (∫ ω, Z ω i * f (Z ω) ∂μ) - fderiv ℝ f 0 v = ∫ ω, Z ω i * r (Z ω) ∂μ := by
    calc
      (∫ ω, Z ω i * f (Z ω) ∂μ) - fderiv ℝ f 0 v
          = (∫ ω, Z ω i * f (Z ω) ∂μ) - (∫ ω, Z ω i * f 0 ∂μ) -
              (∫ ω, Z ω i * fderiv ℝ f 0 (Z ω) ∂μ) := by
            rw [h_f0_val, h_L0_val, sub_zero]
      _ = ∫ ω, (Z ω i * f (Z ω) - Z ω i * f 0) ∂μ -
              (∫ ω, Z ω i * fderiv ℝ f 0 (Z ω) ∂μ) := by
            rw [← integral_sub h_LHS_int h_f0_int]
      _ = ∫ ω, (Z ω i * f (Z ω) - Z ω i * f 0 - Z ω i * fderiv ℝ f 0 (Z ω)) ∂μ := by
            have hsub := integral_sub (h_LHS_int.sub h_f0_int) h_L0_int
            dsimp only [Pi.sub_apply] at hsub
            rw [← hsub]
      _ = ∫ ω, Z ω i * r (Z ω) ∂μ := by
            refine integral_congr_ae (ae_of_all μ (fun ω => ?_))
            dsimp [r]
            ring
  have h_LHS_bound :
      |(∫ ω, Z ω i * f (Z ω) ∂μ) - fderiv ℝ f 0 v| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    rw [h_LHS_eq]
    calc
      |∫ ω, Z ω i * r (Z ω) ∂μ|
          ≤ ∫ ω, |Z ω i * r (Z ω)| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => Z ω i * r (Z ω))
      _ ≤ ∫ ω, M * ‖Z ω‖ ^ 3 ∂μ := by
            refine integral_mono h_r_int.norm (hn3.const_mul M) (fun ω => ?_)
            rw [abs_mul]
            calc
              |Z ω i| * |r (Z ω)| ≤ ‖Z ω‖ * (M * ‖Z ω‖ ^ 2) :=
                mul_le_mul (hZi_le ω) (hr_bound (Z ω)) (abs_nonneg _) (norm_nonneg _)
              _ = M * ‖Z ω‖ ^ 3 := by ring
      _ = M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := integral_const_mul M _
  have h_RHS_int : Integrable (fun ω => fderiv ℝ f (Z ω) v) μ := by
    refine Integrable.mono'
      ((integrable_const (‖fderiv ℝ f 0‖ * ‖v‖)).add ((hn1.const_mul M).const_mul ‖v‖))
      ((hdf_c1.continuous.clm_apply continuous_const).comp_aestronglyMeasurable hZ_meas) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    calc
      |fderiv ℝ f (Z ω) v|
          ≤ ‖fderiv ℝ f (Z ω)‖ * ‖v‖ := (fderiv ℝ f (Z ω)).le_opNorm v
      _ ≤ (‖fderiv ℝ f 0‖ + M * ‖Z ω‖) * ‖v‖ := by
          gcongr
          calc
            ‖fderiv ℝ f (Z ω)‖ = ‖fderiv ℝ f 0 + (fderiv ℝ f (Z ω) - fderiv ℝ f 0)‖ := by
              rw [add_sub_cancel]
            _ ≤ ‖fderiv ℝ f 0‖ + ‖fderiv ℝ f (Z ω) - fderiv ℝ f 0‖ := norm_add_le _ _
            _ ≤ ‖fderiv ℝ f 0‖ + M * ‖Z ω‖ := by linarith [hdf_bound (Z ω)]
      _ = ‖fderiv ℝ f 0‖ * ‖v‖ + ‖v‖ * (M * ‖Z ω‖) := by ring
  have h_v_norm : ‖v‖ ≤ ∫ s, ‖Z s‖ ^ 2 ∂μ := by
    calc
      ‖v‖ ≤ ∫ s, ‖(Z s i) • Z s‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, ‖Z s‖ ^ 2 ∂μ := by
          refine integral_mono h_cov_int.norm hn2 (fun s => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          calc
            |Z s i| * ‖Z s‖ ≤ ‖Z s‖ * ‖Z s‖ :=
              mul_le_mul_of_nonneg_right (hZi_le s) (norm_nonneg _)
            _ = ‖Z s‖ ^ 2 := (sq _).symm
  have h_RHS_eq :
      (∫ ω, fderiv ℝ f (Z ω) v ∂μ) - fderiv ℝ f 0 v =
        ∫ ω, (fderiv ℝ f (Z ω) - fderiv ℝ f 0) v ∂μ := by
    have hconst : (∫ _ : Ω, fderiv ℝ f 0 v ∂μ) = fderiv ℝ f 0 v := by
      simp [integral_const, measureReal_def]
    rw [← hconst, ← integral_sub h_RHS_int (integrable_const _)]
    refine integral_congr_ae (ae_of_all μ (fun ω => ?_))
    simp
  have h_RHS_bound :
      |(∫ ω, fderiv ℝ f (Z ω) v ∂μ) - fderiv ℝ f 0 v| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    rw [h_RHS_eq]
    have hdiff_int : Integrable (fun ω => (fderiv ℝ f (Z ω) - fderiv ℝ f 0) v) μ := by
      have heq : (fun ω => (fderiv ℝ f (Z ω) - fderiv ℝ f 0) v) =
          (fun ω => fderiv ℝ f (Z ω) v - fderiv ℝ f 0 v) := by
        ext ω
        simp
      rw [heq]
      exact h_RHS_int.sub (integrable_const _)
    calc
      |∫ ω, (fderiv ℝ f (Z ω) - fderiv ℝ f 0) v ∂μ|
          ≤ ∫ ω, |(fderiv ℝ f (Z ω) - fderiv ℝ f 0) v| ∂μ := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω => (fderiv ℝ f (Z ω) - fderiv ℝ f 0) v)
      _ ≤ ∫ ω, M * ‖v‖ * ‖Z ω‖ ∂μ := by
            refine integral_mono hdiff_int.norm (hn1.const_mul (M * ‖v‖)) (fun ω => ?_)
            calc
              |(fderiv ℝ f (Z ω) - fderiv ℝ f 0) v|
                  ≤ ‖fderiv ℝ f (Z ω) - fderiv ℝ f 0‖ * ‖v‖ :=
                    (fderiv ℝ f (Z ω) - fderiv ℝ f 0).le_opNorm v
              _ ≤ (M * ‖Z ω‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hdf_bound (Z ω)) (norm_nonneg _)
              _ = M * ‖v‖ * ‖Z ω‖ := by ring
      _ = M * ‖v‖ * ∫ ω, ‖Z ω‖ ∂μ := by
            simpa [mul_assoc] using integral_const_mul (M * ‖v‖) (fun ω => ‖Z ω‖)
      _ ≤ M * (∫ s, ‖Z s‖ ^ 2 ∂μ) * ∫ ω, ‖Z ω‖ ∂μ := by
            gcongr
      _ = M * ((∫ ω, ‖Z ω‖ ∂μ) * (∫ s, ‖Z s‖ ^ 2 ∂μ)) := by ring
      _ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
            gcongr
            exact moment_one_two_le_three (fun ω => norm_nonneg _) hn1 hn2 hn3
  calc
    |(∫ ω, Z ω i * f (Z ω) ∂μ) - (∫ ω, fderiv ℝ f (Z ω) v ∂μ)|
        = |((∫ ω, Z ω i * f (Z ω) ∂μ) - fderiv ℝ f 0 v) -
            ((∫ ω, fderiv ℝ f (Z ω) v ∂μ) - fderiv ℝ f 0 v)| := by ring_nf
    _ ≤ |(∫ ω, Z ω i * f (Z ω) ∂μ) - fderiv ℝ f 0 v| +
          |(∫ ω, fderiv ℝ f (Z ω) v ∂μ) - fderiv ℝ f 0 v| := abs_sub _ _
    _ ≤ M * (∫ ω, ‖Z ω‖ ^ 3 ∂μ) + M * (∫ ω, ‖Z ω‖ ^ 3 ∂μ) :=
          add_le_add h_LHS_bound h_RHS_bound
    _ = 2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by ring

end OMA.P_mo_350314

theorem OMA.solution : type_of% @OMA.S_mo_350314.main :=
  OMA.P_mo_350314.main_proof
