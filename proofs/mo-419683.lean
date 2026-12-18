import OMAStatements.S_mo_419683

open OMA.S_mo_419683 MeasureTheory

namespace OMA.P_mo_419683

noncomputable def bump1 : ContDiffBump (0 : E 1) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

lemma isBump_bump1 : IsBump (bump1 : E 1 → ℝ) := by
  refine ⟨bump1.contDiff, fun ξ => ⟨bump1.nonneg, bump1.le_one⟩, ?_, ?_⟩
  · intro ξ hξ
    apply bump1.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right, bump1] using hξ
  · rw [bump1.tsupport_eq]
    intro ξ hξ
    simp only [Metric.mem_closedBall, dist_zero_right, bump1] at hξ
    simp only [Metric.mem_ball, dist_zero_right]
    linarith

noncomputable def e1 : ℝ ≃ᵐ E 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma e1_apply (x : ℝ) : e1 x = WithLp.toLp 2 (fun _ : Fin 1 => x) := rfl

lemma e1_measurePreserving : MeasurePreserving e1 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm

lemma e1_norm (x : ℝ) : ‖e1 x‖ = |x| := by
  rw [e1_apply, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma e1_inner (x : ℝ) : inner ℝ (e1 1) (e1 x) = x := by
  simp [e1_apply, PiLp.inner_apply]

lemma e1_smul (r x : ℝ) : r • e1 x = e1 (r * x) := by
  ext i
  simp [e1_apply]

noncomputable def etaR (x : ℝ) : ℝ := bump1 (e1 x)

lemma e1_contDiff : ContDiff ℝ (⊤ : ℕ∞) (e1 : ℝ → E 1) := by
  let L : ℝ →L[ℝ] E 1 :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
  have hL : (e1 : ℝ → E 1) = L := by
    ext x i
    rfl
  rw [hL]
  exact L.contDiff

lemma etaR_contDiff : ContDiff ℝ (⊤ : ℕ∞) etaR :=
  bump1.contDiff.comp e1_contDiff

lemma etaR_nonneg (x : ℝ) : 0 ≤ etaR x := bump1.nonneg

lemma etaR_le_one (x : ℝ) : etaR x ≤ 1 := bump1.le_one

lemma etaR_eq_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : etaR x = 1 := by
  apply bump1.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, dist_zero_right, e1_norm, bump1] using hx

lemma etaR_eq_zero_of_le_abs {x : ℝ} (hx : 3 / 2 ≤ |x|) : etaR x = 0 := by
  apply bump1.zero_of_le_dist
  simpa [dist_zero_right, e1_norm, bump1] using hx

lemma deriv_etaR_eq_zero_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : deriv etaR x = 0 := by
  have heq : Set.EqOn (deriv etaR) (fun _ => (0 : ℝ)) (Set.Ioo (-1 : ℝ) 1) := by
    intro y hy
    have hev : etaR =ᶠ[nhds y] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact etaR_eq_one_of_abs_le_one (abs_le.2 ⟨hz.1.le, hz.2.le⟩)
    rw [hev.deriv_eq, deriv_const]
  have hclo : Set.EqOn (deriv etaR) (fun _ => (0 : ℝ)) (closure (Set.Ioo (-1 : ℝ) 1)) :=
    heq.closure (etaR_contDiff.continuous_deriv (by simp)) continuous_const
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hclo
  exact hclo (abs_le.1 hx)

lemma exists_bound_deriv_etaR : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |deriv etaR x| ≤ K := by
  have hcont : Continuous (deriv etaR) := etaR_contDiff.continuous_deriv (by simp)
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num)) hcont.abs.continuousOn
  refine ⟨|deriv etaR x₀|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : |x| ≤ 2
  · exact hx₀ (abs_le.1 hx)
  · push_neg at hx
    have hev : etaR =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds (show (3 / 2 : ℝ) < |x| by linarith)]
        with y hy
      exact etaR_eq_zero_of_le_abs hy.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact abs_nonneg _

lemma continuousOn_sin_div_sqrt : ContinuousOn (fun t : ℝ => Real.sin t / Real.sqrt t) (Set.Ici 0) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    rw [ContinuousWithinAt, Real.sin_zero, zero_div]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy hy' => ?_⟩
    simp only [Set.mem_Ici] at hy
    rw [Real.dist_eq, sub_zero] at hy' ⊢
    by_cases hy0 : y = 0
    · simp [hy0, hε]
    · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have h1 : |Real.sin y / Real.sqrt y| ≤ Real.sqrt y := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hy_pos)]
        have hsin : |Real.sin y| ≤ y := by
          simpa [abs_of_pos hy_pos] using Real.abs_sin_le_abs (x := y)
        calc |Real.sin y| / Real.sqrt y ≤ y / Real.sqrt y :=
              div_le_div_of_nonneg_right hsin (Real.sqrt_nonneg y)
          _ = Real.sqrt y := by
              rw [div_eq_iff (Real.sqrt_pos.2 hy_pos).ne', Real.mul_self_sqrt hy]
      have h2 : Real.sqrt y < ε := by
        have hy_lt : y < ε ^ 2 := by simpa [abs_of_pos hy_pos] using hy'
        calc Real.sqrt y < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt hy hy_lt
          _ = ε := Real.sqrt_sq hε.le
      exact lt_of_le_of_lt h1 h2
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    exact (Real.continuous_sin.continuousAt.div
      (Real.continuous_sqrt.continuousAt) (Real.sqrt_pos.2 ht_pos).ne').continuousWithinAt

lemma intervalIntegral_sin_sq_eq (M : ℝ) (hM : 0 ≤ M) :
    2 * ∫ y in (0 : ℝ)..M, Real.sin (y ^ 2) = ∫ t in (0 : ℝ)..(M ^ 2), Real.sin t / Real.sqrt t := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := M) (f := fun y : ℝ => y ^ 2) (f' := fun y : ℝ => 2 * y)
    (g := fun t : ℝ => Real.sin t / Real.sqrt t)
    (continuous_pow 2).continuousOn
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (fun x hx => by
      rw [min_eq_left hM] at hx
      linarith [hx.1])
  simp only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0)] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hM] at hy
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    dsimp only
    rw [Real.sqrt_sq hy.1]
    field_simp [hy_pos.ne']

lemma sin_div_sqrt_pair_eq (j : ℕ) :
    ∫ t in (2 * (j : ℝ) * Real.pi)..(2 * ((j + 1 : ℕ) : ℝ) * Real.pi),
      Real.sin t / Real.sqrt t =
    ∫ u in (0 : ℝ)..Real.pi,
      Real.sin u * (1 / Real.sqrt (u + 2 * (j : ℝ) * Real.pi) -
        1 / Real.sqrt (u + (2 * (j : ℝ) + 1) * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj : (0 : ℝ) ≤ 2 * (j : ℝ) * Real.pi := by positivity
  have hmid : 2 * ((j + 1 : ℕ) : ℝ) * Real.pi = (2 * (j : ℝ) + 1) * Real.pi + Real.pi := by
    push_cast; ring
  have h1 : IntervalIntegrable (fun t => Real.sin t / Real.sqrt t) volume
      (2 * (j : ℝ) * Real.pi) ((2 * (j : ℝ) + 1) * Real.pi) :=
    (continuousOn_sin_div_sqrt.mono (by
      rw [Set.uIcc_of_le (by linarith)]
      intro t ht; exact le_trans hj ht.1)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => Real.sin t / Real.sqrt t) volume
      ((2 * (j : ℝ) + 1) * Real.pi) (2 * ((j + 1 : ℕ) : ℝ) * Real.pi) :=
    (continuousOn_sin_div_sqrt.mono (by
      rw [Set.uIcc_of_le (by rw [hmid]; linarith)]
      intro t ht; exact le_trans (by linarith) ht.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have ha : ∫ t in (2 * (j : ℝ) * Real.pi)..((2 * (j : ℝ) + 1) * Real.pi),
      Real.sin t / Real.sqrt t =
      ∫ u in (0 : ℝ)..Real.pi, Real.sin u / Real.sqrt (u + 2 * (j : ℝ) * Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t => Real.sin t / Real.sqrt t) (2 * (j : ℝ) * Real.pi) (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + 2 * (j : ℝ) * Real.pi = (2 * (j : ℝ) + 1) * Real.pi by ring] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro u _
    have hsin : Real.sin (u + 2 * (j : ℝ) * Real.pi) = Real.sin u := by
      have : u + 2 * (j : ℝ) * Real.pi = u + (j : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.sin_add_nat_mul_two_pi]
    dsimp only
    rw [hsin]
  have hb : ∫ t in ((2 * (j : ℝ) + 1) * Real.pi)..(2 * ((j + 1 : ℕ) : ℝ) * Real.pi),
      Real.sin t / Real.sqrt t =
      -∫ u in (0 : ℝ)..Real.pi, Real.sin u / Real.sqrt (u + (2 * (j : ℝ) + 1) * Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t => Real.sin t / Real.sqrt t) ((2 * (j : ℝ) + 1) * Real.pi) (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + (2 * (j : ℝ) + 1) * Real.pi = 2 * ((j + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    have hsin : Real.sin (u + (2 * (j : ℝ) + 1) * Real.pi) = -Real.sin u := by
      have : u + (2 * (j : ℝ) + 1) * Real.pi = (u + Real.pi) + (j : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
    dsimp only
    rw [hsin, neg_div]
  rw [ha, hb, ← sub_eq_add_neg]
  have hintA : IntervalIntegrable (fun u => Real.sin u / Real.sqrt (u + 2 * (j : ℝ) * Real.pi))
      volume 0 Real.pi := by
    have hcontA : ContinuousOn
        (fun u => Real.sin (u + 2 * (j : ℝ) * Real.pi) / Real.sqrt (u + 2 * (j : ℝ) * Real.pi))
        (Set.uIcc 0 Real.pi) :=
      continuousOn_sin_div_sqrt.comp (continuous_id.add continuous_const).continuousOn (by
        rw [Set.uIcc_of_le hpi.le]
        intro u hu
        exact show 0 ≤ u + 2 * (j : ℝ) * Real.pi by linarith [hu.1])
    have heqA : (fun u => Real.sin u / Real.sqrt (u + 2 * (j : ℝ) * Real.pi)) =
        (fun u => Real.sin (u + 2 * (j : ℝ) * Real.pi) / Real.sqrt (u + 2 * (j : ℝ) * Real.pi)) := by
      ext u
      have : u + 2 * (j : ℝ) * Real.pi = u + (j : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.sin_add_nat_mul_two_pi]
    rw [heqA]
    exact hcontA.intervalIntegrable
  have hintB : IntervalIntegrable (fun u => Real.sin u / Real.sqrt (u + (2 * (j : ℝ) + 1) * Real.pi))
      volume 0 Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpi.le]
    intro u hu
    exact (Real.continuous_sin.continuousAt.div
      ((Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousAt)
      (Real.sqrt_pos.2 (show 0 < u + (2 * (j : ℝ) + 1) * Real.pi by linarith [hu.1])).ne').continuousWithinAt
  rw [← intervalIntegral.integral_sub hintA hintB]
  apply intervalIntegral.integral_congr
  intro u _
  ring

lemma inv_sqrt_sub_ge {u : ℝ} (hu0 : 0 < u) (hupi : u ≤ Real.pi) :
    1 / Real.sqrt Real.pi - 1 / Real.sqrt (2 * Real.pi) ≤
      1 / Real.sqrt u - 1 / Real.sqrt (u + Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hsup : 0 < Real.sqrt (u + Real.pi) := Real.sqrt_pos.2 (by linarith)
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
  have hs2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by linarith)
  have h1 : 1 / Real.sqrt u - 1 / Real.sqrt (u + Real.pi) =
      Real.pi / (Real.sqrt u * Real.sqrt (u + Real.pi) * (Real.sqrt (u + Real.pi) + Real.sqrt u)) := by
    have hdiff : Real.sqrt (u + Real.pi) - Real.sqrt u =
        Real.pi / (Real.sqrt (u + Real.pi) + Real.sqrt u) := by
      rw [eq_div_iff (by positivity)]
      have := mul_self_sub_mul_self (Real.sqrt (u + Real.pi)) (Real.sqrt u)
      nlinarith [Real.mul_self_sqrt (show 0 ≤ u + Real.pi by linarith), Real.mul_self_sqrt hu0.le]
    calc 1 / Real.sqrt u - 1 / Real.sqrt (u + Real.pi)
        = (Real.sqrt (u + Real.pi) - Real.sqrt u) / (Real.sqrt u * Real.sqrt (u + Real.pi)) := by
          field_simp
      _ = Real.pi / (Real.sqrt u * Real.sqrt (u + Real.pi) * (Real.sqrt (u + Real.pi) + Real.sqrt u)) := by
          rw [hdiff, div_div, mul_comm (Real.sqrt (u + Real.pi) + Real.sqrt u)]
  have h2 : 1 / Real.sqrt Real.pi - 1 / Real.sqrt (2 * Real.pi) =
      Real.pi / (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) + Real.sqrt Real.pi)) := by
    have hdiff : Real.sqrt (2 * Real.pi) - Real.sqrt Real.pi =
        Real.pi / (Real.sqrt (2 * Real.pi) + Real.sqrt Real.pi) := by
      rw [eq_div_iff (by positivity)]
      nlinarith [Real.mul_self_sqrt (show 0 ≤ 2 * Real.pi by linarith), Real.mul_self_sqrt hpi.le]
    calc 1 / Real.sqrt Real.pi - 1 / Real.sqrt (2 * Real.pi)
        = (Real.sqrt (2 * Real.pi) - Real.sqrt Real.pi) / (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi)) := by
          field_simp
      _ = Real.pi / (Real.sqrt Real.pi * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) + Real.sqrt Real.pi)) := by
          rw [hdiff, div_div, mul_comm (Real.sqrt (2 * Real.pi) + Real.sqrt Real.pi)]
  rw [h1, h2]
  apply div_le_div_of_nonneg_left hpi.le (by positivity)
  have ha : Real.sqrt u ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt hupi
  have hb : Real.sqrt (u + Real.pi) ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith)
  have hc : Real.sqrt u * Real.sqrt (u + Real.pi) ≤ Real.sqrt Real.pi * Real.sqrt (2 * Real.pi) :=
    mul_le_mul ha hb hsup.le hspi.le
  exact mul_le_mul hc (add_le_add hb ha) (by positivity) (by positivity)

lemma two_mul_inv_sqrt_pi_sub_ge :
    (1 / 4 : ℝ) ≤ 2 * (1 / Real.sqrt Real.pi - 1 / Real.sqrt (2 * Real.pi)) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hspi : Real.sqrt Real.pi < 2 := by
    calc Real.sqrt Real.pi < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [show (7 / 5 : ℝ) = Real.sqrt ((7 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hmul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hmul]
  have hfact : 2 * (1 / Real.sqrt Real.pi - 1 / (Real.sqrt 2 * Real.sqrt Real.pi)) =
      (2 / Real.sqrt Real.pi) * (1 - 1 / Real.sqrt 2) := by
    field_simp
  rw [hfact]
  have h1 : (1 : ℝ) ≤ 2 / Real.sqrt Real.pi := by
    rw [le_div_iff₀ hspi_pos]; linarith
  have h2 : (2 / 7 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 ≤ 5 / 7 := by
      rw [div_le_div_iff₀ hs2_pos (by norm_num)]; linarith
    linarith
  nlinarith

lemma fresnel_lower (k : ℕ) (hk : 1 ≤ k) :
    (1 / 4 : ℝ) ≤ ‖∫ y in (-Real.sqrt (2 * (k : ℝ) * Real.pi))..(Real.sqrt (2 * (k : ℝ) * Real.pi)),
      Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))‖ := by
  set M : ℝ := Real.sqrt (2 * (k : ℝ) * Real.pi)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 2 * (k : ℝ) * Real.pi := Real.sq_sqrt (by positivity)
  have him : -(∫ y in (-M)..M, Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))).im =
      ∫ y in (-M)..M, Real.sin (y ^ 2) := by
    have hcont : Continuous (fun y : ℝ => Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))) := by
      fun_prop
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm
      (a := -M) (b := M) (hcont.intervalIntegrable (μ := volume) _ _)
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y _
    have hexp : Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) =
        Complex.exp (((-(y ^ 2) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    dsimp only
    rw [hexp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
  have hle_norm : ∫ y in (-M)..M, Real.sin (y ^ 2) ≤
      ‖∫ y in (-M)..M, Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))‖ := by
    rw [← him]
    calc -(∫ y in (-M)..M, Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))).im
        ≤ |(∫ y in (-M)..M, Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))).im| := neg_le_abs _
      _ ≤ ‖∫ y in (-M)..M, Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))‖ :=
          Complex.abs_im_le_norm _
  refine le_trans ?_ hle_norm
  have heven : ∫ y in (-M)..M, Real.sin (y ^ 2) = 2 * ∫ y in (0 : ℝ)..M, Real.sin (y ^ 2) := by
    have hcont : Continuous (fun y : ℝ => Real.sin (y ^ 2)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg : ∫ y in (-M)..(0 : ℝ), Real.sin (y ^ 2) = ∫ y in (0 : ℝ)..M, Real.sin (y ^ 2) := by
      have := intervalIntegral.integral_comp_neg (f := fun y : ℝ => Real.sin (y ^ 2)) (a := -M) (b := 0)
      simp only [neg_zero, neg_neg, neg_sq] at this
      exact this
    linarith
  rw [heven, intervalIntegral_sin_sq_eq M hM, hM2]
  have hsum : ∫ t in (0 : ℝ)..(2 * (k : ℝ) * Real.pi), Real.sin t / Real.sqrt t =
      ∑ j ∈ Finset.range k, ∫ t in (2 * (j : ℝ) * Real.pi)..(2 * ((j + 1 : ℕ) : ℝ) * Real.pi),
        Real.sin t / Real.sqrt t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j : ℕ => 2 * (j : ℝ) * Real.pi)
      (f := fun t => Real.sin t / Real.sqrt t) (n := k) (fun j _ => by
        refine (continuousOn_sin_div_sqrt.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by push_cast; nlinarith [Real.pi_pos])]
        intro t ht
        exact le_trans (by positivity) ht.1)
    simpa using this.symm
  rw [hsum]
  have hterm_nonneg : ∀ j ∈ Finset.range k,
      0 ≤ ∫ t in (2 * (j : ℝ) * Real.pi)..(2 * ((j + 1 : ℕ) : ℝ) * Real.pi),
        Real.sin t / Real.sqrt t := by
    intro j _
    rw [sin_div_sqrt_pair_eq]
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc hu
      have hdiff : 0 ≤ 1 / Real.sqrt (u + 2 * (j : ℝ) * Real.pi) -
          1 / Real.sqrt (u + (2 * (j : ℝ) + 1) * Real.pi) := by
        rw [sub_nonneg]
        apply one_div_le_one_div_of_le
        · exact Real.sqrt_pos.2 (by
            have : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
            have : (0 : ℝ) ≤ 2 * (j : ℝ) * Real.pi := by positivity
            linarith)
        · exact Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
      exact mul_nonneg hsin hdiff
  have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.2 (by omega)
  have hle_sum : ∫ t in (2 * ((0 : ℕ) : ℝ) * Real.pi)..(2 * (((0 : ℕ) + 1 : ℕ) : ℝ) * Real.pi),
      Real.sin t / Real.sqrt t ≤
      ∑ j ∈ Finset.range k, ∫ t in (2 * (j : ℝ) * Real.pi)..(2 * ((j + 1 : ℕ) : ℝ) * Real.pi),
        Real.sin t / Real.sqrt t :=
    Finset.single_le_sum hterm_nonneg h0_mem
  refine le_trans ?_ hle_sum
  rw [sin_div_sqrt_pair_eq 0]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, one_mul]
  have hconst_int : ∫ u in (0 : ℝ)..Real.pi,
      Real.sin u * (1 / Real.sqrt Real.pi - 1 / Real.sqrt (2 * Real.pi)) =
      2 * (1 / Real.sqrt Real.pi - 1 / Real.sqrt (2 * Real.pi)) := by
    rw [intervalIntegral.integral_mul_const, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  refine le_trans two_mul_inv_sqrt_pi_sub_ge ?_
  rw [← hconst_int]
  have hint_lhs : IntervalIntegrable (fun u => Real.sin u * (1 / Real.sqrt Real.pi - 1 / Real.sqrt (2 * Real.pi)))
      volume 0 Real.pi := by
    exact (Real.continuous_sin.mul continuous_const).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun u => Real.sin u * (1 / Real.sqrt u - 1 / Real.sqrt (u + Real.pi)))
      volume 0 Real.pi := by
    have h1 : IntervalIntegrable (fun u => Real.sin u / Real.sqrt u) volume 0 Real.pi :=
      (continuousOn_sin_div_sqrt.mono (by rw [Set.uIcc_of_le Real.pi_pos.le]; intro u hu; exact hu.1)).intervalIntegrable
    have h2 : IntervalIntegrable (fun u => Real.sin u / Real.sqrt (u + Real.pi)) volume 0 Real.pi := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le Real.pi_pos.le]
      intro u hu
      exact (Real.continuous_sin.continuousAt.div
        ((Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousAt)
        (Real.sqrt_pos.2 (show 0 < u + Real.pi by linarith [hu.1, Real.pi_pos])).ne').continuousWithinAt
    refine (h1.sub h2).congr fun u _ => ?_
    ring
  apply intervalIntegral.integral_mono_on Real.pi_pos.le hint_lhs hint_rhs
  intro u hu
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    exact mul_le_mul_of_nonneg_left (inv_sqrt_sub_ge hu_pos hu.2)
      (Real.sin_nonneg_of_mem_Icc hu)

noncomputable def h (x : ℝ) : ℝ := (1 + x ^ 2) ^ (-(1 / 8 : ℝ))

lemma h_pos (x : ℝ) : 0 < h x := Real.rpow_pos_of_pos (by positivity) _

lemma h_le_one (x : ℝ) : h x ≤ 1 := by
  unfold h
  rw [Real.rpow_neg (by positivity)]
  have h1 : (1 : ℝ) ≤ (1 + x ^ 2) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by nlinarith) (by norm_num)
  exact inv_le_one_of_one_le₀ h1

lemma h_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : h y ≤ h x := by
  unfold h
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)

lemma h_hasDerivAt (x : ℝ) :
    HasDerivAt h (-(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ))) x := by
  have h0 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (0 + ((2 : ℕ) : ℝ) * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    rw [show (0 : ℝ) + ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x by norm_num] at h0
    exact h0
  have h2 := h1.rpow_const (p := -(1 / 8 : ℝ)) (Or.inl (by positivity))
  have hexp : -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) := by norm_num
  rw [hexp] at h2
  have hval : 2 * x * -(1 / 8 : ℝ) * (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) =
      -(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) := by ring
  rw [hval] at h2
  exact h2

lemma h_contDiff : Continuous h :=
  continuous_iff_continuousAt.2 fun x => (h_hasDerivAt x).continuousAt

lemma h_half_le (x₀ : ℝ) : h (x₀ / 2) ≤ 2 * h x₀ := by
  unfold h
  have hpos1 : 0 < 1 + (x₀ / 2) ^ 2 := by positivity
  have hpos2 : 0 < 1 + x₀ ^ 2 := by positivity
  have hbase : (1 + x₀ ^ 2) / 4 ≤ 1 + (x₀ / 2) ^ 2 := by nlinarith
  have h1 : (1 + (x₀ / 2) ^ 2) ^ (-(1 / 8 : ℝ)) ≤ ((1 + x₀ ^ 2) / 4) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.rpow_neg hpos1.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
  have h2 : ((1 + x₀ ^ 2) / 4) ^ (-(1 / 8 : ℝ)) =
      (4 : ℝ) ^ (1 / 8 : ℝ) * (1 + x₀ ^ 2) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.div_rpow hpos2.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul, mul_comm]
  have h4 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
    calc (4 : ℝ) ^ (1 / 8 : ℝ) ≤ ((2 : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
          apply Real.rpow_le_rpow (by norm_num) _ (by norm_num)
          norm_num
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
  calc (1 + (x₀ / 2) ^ 2) ^ (-(1 / 8 : ℝ))
      ≤ (4 : ℝ) ^ (1 / 8 : ℝ) * (1 + x₀ ^ 2) ^ (-(1 / 8 : ℝ)) := by rwa [← h2]
    _ ≤ 2 * (1 + x₀ ^ 2) ^ (-(1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hpos2.le _)

lemma h_abs_deriv_le {x x₀ : ℝ} (hx₀ : 0 < x₀) (hx : x₀ / 2 ≤ x) :
    |deriv h x| ≤ (1 / x₀) * h x₀ := by
  rw [(h_hasDerivAt x).deriv]
  have hx_pos : 0 < x := by linarith
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos hx_pos, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have hsplit : (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) = (1 + x ^ 2) ^ (-1 : ℝ) * h x := by
    unfold h
    rw [← Real.rpow_add hpos]
    congr 1; norm_num
  rw [hsplit, Real.rpow_neg_one]
  have hfrac : x * (1 + x ^ 2)⁻¹ ≤ 2 / x₀ := by
    have h1 : x * (1 + x ^ 2)⁻¹ ≤ x⁻¹ := by
      rw [mul_inv_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hx_pos]
      nlinarith
    have h2 : x⁻¹ ≤ (x₀ / 2)⁻¹ := inv_anti₀ (by linarith) hx
    have h3 : (x₀ / 2)⁻¹ = 2 / x₀ := by field_simp
    linarith
  have hh : h x ≤ 2 * h x₀ := le_trans (h_anti (by linarith) hx) (h_half_le x₀)
  calc (1 / 4 : ℝ) * x * ((1 + x ^ 2)⁻¹ * h x)
      = (1 / 4 : ℝ) * (x * (1 + x ^ 2)⁻¹) * h x := by ring
    _ ≤ (1 / 4 : ℝ) * (2 / x₀) * (2 * h x₀) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hfrac (by norm_num)
        · exact hh
        · exact (h_pos x).le
        · positivity
    _ = (1 / x₀) * h x₀ := by ring

lemma h_abs_sub_le {x x₀ L : ℝ} (hx₀ : 0 < x₀) (hL : L ≤ x₀ / 2)
    (hx1 : x₀ - L ≤ x) (hx2 : x ≤ x₀ + L) :
    |h x - h x₀| ≤ (L / x₀) * h x₀ := by
  have hlip : ∀ t ∈ Set.Icc (x₀ - L) (x₀ + L), ‖deriv h t‖ ≤ (1 / x₀) * h x₀ := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact h_abs_deriv_le hx₀ (by linarith [ht.1])
  have hdiff : ∀ t ∈ Set.Icc (x₀ - L) (x₀ + L), DifferentiableAt ℝ h t :=
    fun t _ => (h_hasDerivAt t).differentiableAt
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hlip
    (convex_Icc (x₀ - L) (x₀ + L))
    (show x₀ ∈ Set.Icc (x₀ - L) (x₀ + L) by constructor <;> linarith)
    (show x ∈ Set.Icc (x₀ - L) (x₀ + L) by exact ⟨hx1, hx2⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdist : |x - x₀| ≤ L := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc |h x - h x₀| ≤ (1 / x₀) * h x₀ * |x - x₀| := hmvt
    _ ≤ (1 / x₀) * h x₀ * L := mul_le_mul_of_nonneg_left hdist (mul_nonneg (by positivity) (h_pos x₀).le)
    _ = (L / x₀) * h x₀ := by ring

lemma h_lower_x0 {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    (1 / 2 : ℝ) * w ^ (1 / 4 : ℝ) ≤ h (Real.pi / w) := by
  unfold h
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi1 : 1 ≤ Real.pi / w := by
    rw [le_div_iff₀ hw]
    linarith [Real.two_le_pi]
  have hbase : 1 + (Real.pi / w) ^ 2 ≤ 32 / w ^ 2 := by
    have hsq : (Real.pi / w) ^ 2 ≤ 16 / w ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (sq_nonneg w)
    have h1 : (1 : ℝ) ≤ 16 / w ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hw)]
      nlinarith
    have hsum : 16 / w ^ 2 + 16 / w ^ 2 = 32 / w ^ 2 := by ring
    linarith
  have h1 : (32 / w ^ 2) ^ (-(1 / 8 : ℝ)) ≤ (1 + (Real.pi / w) ^ 2) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
  have h2 : (32 / w ^ 2) ^ (-(1 / 8 : ℝ)) = (32 : ℝ) ^ (-(1 / 8 : ℝ)) * w ^ (1 / 4 : ℝ) := by
    rw [Real.div_rpow (by norm_num) (sq_nonneg w), div_eq_mul_inv,
        ← Real.rpow_neg (sq_nonneg w), neg_neg]
    congr 1
    rw [show w ^ 2 = w ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hw.le]
    norm_num
  have h32 : (1 / 2 : ℝ) ≤ (32 : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), one_div]
    apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
    calc (32 : ℝ) ^ (1 / 8 : ℝ) ≤ ((2 : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
          apply Real.rpow_le_rpow (by norm_num) _ (by norm_num)
          norm_num
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
  calc (1 / 2 : ℝ) * w ^ (1 / 4 : ℝ)
      ≤ (32 : ℝ) ^ (-(1 / 8 : ℝ)) * w ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hw.le _)
    _ = (32 / w ^ 2) ^ (-(1 / 8 : ℝ)) := h2.symm
    _ ≤ (1 + (Real.pi / w) ^ 2) ^ (-(1 / 8 : ℝ)) := h1

lemma norm_exp_neg_I_mul_real (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  have : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 400000 in
lemma ibp_tail_bound {N w x₀ a b : ℝ} (hN : 0 < N) (hw : 0 < w) (hab : a ≤ b)
    (hne : ∀ x ∈ Set.Icc a b, x - x₀ ≠ 0) :
    let f : ℝ → ℝ := fun x => etaR (N⁻¹ * x) * h x
    let g : ℝ → ℂ := fun x => Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) * (f x : ℂ)
    ‖∫ x in a..b, g x‖ ≤
      f b / (2 * w * |b - x₀|) + f a / (2 * w * |a - x₀|) +
      (1 / (2 * w)) * (∫ x in a..b, |deriv f x| / |x - x₀|) +
      (1 / (2 * w)) * (∫ x in a..b, f x / (x - x₀) ^ 2) := by
  intro f g
  have hf_diff : ∀ x : ℝ, HasDerivAt f (deriv f x) x := by
    intro x
    have h1 : DifferentiableAt ℝ (fun t : ℝ => etaR (N⁻¹ * t)) x :=
      ((etaR_contDiff.differentiable (by simp)).differentiableAt).comp x
        ((differentiableAt_const _).mul differentiableAt_id)
    have h2 : DifferentiableAt ℝ h x := (h_hasDerivAt x).differentiableAt
    exact (h1.mul h2).hasDerivAt
  have hf_cont : Continuous f :=
    (etaR_contDiff.continuous.comp (continuous_const.mul continuous_id)).mul h_contDiff
  have hdf_cont : Continuous (deriv f) := by
    have h1 : deriv f = fun x =>
        (deriv etaR (N⁻¹ * x) * N⁻¹) * h x + etaR (N⁻¹ * x) * (-(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ))) := by
      ext x
      have hd1 : HasDerivAt (fun t : ℝ => etaR (N⁻¹ * t)) (deriv etaR (N⁻¹ * x) * N⁻¹) x := by
        have hcomp := ((etaR_contDiff.differentiable (by simp)).differentiableAt (x := N⁻¹ * x)).hasDerivAt.comp x
          (by simpa using (hasDerivAt_id x).const_mul N⁻¹)
        exact hcomp
      exact (hd1.mul (h_hasDerivAt x)).deriv
    rw [h1]
    have hde : Continuous (deriv etaR) := etaR_contDiff.continuous_deriv (by simp)
    have hpow : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(9 / 8 : ℝ))) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    exact (((hde.comp (continuous_const.mul continuous_id)).mul continuous_const).mul h_contDiff).add
      ((etaR_contDiff.continuous.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.mul continuous_id).mul hpow))
  let c : ℂ := -2 * Complex.I * (w : ℂ)
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero,
      Complex.ofReal_eq_zero, hw.ne', or_self, not_false_eq_true]
  have hc_norm : ‖c‖ = 2 * w := by
    simp only [c, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
  let u : ℝ → ℂ := fun x => (f x : ℂ) / (c * ((x - x₀ : ℝ) : ℂ))
  let u' : ℝ → ℂ := fun x =>
    (((deriv f x : ℝ) : ℂ) / ((x - x₀ : ℝ) : ℂ) - (f x : ℂ) / (((x - x₀ : ℝ) : ℂ) ^ 2)) / c
  let v : ℝ → ℂ := fun x => Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ))
  let v' : ℝ → ℂ := fun x => (c * ((x - x₀ : ℝ) : ℂ)) * v x
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hne_x : x - x₀ ≠ 0 := hne x hx
    have hne_xc : ((x - x₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hne_x
    have hfc : HasDerivAt (fun t : ℝ => (f t : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
      (hf_diff x).ofReal_comp
    have hlin : HasDerivAt (fun t : ℝ => ((t - x₀ : ℝ) : ℂ)) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).ofReal_comp
    have hden : HasDerivAt (fun t : ℝ => c * ((t - x₀ : ℝ) : ℂ)) c x := by
      simpa using hlin.const_mul c
    have hdiv : HasDerivAt u
        ((((deriv f x : ℝ) : ℂ) * (c * ((x - x₀ : ℝ) : ℂ)) - (f x : ℂ) * c) /
          (c * ((x - x₀ : ℝ) : ℂ)) ^ 2) x :=
      hfc.div hden (mul_ne_zero hc_ne hne_xc)
    have hval : (((deriv f x : ℝ) : ℂ) * (c * ((x - x₀ : ℝ) : ℂ)) - (f x : ℂ) * c) /
        (c * ((x - x₀ : ℝ) : ℂ)) ^ 2 = u' x := by
      simp only [u']
      field_simp [hc_ne, hne_xc]
    rwa [hval] at hdiv
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x := by
    intro x _
    have h0 : HasDerivAt (fun t : ℝ => (t - x₀) ^ 2) (((2 : ℕ) : ℝ) * (x - x₀) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const x₀).pow 2
    have h1 : HasDerivAt (fun t : ℝ => (t - x₀) ^ 2) (2 * (x - x₀)) x := by
      rw [show ((2 : ℕ) : ℝ) * (x - x₀) ^ (2 - 1) * 1 = 2 * (x - x₀) by norm_num] at h0
      exact h0
    have h2 : HasDerivAt (fun t : ℝ => w * (t - x₀) ^ 2) (w * (2 * (x - x₀))) x :=
      h1.const_mul w
    have hq : HasDerivAt (fun t : ℝ => w * (t - x₀) ^ 2) (2 * w * (x - x₀)) x := by
      rw [show w * (2 * (x - x₀)) = 2 * w * (x - x₀) by ring] at h2
      exact h2
    have hqc : HasDerivAt (fun t : ℝ => -Complex.I * ((w * (t - x₀) ^ 2 : ℝ) : ℂ))
        (-Complex.I * ((2 * w * (x - x₀) : ℝ) : ℂ)) x :=
      hq.ofReal_comp.const_mul (-Complex.I)
    have hexp := hqc.cexp
    convert hexp using 1
    simp only [v', v, c]
    push_cast; ring
  have hu'_cont : ContinuousOn u' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    have hne_xc : ((x - x₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hne x hx)
    have h1 : ContinuousAt (fun t : ℝ => ((deriv f t : ℝ) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp hdf_cont.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (f t : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp hf_cont.continuousAt
    have h3 : ContinuousAt (fun t : ℝ => ((t - x₀ : ℝ) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (continuous_id.sub continuous_const).continuousAt
    exact (((h1.div h3 hne_xc).sub (h2.div (h3.pow 2) (pow_ne_zero 2 hne_xc))).div_const c).continuousWithinAt
  have hv'_cont : Continuous v' := by
    have h1 : Continuous (fun t : ℝ => ((t - x₀ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
    have h2 : Continuous v := by fun_prop
    exact (continuous_const.mul h1).mul h2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    hu'_cont.intervalIntegrable (hv'_cont.intervalIntegrable _ _)
  have hgx : ∫ x in a..b, g x = ∫ x in a..b, u x * v' x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hne_xc : ((x - x₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hne x hx)
    simp only [g, u, v', v]
    field_simp [hc_ne, hne_xc]
  rw [hgx, hibp]
  have hfn : ∀ x, 0 ≤ f x := fun x => mul_nonneg (etaR_nonneg _) (h_pos x).le
  have hub : ‖u b * v b‖ = f b / (2 * w * |b - x₀|) := by
    simp only [u, v, norm_mul, norm_div, norm_exp_neg_I_mul_real, mul_one, hc_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfn b)]
  have hua : ‖u a * v a‖ = f a / (2 * w * |a - x₀|) := by
    simp only [u, v, norm_mul, norm_div, norm_exp_neg_I_mul_real, mul_one, hc_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfn a)]
  have hnorm_tri : ‖u b * v b - u a * v a - ∫ x in a..b, u' x * v x‖ ≤
      ‖u b * v b‖ + ‖u a * v a‖ + ‖∫ x in a..b, u' x * v x‖ := by
    linarith [norm_sub_le (u b * v b - u a * v a) (∫ x in a..b, u' x * v x),
              norm_sub_le (u b * v b) (u a * v a)]
  have hint_bound : ‖∫ x in a..b, u' x * v x‖ ≤
      (1 / (2 * w)) * (∫ x in a..b, |deriv f x| / |x - x₀|) +
      (1 / (2 * w)) * (∫ x in a..b, f x / (x - x₀) ^ 2) := by
    have hcont1 : ContinuousOn (fun x => |deriv f x| / |x - x₀|) (Set.Icc a b) := by
      intro x hx
      exact (hdf_cont.abs.continuousAt.div
        ((continuous_id.sub continuous_const).abs.continuousAt)
        (abs_ne_zero.2 (hne x hx))).continuousWithinAt
    have hcont2 : ContinuousOn (fun x => f x / (x - x₀) ^ 2) (Set.Icc a b) := by
      intro x hx
      exact (hf_cont.continuousAt.div
        (((continuous_id.sub continuous_const).pow 2).continuousAt)
        (pow_ne_zero 2 (hne x hx))).continuousWithinAt
    have hi1 : IntervalIntegrable (fun x => |deriv f x| / |x - x₀|) volume a b := by
      rw [← Set.uIcc_of_le hab] at hcont1
      exact hcont1.intervalIntegrable
    have hi2 : IntervalIntegrable (fun x => f x / (x - x₀) ^ 2) volume a b := by
      rw [← Set.uIcc_of_le hab] at hcont2
      exact hcont2.intervalIntegrable
    have hle : ‖∫ x in a..b, u' x * v x‖ ≤
        ∫ x in a..b, (1 / (2 * w)) * (|deriv f x| / |x - x₀| + f x / (x - x₀) ^ 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ ((hi1.add hi2).const_mul _)
      refine Filter.Eventually.of_forall fun x hx => ?_
      have hx' : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
      simp only [u', v, norm_mul, norm_div, norm_exp_neg_I_mul_real, mul_one, hc_norm]
      rw [div_eq_mul_inv, mul_comm, one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ‖((deriv f x : ℝ) : ℂ) / ((x - x₀ : ℝ) : ℂ) - (f x : ℂ) / ((x - x₀ : ℝ) : ℂ) ^ 2‖
          ≤ ‖((deriv f x : ℝ) : ℂ) / ((x - x₀ : ℝ) : ℂ)‖ + ‖(f x : ℂ) / ((x - x₀ : ℝ) : ℂ) ^ 2‖ :=
            norm_sub_le _ _
        _ = |deriv f x| / |x - x₀| + f x / (x - x₀) ^ 2 := by
            rw [norm_div, norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hfn x), sq_abs]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, mul_add] at hle
    exact hle
  linarith [hnorm_tri, hub, hua, hint_bound]

lemma integral_inv_sq_sub (x₀ a b : ℝ) (hab : a ≤ b) (hne : ∀ x ∈ Set.Icc a b, x - x₀ ≠ 0) :
    ∫ x in a..b, 1 / (x - x₀) ^ 2 = 1 / (a - x₀) - 1 / (b - x₀) := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -1 / (t - x₀)) (1 / (x - x₀) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have h1 : HasDerivAt (fun t : ℝ => t - x₀) 1 x := by
      simpa using (hasDerivAt_id x).sub_const x₀
    have h2 := h1.inv (hne x hx)
    have h3 : HasDerivAt (fun t : ℝ => -1 / (t - x₀)) (-1 * (-1 / (x - x₀) ^ 2)) x := by
      simpa [div_eq_mul_inv] using h2.const_mul (-1 : ℝ)
    have hval : -1 * (-1 / (x - x₀) ^ 2) = 1 / (x - x₀) ^ 2 := by ring
    rwa [hval] at h3
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x - x₀) ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    exact (continuousAt_const.div (((continuous_id.sub continuous_const).pow 2).continuousAt)
      (pow_ne_zero 2 (hne x hx))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

lemma integral_abs_deriv_h_le_one_left (a : ℝ) (ha : a ≤ 0) :
    ∫ x in a..(0 : ℝ), |deriv h x| ≤ 1 := by
  have hderiv : ∀ x ∈ Set.uIcc a 0, HasDerivAt h (deriv h x) x :=
    fun x _ => (h_hasDerivAt x).differentiableAt.hasDerivAt
  have hcont : Continuous (deriv h) := by
    have : deriv h = fun x => -(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) := by
      ext x; exact (h_hasDerivAt x).deriv
    rw [this]
    have hpow : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(9 / 8 : ℝ))) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    fun_prop
  have heq : ∫ x in a..(0 : ℝ), |deriv h x| = ∫ x in a..(0 : ℝ), deriv h x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le ha] at hx
    rw [(h_hasDerivAt x).deriv, abs_of_nonneg]
    have hpos : 0 < (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    nlinarith [hx.2]
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h0 : h 0 = 1 := by simp [h]
  linarith [h_pos a]

lemma integral_abs_deriv_h_eq_sub_right {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, |deriv h x| = h a - h b := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt h (deriv h x) x :=
    fun x _ => (h_hasDerivAt x).differentiableAt.hasDerivAt
  have hcont : Continuous (deriv h) := by
    have : deriv h = fun x => -(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) := by
      ext x; exact (h_hasDerivAt x).deriv
    rw [this]
    have hpow : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(9 / 8 : ℝ))) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    fun_prop
  have heq : ∫ x in a..b, |deriv h x| = -∫ x in a..b, deriv h x := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le hab] at hx
    rw [(h_hasDerivAt x).deriv, abs_of_nonpos]
    have hpos : 0 < (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    nlinarith [hx.1]
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  ring

set_option maxHeartbeats 800000 in
lemma main_estimate {K w N : ℝ} (hK : 0 ≤ K) (hK_bound : ∀ y : ℝ, |deriv etaR y| ≤ K)
    (hw : 0 < w) (hw1 : w ≤ 1)
    (hM_small : Real.sqrt (800 * Real.pi) / Real.sqrt w ≤ Real.pi / (2 * w))
    (hN1 : 2 * (Real.pi / w) ≤ N) (hN2 : 2 * K / w ≤ N) :
    (1 / 8 : ℝ) * h (Real.pi / w) / Real.sqrt w - 1602 ≤
      ‖∫ x : ℝ, Complex.exp (-Complex.I * ((w * (x - Real.pi / w) ^ 2 : ℝ) : ℂ)) *
        ((etaR (N⁻¹ * x) * h x : ℝ) : ℂ)‖ := by
  set x₀ : ℝ := Real.pi / w
  set M : ℝ := Real.sqrt (800 * Real.pi)
  set L : ℝ := M / Real.sqrt w
  have hx₀_pos : 0 < x₀ := div_pos Real.pi_pos hw
  have hM_pos : 0 < M := Real.sqrt_pos.2 (by positivity)
  have hM_gt : 40 < M := by
    have : (40 : ℝ) ^ 2 < 800 * Real.pi := by nlinarith [Real.pi_gt_three]
    calc (40 : ℝ) = Real.sqrt (40 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (800 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) this
  have hM2 : M ^ 2 = 800 * Real.pi := Real.sq_sqrt (by positivity)
  have hL_pos : 0 < L := div_pos hM_pos (Real.sqrt_pos.2 hw)
  have hL_half : L ≤ x₀ / 2 := by
    simpa [x₀, M, L, div_div, mul_comm] using hM_small
  have hN_pos : 0 < N := by linarith
  have hwL : w * L = M * Real.sqrt w := by
    simp only [L]
    rw [mul_div_assoc', eq_comm, eq_div_iff (Real.sqrt_pos.2 hw).ne']
    nlinarith [Real.mul_self_sqrt hw.le]
  set f : ℝ → ℝ := fun x => etaR (N⁻¹ * x) * h x
  set g : ℝ → ℂ := fun x => Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) * (f x : ℂ)
  have hf_zero : ∀ x : ℝ, 2 * N ≤ |x| → f x = 0 := by
    intro x hx
    have h1 : 3 / 2 ≤ |N⁻¹ * x| := by
      rw [abs_mul, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div, le_div_iff₀ hN_pos]
      linarith
    simp [f, etaR_eq_zero_of_le_abs h1]
  have hf_cont : Continuous f :=
    (etaR_contDiff.continuous.comp (continuous_const.mul continuous_id)).mul h_contDiff
  have hg_cont : Continuous g := by
    have : Continuous (fun x : ℝ => Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ))) := by
      fun_prop
    exact this.mul (Complex.continuous_ofReal.comp hf_cont)
  have hg_eq_interval : ∫ x : ℝ, g x = ∫ x in (-2 * N)..(2 * N), g x := by
    have hsupp : Function.support g ⊆ Set.Icc (-2 * N) (2 * N) := by
      intro x hx
      by_contra hnot
      have hge : 2 * N ≤ |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      apply hx
      simp [g, hf_zero x hge]
    have hzero : ∀ x, x ∉ Set.Ioc (-2 * N) (2 * N) → g x = 0 := by
      intro x hx
      by_cases h1 : x = -2 * N
      · subst h1
        have hf0 : f (-2 * N) = 0 := hf_zero (-2 * N) (by rw [abs_of_neg (by linarith)]; linarith)
        simp only [g, hf0, Complex.ofReal_zero, mul_zero]
      · have hnot : x ∉ Set.Icc (-2 * N) (2 * N) := fun hc => hx ⟨lt_of_le_of_ne hc.1 (Ne.symm h1), hc.2⟩
        by_contra hne
        exact hnot (hsupp hne)
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [hg_eq_interval]
  have hsplit1 : ∫ x in (-2 * N)..(2 * N), g x =
      (∫ x in (-2 * N)..(x₀ - L), g x) + (∫ x in (x₀ - L)..(x₀ + L), g x) +
      (∫ x in (x₀ + L)..(2 * N), g x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  rw [hsplit1]
  -- Bound center piece [x₀ - L, x₀ + L]
  have hcenter_eq : ∫ x in (x₀ - L)..(x₀ + L), g x =
      (h x₀ : ℂ) * (∫ x in (x₀ - L)..(x₀ + L), Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ))) +
      ∫ x in (x₀ - L)..(x₀ + L),
        Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) * ((h x - h x₀ : ℝ) : ℂ) := by
    have hc1 : Continuous (fun x : ℝ => (h x₀ : ℂ) * Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ))) := by
      fun_prop
    have hc2 : Continuous (fun x : ℝ => Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) * ((h x - h x₀ : ℝ) : ℂ)) := by
      have : Continuous (fun x : ℝ => Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ))) := by fun_prop
      exact this.mul (Complex.continuous_ofReal.comp (h_contDiff.sub continuous_const))
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have heta : etaR (N⁻¹ * x) = 1 := by
      apply etaR_eq_one_of_abs_le_one
      rw [abs_mul, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div, div_le_one hN_pos]
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    simp only [g, f, heta, one_mul]
    push_cast; ring
  have hmain_norm : (1 / 4 : ℝ) * h x₀ / Real.sqrt w ≤
      ‖(h x₀ : ℂ) * ∫ x in (x₀ - L)..(x₀ + L), Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ))‖ := by
    have hsub1 : ∫ x in (x₀ - L)..(x₀ + L), Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) =
        ∫ u in (-L)..L, Complex.exp (-Complex.I * ((w * u ^ 2 : ℝ) : ℂ)) := by
      have := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ => Complex.exp (-Complex.I * ((w * u ^ 2 : ℝ) : ℂ))) x₀ (a := x₀ - L) (b := x₀ + L)
      simpa [sub_sub_cancel_left, add_sub_cancel_left] using this
    have hsub2 : ∫ u in (-L)..L, Complex.exp (-Complex.I * ((w * u ^ 2 : ℝ) : ℂ)) =
        ((Real.sqrt w)⁻¹ : ℝ) • ∫ y in (-M)..M, Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ)) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun y : ℝ => Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))) (a := -L) (b := L)
        (c := Real.sqrt w) (Real.sqrt_pos.2 hw).ne'
      have harg1 : Real.sqrt w * (-L) = -M := by
        simp only [L, mul_neg]; field_simp [(Real.sqrt_pos.2 hw).ne']
      have harg2 : Real.sqrt w * L = M := by
        simp only [L]; field_simp [(Real.sqrt_pos.2 hw).ne']
      rw [harg1, harg2] at hcomp
      rw [← hcomp]
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only
      have : (Real.sqrt w * u) ^ 2 = w * u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hw.le]
      rw [this]
    rw [hsub1, hsub2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_pos x₀),
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hw))]
    have hfres : (1 / 4 : ℝ) ≤ ‖∫ y in (-M)..M, Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))‖ := by
      have h400 : (2 : ℝ) * ((400 : ℕ) : ℝ) * Real.pi = 800 * Real.pi := by norm_num
      have hf0 := fresnel_lower 400 (by norm_num)
      rwa [h400] at hf0
    calc (1 / 4 : ℝ) * h x₀ / Real.sqrt w
        = h x₀ * ((Real.sqrt w)⁻¹ * (1 / 4 : ℝ)) := by ring
      _ ≤ h x₀ * ((Real.sqrt w)⁻¹ * ‖∫ y in (-M)..M, Complex.exp (-Complex.I * ((y ^ 2 : ℝ) : ℂ))‖) := by
          apply mul_le_mul_of_nonneg_left _ (h_pos x₀).le
          exact mul_le_mul_of_nonneg_left hfres (by positivity)
  have hvar_norm :
      ‖∫ x in (x₀ - L)..(x₀ + L),
        Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) * ((h x - h x₀ : ℝ) : ℂ)‖ ≤ 1600 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀ - L) (b := x₀ + L)
      (f := fun x : ℝ => Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) * ((h x - h x₀ : ℝ) : ℂ))
      (C := (L / x₀) * h x₀) (fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        rw [norm_mul, norm_exp_neg_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact h_abs_sub_le hx₀_pos hL_half hx.1.le hx.2)
    rw [abs_of_nonneg (by linarith : 0 ≤ x₀ + L - (x₀ - L))] at hle
    have hval : (L / x₀) * h x₀ * (x₀ + L - (x₀ - L)) = 1600 * h x₀ := by
      have hL2 : L ^ 2 = 800 * Real.pi / w := by
        simp only [L, div_pow, hM2, Real.sq_sqrt hw.le]
      calc (L / x₀) * h x₀ * (x₀ + L - (x₀ - L))
          = (2 * L ^ 2 / x₀) * h x₀ := by ring
        _ = (2 * (800 * Real.pi / w) / (Real.pi / w)) * h x₀ := by rw [hL2]
        _ = 1600 * h x₀ := by field_simp [hw.ne', Real.pi_pos.ne']; ring
    have h1600 : 1600 * h x₀ ≤ 1600 := by nlinarith [h_le_one x₀]
    linarith
  -- Now bound the two tail integrals via IBP
  have hdf_bound : ∀ x : ℝ, |deriv f x| ≤ N⁻¹ * |deriv etaR (N⁻¹ * x)| + |deriv h x| := by
    intro x
    have hd1 : HasDerivAt (fun t : ℝ => etaR (N⁻¹ * t)) (deriv etaR (N⁻¹ * x) * N⁻¹) x :=
      ((etaR_contDiff.differentiable (by simp)).differentiableAt (x := N⁻¹ * x)).hasDerivAt.comp x
        (by simpa using (hasDerivAt_id x).const_mul N⁻¹)
    have hd_f : HasDerivAt f
        (deriv etaR (N⁻¹ * x) * N⁻¹ * h x + etaR (N⁻¹ * x) * (-(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ)))) x :=
      hd1.mul (h_hasDerivAt x)
    rw [hd_f.deriv]
    have hderiv_h : deriv h x = -(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) := (h_hasDerivAt x).deriv
    rw [← hderiv_h]
    calc |deriv etaR (N⁻¹ * x) * N⁻¹ * h x + etaR (N⁻¹ * x) * deriv h x|
        ≤ |deriv etaR (N⁻¹ * x) * N⁻¹ * h x| + |etaR (N⁻¹ * x) * deriv h x| := abs_add_le _ _
      _ = N⁻¹ * |deriv etaR (N⁻¹ * x)| * h x + etaR (N⁻¹ * x) * |deriv h x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hN_pos), abs_of_pos (h_pos x),
              abs_of_nonneg (etaR_nonneg _)]
          ring
      _ ≤ N⁻¹ * |deriv etaR (N⁻¹ * x)| * 1 + 1 * |deriv h x| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (h_le_one x) (by positivity)
          · exact mul_le_mul_of_nonneg_right (etaR_le_one _) (abs_nonneg _)
      _ = N⁻¹ * |deriv etaR (N⁻¹ * x)| + |deriv h x| := by ring
  have hde_cont : Continuous (deriv etaR) := etaR_contDiff.continuous_deriv (by simp)
  have hdh_cont : Continuous (deriv h) := by
    have : deriv h = fun x => -(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ)) := by
      ext x; exact (h_hasDerivAt x).deriv
    rw [this]
    have hpow : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(9 / 8 : ℝ))) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    fun_prop
  have hdf_cont : Continuous (deriv f) := by
    have h1 : deriv f = fun x =>
        (deriv etaR (N⁻¹ * x) * N⁻¹) * h x + etaR (N⁻¹ * x) * (-(1 / 4 : ℝ) * x * (1 + x ^ 2) ^ (-(9 / 8 : ℝ))) := by
      ext x
      have hd1 : HasDerivAt (fun t : ℝ => etaR (N⁻¹ * t)) (deriv etaR (N⁻¹ * x) * N⁻¹) x :=
        ((etaR_contDiff.differentiable (by simp)).differentiableAt (x := N⁻¹ * x)).hasDerivAt.comp x
          (by simpa using (hasDerivAt_id x).const_mul N⁻¹)
      exact (hd1.mul (h_hasDerivAt x)).deriv
    rw [h1]
    have hpow : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(9 / 8 : ℝ))) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    exact (((hde_cont.comp (continuous_const.mul continuous_id)).mul continuous_const).mul h_contDiff).add
      ((etaR_contDiff.continuous.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.mul continuous_id).mul hpow))
  -- Right tail [x₀ + L, 2 * N]
  have hright_tail : ‖∫ x in (x₀ + L)..(2 * N), g x‖ ≤
      (3 / (2 * M)) * h x₀ / Real.sqrt w + K / (w * N) := by
    have hab : x₀ + L ≤ 2 * N := by linarith
    have hne : ∀ x ∈ Set.Icc (x₀ + L) (2 * N), x - x₀ ≠ 0 := fun x hx => by linarith [hx.1]
    have hibp := ibp_tail_bound hN_pos hw hab hne
    have hf2N : f (2 * N) = 0 := hf_zero (2 * N) (by rw [abs_of_pos (by linarith)])
    have hfb : f (x₀ + L) / (2 * w * |x₀ + L - x₀|) ≤ (1 / (2 * M)) * h x₀ / Real.sqrt w := by
      rw [add_sub_cancel_left, abs_of_pos hL_pos]
      have hle1 : f (x₀ + L) ≤ h x₀ := by
        calc f (x₀ + L) = etaR (N⁻¹ * (x₀ + L)) * h (x₀ + L) := rfl
          _ ≤ 1 * h (x₀ + L) := mul_le_mul_of_nonneg_right (etaR_le_one _) (h_pos _).le
          _ = h (x₀ + L) := one_mul _
          _ ≤ h x₀ := h_anti hx₀_pos.le (by linarith)
      calc f (x₀ + L) / (2 * w * L) ≤ h x₀ / (2 * w * L) :=
            div_le_div_of_nonneg_right hle1 (by positivity)
        _ = (1 / (2 * M)) * h x₀ / Real.sqrt w := by
            rw [mul_assoc, hwL]; ring
    have hterm2 : (1 / (2 * w)) * ∫ x in (x₀ + L)..(2 * N), f x / (x - x₀) ^ 2 ≤
        (1 / (2 * M)) * h x₀ / Real.sqrt w := by
      have hi1 : IntervalIntegrable (fun x => f x / (x - x₀) ^ 2) volume (x₀ + L) (2 * N) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact (hf_cont.continuousAt.div (((continuous_id.sub continuous_const).pow 2).continuousAt)
          (pow_ne_zero 2 (hne x hx))).continuousWithinAt
      have hi2 : IntervalIntegrable (fun x => h x₀ * (1 / (x - x₀) ^ 2)) volume (x₀ + L) (2 * N) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact (continuousAt_const.mul (continuousAt_const.div
          (((continuous_id.sub continuous_const).pow 2).continuousAt)
          (pow_ne_zero 2 (hne x hx)))).continuousWithinAt
      have hmono : ∫ x in (x₀ + L)..(2 * N), f x / (x - x₀) ^ 2 ≤
          ∫ x in (x₀ + L)..(2 * N), h x₀ * (1 / (x - x₀) ^ 2) := by
        apply intervalIntegral.integral_mono_on hab hi1 hi2
        intro x hx
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        calc f x ≤ 1 * h x := mul_le_mul_of_nonneg_right (etaR_le_one _) (h_pos x).le
          _ = h x := one_mul _
          _ ≤ h x₀ := h_anti hx₀_pos.le (by linarith [hx.1])
      rw [intervalIntegral.integral_const_mul, integral_inv_sq_sub x₀ (x₀ + L) (2 * N) hab hne] at hmono
      have hinv : 1 / (x₀ + L - x₀) - 1 / (2 * N - x₀) ≤ 1 / L := by
        rw [add_sub_cancel_left]
        have : 0 ≤ 1 / (2 * N - x₀) := div_nonneg (by norm_num) (by linarith)
        linarith
      calc (1 / (2 * w)) * ∫ x in (x₀ + L)..(2 * N), f x / (x - x₀) ^ 2
          ≤ (1 / (2 * w)) * (h x₀ * (1 / L)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact le_trans hmono (mul_le_mul_of_nonneg_left hinv (h_pos x₀).le)
        _ = h x₀ / (2 * (w * L)) := by ring
        _ = (1 / (2 * M)) * h x₀ / Real.sqrt w := by rw [hwL]; ring
    have hterm1 : (1 / (2 * w)) * ∫ x in (x₀ + L)..(2 * N), |deriv f x| / |x - x₀| ≤
        K / (w * N) + (1 / (2 * M)) * h x₀ / Real.sqrt w := by
      have hi_f : IntervalIntegrable (fun x => |deriv f x| / |x - x₀|) volume (x₀ + L) (2 * N) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact (hdf_cont.abs.continuousAt.div
          ((continuous_id.sub continuous_const).abs.continuousAt)
          (abs_ne_zero.2 (hne x hx))).continuousWithinAt
      have hi_eta : IntervalIntegrable (fun x => N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|) volume (x₀ + L) (2 * N) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact ((continuousAt_const.mul (hde_cont.abs.comp (continuous_const.mul continuous_id)).continuousAt).div
          ((continuous_id.sub continuous_const).abs.continuousAt)
          (abs_ne_zero.2 (hne x hx))).continuousWithinAt
      have hi_h : IntervalIntegrable (fun x => |deriv h x| / |x - x₀|) volume (x₀ + L) (2 * N) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact (hdh_cont.abs.continuousAt.div
          ((continuous_id.sub continuous_const).abs.continuousAt)
          (abs_ne_zero.2 (hne x hx))).continuousWithinAt
      have hle_sum : ∫ x in (x₀ + L)..(2 * N), |deriv f x| / |x - x₀| ≤
          (∫ x in (x₀ + L)..(2 * N), N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|) +
          (∫ x in (x₀ + L)..(2 * N), |deriv h x| / |x - x₀|) := by
        rw [← intervalIntegral.integral_add hi_eta hi_h]
        apply intervalIntegral.integral_mono_on hab hi_f (hi_eta.add hi_h)
        intro x _
        rw [← add_div]
        exact div_le_div_of_nonneg_right (hdf_bound x) (abs_nonneg _)
      -- eta' piece on [x₀ + L, 2 * N]: zero on [x₀ + L, N), bounded by 2 * K / N^2 on [N, 2 * N]
      have heta_piece : ∫ x in (x₀ + L)..(2 * N), N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀| ≤ 2 * K / N := by
        have hi_e1 : IntervalIntegrable (fun x => N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|) volume (x₀ + L) N :=
          hi_eta.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by
            rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩))
        have hi_e2 : IntervalIntegrable (fun x => N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|) volume N (2 * N) :=
          hi_eta.mono_set (Set.uIcc_subset_uIcc (by
            rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩) Set.right_mem_uIcc)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi_e1 hi_e2]
        have hzero1 : ∫ x in (x₀ + L)..N, N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀| = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          apply setIntegral_eq_zero_of_forall_eq_zero
          intro x hx
          have hle : |N⁻¹ * x| ≤ 1 := by
            rw [abs_mul, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div, div_le_one hN_pos,
                abs_of_pos (by linarith [hx.1])]
            exact hx.2
          simp [deriv_etaR_eq_zero_of_abs_le_one hle]
        have hbd2 : ∫ x in N..(2 * N), N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀| ≤ 2 * K / N := by
          have hle := intervalIntegral.integral_mono_on (by linarith) hi_e2
            (intervalIntegrable_const (c := 2 * K / N ^ 2)) (fun x hx => by
              have hx_sub : N / 2 ≤ |x - x₀| := by
                rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
              calc N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|
                  ≤ N⁻¹ * K / (N / 2) := by
                    apply div_le_div₀ (by positivity)
                    · exact mul_le_mul_of_nonneg_left (hK_bound _) (by positivity)
                    · positivity
                    · exact hx_sub
                _ = 2 * K / N ^ 2 := by field_simp [hN_pos.ne'])
          rw [intervalIntegral.integral_const, smul_eq_mul] at hle
          have : (2 * N - N) * (2 * K / N ^ 2) = 2 * K / N := by field_simp [hN_pos.ne']; ring
          linarith
        linarith
      -- h' piece on [x₀ + L, 2 * N]
      have hh_piece : ∫ x in (x₀ + L)..(2 * N), |deriv h x| / |x - x₀| ≤ h x₀ / L := by
        have hle := intervalIntegral.integral_mono_on hab hi_h
          ((hdh_cont.abs.div_const L).intervalIntegrable _ _) (fun x hx => by
            apply div_le_div_of_nonneg_left (abs_nonneg _) hL_pos
            rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
        rw [intervalIntegral.integral_div, integral_abs_deriv_h_eq_sub_right (by linarith) hab] at hle
        have h1 : h (x₀ + L) - h (2 * N) ≤ h x₀ := by
          linarith [h_anti hx₀_pos.le (show x₀ ≤ x₀ + L by linarith), h_pos (2 * N)]
        exact le_trans hle (div_le_div_of_nonneg_right h1 hL_pos.le)
      calc (1 / (2 * w)) * ∫ x in (x₀ + L)..(2 * N), |deriv f x| / |x - x₀|
          ≤ (1 / (2 * w)) * (2 * K / N + h x₀ / L) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = K / (w * N) + h x₀ / (2 * (w * L)) := by ring
        _ = K / (w * N) + (1 / (2 * M)) * h x₀ / Real.sqrt w := by rw [hwL]; ring
    change ‖∫ x in (x₀ + L)..(2 * N), g x‖ ≤
      f (2 * N) / (2 * w * |2 * N - x₀|) + f (x₀ + L) / (2 * w * |x₀ + L - x₀|) +
      (1 / (2 * w)) * (∫ x in (x₀ + L)..(2 * N), |deriv f x| / |x - x₀|) +
      (1 / (2 * w)) * (∫ x in (x₀ + L)..(2 * N), f x / (x - x₀) ^ 2) at hibp
    simp only [hf2N, zero_div, zero_add] at hibp
    have hM3 : (1 / (2 * M)) * h x₀ / Real.sqrt w + (1 / (2 * M)) * h x₀ / Real.sqrt w +
        (1 / (2 * M)) * h x₀ / Real.sqrt w = (3 / (2 * M)) * h x₀ / Real.sqrt w := by ring
    linarith
  -- Left tail [-2 * N, x₀ - L]
  have hleft_tail : ‖∫ x in (-2 * N)..(x₀ - L), g x‖ ≤
      (3 / M) * h x₀ / Real.sqrt w + K / (w * N) + 3 / Real.pi := by
    have hab : -2 * N ≤ x₀ - L := by linarith
    have hne : ∀ x ∈ Set.Icc (-2 * N) (x₀ - L), x - x₀ ≠ 0 := fun x hx => by linarith [hx.2]
    have hibp := ibp_tail_bound hN_pos hw hab hne
    have hf_neg2N : f (-2 * N) = 0 := hf_zero (-2 * N) (by rw [abs_of_neg (by linarith)]; linarith)
    have hfb : f (x₀ - L) / (2 * w * |x₀ - L - x₀|) ≤ (1 / M) * h x₀ / Real.sqrt w := by
      rw [show x₀ - L - x₀ = -L by ring, abs_neg, abs_of_pos hL_pos]
      have hle1 : f (x₀ - L) ≤ 2 * h x₀ := by
        calc f (x₀ - L) ≤ 1 * h (x₀ - L) := mul_le_mul_of_nonneg_right (etaR_le_one _) (h_pos _).le
          _ = h (x₀ - L) := one_mul _
          _ ≤ h (x₀ / 2) := h_anti (by linarith) (by linarith)
          _ ≤ 2 * h x₀ := h_half_le x₀
      calc f (x₀ - L) / (2 * w * L) ≤ (2 * h x₀) / (2 * w * L) :=
            div_le_div_of_nonneg_right hle1 (by positivity)
        _ = h x₀ / (w * L) := by ring
        _ = (1 / M) * h x₀ / Real.sqrt w := by rw [hwL]; ring
    -- Term 2: (1/(2w)) ∫_{-2N}^{x₀-L} f(x)/(x-x₀)^2
    have hterm2 : (1 / (2 * w)) * ∫ x in (-2 * N)..(x₀ - L), f x / (x - x₀) ^ 2 ≤
        1 / Real.pi + (1 / M) * h x₀ / Real.sqrt w := by
      have hi_all : IntervalIntegrable (fun x => f x / (x - x₀) ^ 2) volume (-2 * N) (x₀ - L) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact (hf_cont.continuousAt.div (((continuous_id.sub continuous_const).pow 2).continuousAt)
          (pow_ne_zero 2 (hne x hx))).continuousWithinAt
      have hi_1 : IntervalIntegrable (fun x => f x / (x - x₀) ^ 2) volume (-2 * N) (x₀ / 2) :=
        hi_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by
          rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩))
      have hi_2 : IntervalIntegrable (fun x => f x / (x - x₀) ^ 2) volume (x₀ / 2) (x₀ - L) :=
        hi_all.mono_set (Set.uIcc_subset_uIcc (by
          rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩) Set.right_mem_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2]
      have hp1 : ∫ x in (-2 * N)..(x₀ / 2), f x / (x - x₀) ^ 2 ≤ 2 / x₀ := by
        have hi_inv : IntervalIntegrable (fun x => 1 / (x - x₀) ^ 2) volume (-2 * N) (x₀ / 2) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by linarith)]
          intro x hx
          exact (continuousAt_const.div (((continuous_id.sub continuous_const).pow 2).continuousAt)
            (pow_ne_zero 2 (show x - x₀ ≠ 0 by linarith [hx.2]))).continuousWithinAt
        have hmono : ∫ x in (-2 * N)..(x₀ / 2), f x / (x - x₀) ^ 2 ≤
            ∫ x in (-2 * N)..(x₀ / 2), 1 / (x - x₀) ^ 2 := by
          apply intervalIntegral.integral_mono_on (by linarith) hi_1 hi_inv
          intro x _
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          calc f x ≤ 1 * 1 := mul_le_mul (etaR_le_one _) (h_le_one x) (h_pos x).le (by norm_num)
            _ = 1 := one_mul 1
        rw [integral_inv_sq_sub x₀ (-2 * N) (x₀ / 2) (by linarith) (fun x hx => by linarith [hx.2])] at hmono
        have hval : 1 / (-2 * N - x₀) - 1 / (x₀ / 2 - x₀) ≤ 2 / x₀ := by
          have h1 : 1 / (-2 * N - x₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
          have h2 : -(1 / (x₀ / 2 - x₀)) = 2 / x₀ := by field_simp [hx₀_pos.ne']; ring
          linarith
        linarith
      have hp2 : ∫ x in (x₀ / 2)..(x₀ - L), f x / (x - x₀) ^ 2 ≤ 2 * h x₀ / L := by
        have hi_inv : IntervalIntegrable (fun x => (2 * h x₀) * (1 / (x - x₀) ^ 2)) volume (x₀ / 2) (x₀ - L) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by linarith)]
          intro x hx
          exact (continuousAt_const.mul (continuousAt_const.div
            (((continuous_id.sub continuous_const).pow 2).continuousAt)
            (pow_ne_zero 2 (show x - x₀ ≠ 0 by linarith [hx.2])))).continuousWithinAt
        have hmono : ∫ x in (x₀ / 2)..(x₀ - L), f x / (x - x₀) ^ 2 ≤
            ∫ x in (x₀ / 2)..(x₀ - L), (2 * h x₀) * (1 / (x - x₀) ^ 2) := by
          apply intervalIntegral.integral_mono_on (by linarith) hi_2 hi_inv
          intro x hx
          rw [mul_one_div]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          calc f x ≤ 1 * h x := mul_le_mul_of_nonneg_right (etaR_le_one _) (h_pos x).le
            _ = h x := one_mul _
            _ ≤ h (x₀ / 2) := h_anti (by linarith) hx.1
            _ ≤ 2 * h x₀ := h_half_le x₀
        rw [intervalIntegral.integral_const_mul,
            integral_inv_sq_sub x₀ (x₀ / 2) (x₀ - L) (by linarith) (fun x hx => by linarith [hx.2])] at hmono
        have hval : 1 / (x₀ / 2 - x₀) - 1 / (x₀ - L - x₀) ≤ 1 / L := by
          have h1 : 1 / (x₀ / 2 - x₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
          have h2 : -(1 / (x₀ - L - x₀)) = 1 / L := by field_simp [hL_pos.ne']; ring
          linarith
        calc ∫ x in (x₀ / 2)..(x₀ - L), f x / (x - x₀) ^ 2
            ≤ 2 * h x₀ * (1 / L) := le_trans hmono (mul_le_mul_of_nonneg_left hval (mul_nonneg (by norm_num) (h_pos x₀).le))
          _ = 2 * h x₀ / L := by ring
      calc (1 / (2 * w)) * ((∫ x in (-2 * N)..(x₀ / 2), f x / (x - x₀) ^ 2) +
              (∫ x in (x₀ / 2)..(x₀ - L), f x / (x - x₀) ^ 2))
          ≤ (1 / (2 * w)) * (2 / x₀ + 2 * h x₀ / L) :=
            mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by positivity)
        _ = 1 / (w * x₀) + h x₀ / (w * L) := by ring
        _ = 1 / Real.pi + (1 / M) * h x₀ / Real.sqrt w := by
            rw [hwL, show w * x₀ = Real.pi by simp [x₀]; field_simp [hw.ne']]; ring
    -- Term 1: (1/(2w)) ∫_{-2N}^{x₀-L} |f'(x)| / |x - x₀|
    have hterm1 : (1 / (2 * w)) * ∫ x in (-2 * N)..(x₀ - L), |deriv f x| / |x - x₀| ≤
        K / (w * N) + 2 / Real.pi + (1 / M) * h x₀ / Real.sqrt w := by
      have hi_f : IntervalIntegrable (fun x => |deriv f x| / |x - x₀|) volume (-2 * N) (x₀ - L) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact (hdf_cont.abs.continuousAt.div
          ((continuous_id.sub continuous_const).abs.continuousAt)
          (abs_ne_zero.2 (hne x hx))).continuousWithinAt
      have hi_eta : IntervalIntegrable (fun x => N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|) volume (-2 * N) (x₀ - L) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact ((continuousAt_const.mul (hde_cont.abs.comp (continuous_const.mul continuous_id)).continuousAt).div
          ((continuous_id.sub continuous_const).abs.continuousAt)
          (abs_ne_zero.2 (hne x hx))).continuousWithinAt
      have hi_h : IntervalIntegrable (fun x => |deriv h x| / |x - x₀|) volume (-2 * N) (x₀ - L) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro x hx
        exact (hdh_cont.abs.continuousAt.div
          ((continuous_id.sub continuous_const).abs.continuousAt)
          (abs_ne_zero.2 (hne x hx))).continuousWithinAt
      have hle_sum : ∫ x in (-2 * N)..(x₀ - L), |deriv f x| / |x - x₀| ≤
          (∫ x in (-2 * N)..(x₀ - L), N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|) +
          (∫ x in (-2 * N)..(x₀ - L), |deriv h x| / |x - x₀|) := by
        rw [← intervalIntegral.integral_add hi_eta hi_h]
        apply intervalIntegral.integral_mono_on hab hi_f (hi_eta.add hi_h)
        intro x _
        rw [← add_div]
        exact div_le_div_of_nonneg_right (hdf_bound x) (abs_nonneg _)
      -- eta' piece on [-2*N, x₀ - L]: split at -N
      have heta_piece : ∫ x in (-2 * N)..(x₀ - L), N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀| ≤ 2 * K / N := by
        have hi_e1 : IntervalIntegrable (fun x => N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|) volume (-2 * N) (-N) :=
          hi_eta.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by
            rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩))
        have hi_e2 : IntervalIntegrable (fun x => N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|) volume (-N) (x₀ - L) :=
          hi_eta.mono_set (Set.uIcc_subset_uIcc (by
            rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩) Set.right_mem_uIcc)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi_e1 hi_e2]
        have hzero2 : ∫ x in (-N)..(x₀ - L), N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀| = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          apply setIntegral_eq_zero_of_forall_eq_zero
          intro x hx
          have hle : |N⁻¹ * x| ≤ 1 := by
            rw [abs_mul, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div, div_le_one hN_pos, abs_le]
            constructor <;> linarith [hx.1, hx.2]
          simp [deriv_etaR_eq_zero_of_abs_le_one hle]
        have hbd1 : ∫ x in (-2 * N)..(-N), N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀| ≤ 2 * K / N := by
          have hle := intervalIntegral.integral_mono_on (by linarith) hi_e1
            (intervalIntegrable_const (c := 2 * K / N ^ 2)) (fun x hx => by
              have hx_sub : N / 2 ≤ |x - x₀| := by
                rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
              calc N⁻¹ * |deriv etaR (N⁻¹ * x)| / |x - x₀|
                  ≤ N⁻¹ * K / (N / 2) := by
                    apply div_le_div₀ (by positivity)
                    · exact mul_le_mul_of_nonneg_left (hK_bound _) (by positivity)
                    · positivity
                    · exact hx_sub
                _ = 2 * K / N ^ 2 := by field_simp [hN_pos.ne'])
          rw [intervalIntegral.integral_const, smul_eq_mul] at hle
          have : (-N - -2 * N) * (2 * K / N ^ 2) = 2 * K / N := by field_simp [hN_pos.ne']; ring
          linarith
        linarith
      -- h' piece on [-2*N, x₀ - L]: split at x₀ / 2
      have hh_piece : ∫ x in (-2 * N)..(x₀ - L), |deriv h x| / |x - x₀| ≤
          4 / x₀ + 2 * h x₀ / L := by
        have hi_h1 : IntervalIntegrable (fun x => |deriv h x| / |x - x₀|) volume (-2 * N) (x₀ / 2) :=
          hi_h.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by
            rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩))
        have hi_h2 : IntervalIntegrable (fun x => |deriv h x| / |x - x₀|) volume (x₀ / 2) (x₀ - L) :=
          hi_h.mono_set (Set.uIcc_subset_uIcc (by
            rw [Set.uIcc_of_le hab]; exact ⟨by linarith, by linarith⟩) Set.right_mem_uIcc)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi_h1 hi_h2]
        have hp1 : ∫ x in (-2 * N)..(x₀ / 2), |deriv h x| / |x - x₀| ≤ 4 / x₀ := by
          have hle := intervalIntegral.integral_mono_on (by linarith) hi_h1
            ((hdh_cont.abs.div_const (x₀ / 2)).intervalIntegrable _ _) (fun x hx => by
              apply div_le_div_of_nonneg_left (abs_nonneg _) (by linarith)
              rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
          rw [intervalIntegral.integral_div] at hle
          have hsplit0 : ∫ x in (-2 * N)..(x₀ / 2), |deriv h x| =
              (∫ x in (-2 * N)..(0 : ℝ), |deriv h x|) + (∫ x in (0 : ℝ)..(x₀ / 2), |deriv h x|) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hdh_cont.abs.intervalIntegrable _ _) (hdh_cont.abs.intervalIntegrable _ _)).symm
          rw [hsplit0, integral_abs_deriv_h_eq_sub_right le_rfl (by linarith)] at hle
          have h0 : h 0 = 1 := by simp [h]
          have hsum2 : (∫ x in (-2 * N)..(0 : ℝ), |deriv h x|) + (h 0 - h (x₀ / 2)) ≤ 2 := by
            linarith [integral_abs_deriv_h_le_one_left (-2 * N) (by linarith), h_pos (x₀ / 2)]
          calc ∫ x in (-2 * N)..(x₀ / 2), |deriv h x| / |x - x₀|
              ≤ 2 / (x₀ / 2) := le_trans hle (div_le_div_of_nonneg_right hsum2 (by linarith))
            _ = 4 / x₀ := by ring
        have hp2 : ∫ x in (x₀ / 2)..(x₀ - L), |deriv h x| / |x - x₀| ≤ 2 * h x₀ / L := by
          have hle := intervalIntegral.integral_mono_on (by linarith) hi_h2
            ((hdh_cont.abs.div_const L).intervalIntegrable _ _) (fun x hx => by
              apply div_le_div_of_nonneg_left (abs_nonneg _) hL_pos
              rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
          rw [intervalIntegral.integral_div, integral_abs_deriv_h_eq_sub_right (by linarith) (by linarith)] at hle
          have h1 : h (x₀ / 2) - h (x₀ - L) ≤ 2 * h x₀ := by
            linarith [h_half_le x₀, h_pos (x₀ - L)]
          exact le_trans hle (div_le_div_of_nonneg_right h1 hL_pos.le)
        linarith
      calc (1 / (2 * w)) * ∫ x in (-2 * N)..(x₀ - L), |deriv f x| / |x - x₀|
          ≤ (1 / (2 * w)) * (2 * K / N + (4 / x₀ + 2 * h x₀ / L)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = K / (w * N) + 2 / (w * x₀) + h x₀ / (w * L) := by ring
        _ = K / (w * N) + 2 / Real.pi + (1 / M) * h x₀ / Real.sqrt w := by
            rw [hwL, show w * x₀ = Real.pi by simp [x₀]; field_simp [hw.ne']]; ring
    change ‖∫ x in (-2 * N)..(x₀ - L), g x‖ ≤
      f (x₀ - L) / (2 * w * |x₀ - L - x₀|) + f (-2 * N) / (2 * w * |-2 * N - x₀|) +
      (1 / (2 * w)) * (∫ x in (-2 * N)..(x₀ - L), |deriv f x| / |x - x₀|) +
      (1 / (2 * w)) * (∫ x in (-2 * N)..(x₀ - L), f x / (x - x₀) ^ 2) at hibp
    simp only [hf_neg2N, zero_div, add_zero] at hibp
    have hM3 : (1 / M) * h x₀ / Real.sqrt w + (1 / M) * h x₀ / Real.sqrt w +
        (1 / M) * h x₀ / Real.sqrt w = (3 / M) * h x₀ / Real.sqrt w := by ring
    have hpi3 : 1 / Real.pi + 2 / Real.pi = 3 / Real.pi := by ring
    linarith
  -- Combine center and tails
  have hK_term : 2 * K / (w * N) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := mul_le_mul_of_nonneg_left hN2 hw.le
    rw [mul_div_cancel₀ _ hw.ne'] at this
    linarith
  have hpi_term : 3 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    exact Real.pi_gt_three.le
  have hM_term : (9 / (2 * M)) * h x₀ / Real.sqrt w ≤ (1 / 8 : ℝ) * h x₀ / Real.sqrt w := by
    have hcoeff : 9 / (2 * M) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hnn : 0 ≤ h x₀ / Real.sqrt w := div_nonneg (h_pos x₀).le (Real.sqrt_nonneg w)
    calc (9 / (2 * M)) * h x₀ / Real.sqrt w
        = (9 / (2 * M)) * (h x₀ / Real.sqrt w) := by ring
      _ ≤ (1 / 8 : ℝ) * (h x₀ / Real.sqrt w) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = (1 / 8 : ℝ) * h x₀ / Real.sqrt w := by ring
  have htri1 :
      ‖(h x₀ : ℂ) * (∫ x in (x₀ - L)..(x₀ + L), Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)))‖ -
      ‖∫ x in (x₀ - L)..(x₀ + L), Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) * ((h x - h x₀ : ℝ) : ℂ)‖ -
      ‖∫ x in (-2 * N)..(x₀ - L), g x‖ - ‖∫ x in (x₀ + L)..(2 * N), g x‖ ≤
      ‖(∫ x in (-2 * N)..(x₀ - L), g x) + (∫ x in (x₀ - L)..(x₀ + L), g x) +
        (∫ x in (x₀ + L)..(2 * N), g x)‖ := by
    set A := (h x₀ : ℂ) * (∫ x in (x₀ - L)..(x₀ + L), Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)))
    set B := ∫ x in (x₀ - L)..(x₀ + L), Complex.exp (-Complex.I * ((w * (x - x₀) ^ 2 : ℝ) : ℂ)) * ((h x - h x₀ : ℝ) : ℂ)
    set T1 := ∫ x in (-2 * N)..(x₀ - L), g x
    set T2 := ∫ x in (x₀ + L)..(2 * N), g x
    rw [hcenter_eq]
    have h1 : ‖A‖ ≤ ‖T1 + (A + B) + T2‖ + ‖B‖ + ‖T1‖ + ‖T2‖ := by
      have hA : (T1 + (A + B) + T2) - B - T1 - T2 = A := by ring
      have h2 := norm_sub_le (T1 + (A + B) + T2 - B - T1) T2
      rw [hA] at h2
      have h3 := norm_sub_le (T1 + (A + B) + T2 - B) T1
      have h4 := norm_sub_le (T1 + (A + B) + T2) B
      linarith
    linarith
  have hsum_coeff : (3 / (2 * M)) * h x₀ / Real.sqrt w + (3 / M) * h x₀ / Real.sqrt w =
      (9 / (2 * M)) * h x₀ / Real.sqrt w := by ring
  have hK_sum : K / (w * N) + K / (w * N) = 2 * K / (w * N) := by ring
  have hquarter : (1 / 4 : ℝ) * h x₀ / Real.sqrt w - (1 / 8 : ℝ) * h x₀ / Real.sqrt w =
      (1 / 8 : ℝ) * h x₀ / Real.sqrt w := by ring
  linarith

end OMA.P_mo_419683

open OMA.P_mo_419683

theorem OMA.solution : type_of% @OMA.S_mo_419683.main := by
  intro hall
  obtain ⟨m, C, N₀, hm, hC, hN₀, hbound⟩ :=
    hall 1 le_rfl (1 / 8) (by norm_num) (bump1 : E 1 → ℝ) isBump_bump1
  obtain ⟨K, hK, hK_bound⟩ := exists_bound_deriv_etaR
  set M : ℝ := Real.sqrt (800 * Real.pi)
  have hM_pos : 0 < M := Real.sqrt_pos.2 (by positivity)
  set w1 : ℝ := (Real.pi / (2 * M)) ^ 2
  set w2 : ℝ := (1 / (16 * (C + 1603))) ^ 4
  set w : ℝ := min 1 (min w1 w2)
  have hw1_pos : 0 < w1 := sq_pos_of_pos (div_pos Real.pi_pos (by positivity))
  have hw2_pos : 0 < w2 := pow_pos (div_pos one_pos (by linarith)) 4
  have hw_pos : 0 < w := lt_min one_pos (lt_min hw1_pos hw2_pos)
  have hw_le1 : w ≤ 1 := min_le_left _ _
  have hw_le_w1 : w ≤ w1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hw_le_w2 : w ≤ w2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM_small : M / Real.sqrt w ≤ Real.pi / (2 * w) := by
    have hsw : Real.sqrt w ≤ Real.pi / (2 * M) := by
      calc Real.sqrt w ≤ Real.sqrt w1 := Real.sqrt_le_sqrt hw_le_w1
        _ = Real.pi / (2 * M) := Real.sqrt_sq (by positivity)
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hw_pos) (by positivity)]
    have hsq : w = Real.sqrt w * Real.sqrt w := (Real.mul_self_sqrt hw_pos.le).symm
    have hmul : 2 * M * Real.sqrt w ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left hsw (show (0 : ℝ) ≤ 2 * M by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    calc M * (2 * w) = (2 * M * Real.sqrt w) * Real.sqrt w := by
          nlinarith [Real.mul_self_sqrt hw_pos.le]
      _ ≤ Real.pi * Real.sqrt w := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg w)
  set N : ℝ := max N₀ (max (2 * (Real.pi / w)) (2 * K / w))
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hN1 : 2 * (Real.pi / w) ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN2 : 2 * K / w ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hv_ne : e1 1 ≠ 0 := by
    intro h0
    have := congr_arg norm h0
    rw [e1_norm, norm_zero, abs_one] at this
    norm_num at this
  have hspec := hbound (e1 1) hv_ne w (by rw [abs_of_pos hw_pos]; exact hw_le1) N hN_ge
  rw [e1_norm, abs_one, Real.one_rpow, div_one] at hspec
  -- Rewrite the E 1 integral to ℝ
  have hint_eq :
      ‖∫ ξ : E 1,
        Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ (e1 1) ξ - w * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          ((bump1 ((N⁻¹ : ℝ) • ξ) : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ)‖ =
      ‖∫ x : ℝ, Complex.exp (-Complex.I * ((w * (x - Real.pi / w) ^ 2 : ℝ) : ℂ)) *
        ((etaR (N⁻¹ * x) * h x : ℝ) : ℂ)‖ := by
    rw [← e1_measurePreserving.integral_comp e1.measurableEmbedding]
    have hphase : ∀ x : ℝ,
        Complex.exp (Complex.I * ((2 * Real.pi * inner ℝ (e1 1) (e1 x) - w * ‖e1 x‖ ^ 2 : ℝ) : ℂ)) *
          ((bump1 ((N⁻¹ : ℝ) • e1 x) : ℝ) : ℂ) * (((1 + ‖e1 x‖ ^ 2) ^ (-(1 / 8 : ℝ)) : ℝ) : ℂ) =
        Complex.exp (Complex.I * ((Real.pi ^ 2 / w : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((w * (x - Real.pi / w) ^ 2 : ℝ) : ℂ)) *
            ((etaR (N⁻¹ * x) * h x : ℝ) : ℂ)) := by
      intro x
      rw [e1_inner, e1_norm, sq_abs, e1_smul]
      change Complex.exp (Complex.I * ((2 * Real.pi * x - w * x ^ 2 : ℝ) : ℂ)) *
          ((etaR (N⁻¹ * x) : ℝ) : ℂ) * ((h x : ℝ) : ℂ) = _
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * x - w * x ^ 2 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((Real.pi ^ 2 / w : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((w * (x - Real.pi / w) ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hr : 2 * Real.pi * x - w * x ^ 2 = Real.pi ^ 2 / w - w * (x - Real.pi / w) ^ 2 := by
          field_simp [hw_pos.ne']; ring
        rw [hr]
        push_cast; ring
      rw [hexp]
      push_cast; ring
    simp_rw [hphase]
    rw [integral_const_mul, norm_mul]
    have h1 : ‖Complex.exp (Complex.I * ((Real.pi ^ 2 / w : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  rw [hint_eq] at hspec
  have hest := main_estimate hK hK_bound hw_pos hw_le1 hM_small hN1 hN2
  have hlower : (1 / 16 : ℝ) * w ^ (-(1 / 4 : ℝ)) ≤ (1 / 8 : ℝ) * h (Real.pi / w) / Real.sqrt w := by
    have hh := h_lower_x0 hw_pos hw_le1
    have hrel : w ^ (1 / 4 : ℝ) / Real.sqrt w = w ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hw_pos]
      congr 1; norm_num
    calc (1 / 16 : ℝ) * w ^ (-(1 / 4 : ℝ))
        = (1 / 8 : ℝ) * ((1 / 2 : ℝ) * w ^ (1 / 4 : ℝ)) / Real.sqrt w := by
          rw [← hrel]; ring
      _ ≤ (1 / 8 : ℝ) * h (Real.pi / w) / Real.sqrt w := by
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg w)
          exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hbig : C + 1603 ≤ (1 / 16 : ℝ) * w ^ (-(1 / 4 : ℝ)) := by
    have hw_rpow : w ^ (1 / 4 : ℝ) ≤ 1 / (16 * (C + 1603)) := by
      calc w ^ (1 / 4 : ℝ) ≤ w2 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hw_pos.le hw_le_w2 (by norm_num)
        _ = 1 / (16 * (C + 1603)) := by
            simp only [w2]
            rw [show ((1 / (16 * (C + 1603))) ^ 4 : ℝ) = (1 / (16 * (C + 1603))) ^ (4 : ℝ) by norm_cast,
                ← Real.rpow_mul (by positivity)]
            norm_num
    rw [Real.rpow_neg hw_pos.le]
    have hinv : 16 * (C + 1603) ≤ (w ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hw_pos _)).2 (by
        have := mul_le_mul_of_nonneg_left hw_rpow (show (0 : ℝ) ≤ 16 * (C + 1603) by linarith)
        rwa [mul_one_div_cancel (by linarith)] at this)
    linarith
  linarith
