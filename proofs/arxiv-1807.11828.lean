import OMAStatements.S_arxiv_1807_11828
import Mathlib

open MeasureTheory
open scoped InnerProductSpace

private lemma cs_integral_le {D : Type*} [MeasurableSpace D] (ν : Measure D)
    {g h : D → ℝ} (hg : Integrable (fun t => g t ^ 2) ν) (hh : Integrable (fun t => h t ^ 2) ν)
    (hgh : Integrable (fun t => g t * h t) ν)
    (hg0 : ∀ t, 0 ≤ g t) (hh0 : ∀ t, 0 ≤ h t) :
    ∫ t, g t * h t ∂ν ≤
      Real.sqrt (∫ t, g t ^ 2 ∂ν) * Real.sqrt (∫ t, h t ^ 2 ∂ν) := by
  set I := ∫ t, g t ^ 2 ∂ν
  set J := ∫ t, h t ^ 2 ∂ν
  have hI : 0 ≤ I := integral_nonneg fun t => sq_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun t => sq_nonneg _
  by_cases hI0 : I = 0
  · have hge : g =ᵐ[ν] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (g t)) hg).mp hI0
      filter_upwards [this] with t ht
      simp only [Pi.zero_apply] at ht ⊢
      nlinarith [hg0 t]
    have hzero : ∫ t, g t * h t ∂ν = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [hge] with t ht; simp [ht])
    rw [hzero, hI0, Real.sqrt_zero, zero_mul]
  · by_cases hJ0 : J = 0
    · have hhe : h =ᵐ[ν] 0 := by
        have := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (h t)) hh).mp hJ0
        filter_upwards [this] with t ht
        simp only [Pi.zero_apply] at ht ⊢
        nlinarith [hh0 t]
      have hzero : ∫ t, g t * h t ∂ν = 0 :=
        integral_eq_zero_of_ae (by filter_upwards [hhe] with t ht; simp [ht])
      rw [hzero, hJ0, Real.sqrt_zero, mul_zero]
    · have hIp : 0 < I := lt_of_le_of_ne hI (Ne.symm hI0)
      have hJp : 0 < J := lt_of_le_of_ne hJ (Ne.symm hJ0)
      set a := Real.sqrt J / Real.sqrt I
      have hap : 0 < a := by positivity
      have hpt : ∀ t, g t * h t ≤ (a / 2) * g t ^ 2 + (1 / (2 * a)) * h t ^ 2 := by
        intro t
        have : 0 ≤ (a * g t - h t) ^ 2 := sq_nonneg _
        have hpos : 0 < 2 * a := by positivity
        rw [show (a / 2) * g t ^ 2 + (1 / (2 * a)) * h t ^ 2 =
            (a ^ 2 * g t ^ 2 + h t ^ 2) / (2 * a) by field_simp]
        rw [le_div_iff₀ hpos]
        nlinarith
      have hle := integral_mono hgh
        (show Integrable (fun t => a / 2 * g t ^ 2 + 1 / (2 * a) * h t ^ 2) ν from
          (hg.const_mul (a / 2)).add (hh.const_mul (1 / (2 * a)))) hpt
      rw [integral_add (hg.const_mul _) (hh.const_mul _), integral_const_mul, integral_const_mul] at hle
      have heq : (a / 2) * I + (1 / (2 * a)) * J = Real.sqrt I * Real.sqrt J := by
        dsimp only [a]
        have hsI : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hIp).ne'
        have hsJ : Real.sqrt J ≠ 0 := (Real.sqrt_pos.mpr hJp).ne'
        field_simp
        nlinarith [Real.sq_sqrt hI, Real.sq_sqrt hJ]
      linarith

private lemma lp_integrable_norm_sq {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (u : Lp ℂ 2 μ) : Integrable (fun t => ‖u t‖ ^ 2) μ := by
  have h := (Lp.memLp u).integrable_norm_rpow (by norm_num : (2 : ENNReal) ≠ 0)
    (by norm_num : (2 : ENNReal) ≠ ⊤)
  simpa [Real.rpow_two] using h

private lemma lp_integral_norm_sq {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (u : Lp ℂ 2 μ) : ∫ t, ‖u t‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
  have h : ⟪u, u⟫_ℂ = ∫ t, ⟪u t, u t⟫_ℂ ∂μ := L2.inner_def u u
  have h1 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  have h2 : (∫ t, ⟪u t, u t⟫_ℂ ∂μ).re = ∫ t, (⟪u t, u t⟫_ℂ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm ((L2.integrable_inner u u))).symm
  have h3 : (fun t => (⟪u t, u t⟫_ℂ).re) = fun t => ‖u t‖ ^ 2 := by
    ext t; rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [← h3, ← h2, ← h, h1]

private lemma lp_integrable_norm_mul {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (u v : Lp ℂ 2 μ) : Integrable (fun t => ‖u t‖ * ‖v t‖) μ := by
  have h : Integrable (fun t => ⟪u t, v t⟫_ℂ) μ := L2.integrable_inner u v
  refine h.norm.congr (Filter.Eventually.of_forall fun t => ?_)
  simp [RCLike.inner_apply, mul_comm]

private lemma exists_poly_exp_lt (C α : ℝ) (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ L > 0, ∀ lam ≥ L, C * (lam ^ 3 + 1) * Real.exp (-α * Real.sqrt lam) < 1 := by
  set B : ℝ := 2 * (C + 1) * (Nat.factorial 7 : ℝ) / α ^ 6
  set L : ℝ := max 1 ((B / α) ^ 2 + 1)
  refine ⟨L, by positivity, fun lam hlam => ?_⟩
  have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
  have hlam_big : (B / α) ^ 2 < lam := by
    have := le_trans (le_max_right _ _) hlam; linarith
  have ht_pos : 0 < α * Real.sqrt lam := by positivity
  have ht_gt : B < α * Real.sqrt lam := by
    have hB0 : 0 ≤ B / α := by positivity
    have hsq : B / α < Real.sqrt lam := by
      rw [← Real.sqrt_sq hB0]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlam_big
    have : α * (B / α) < α * Real.sqrt lam := mul_lt_mul_of_pos_left hsq hα
    rwa [mul_div_cancel₀ B hα.ne'] at this
  set t := α * Real.sqrt lam
  have hexp_ge : t ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp t ht_pos.le 7
  have hlam_eq : lam = t ^ 2 / α ^ 2 := by
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    field_simp
  have hlam3_exp : lam ^ 3 * Real.exp (-t) ≤ (Nat.factorial 7 : ℝ) / (α ^ 6 * t) := by
    have hpos : 0 < Real.exp t := Real.exp_pos t
    rw [Real.exp_neg, hlam_eq]
    rw [show (t ^ 2 / α ^ 2) ^ 3 * (Real.exp t)⁻¹ = t ^ 6 / (α ^ 6 * Real.exp t) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : t ^ 7 ≤ (Nat.factorial 7 : ℝ) * Real.exp t := by
      have hfac : 0 < (Nat.factorial 7 : ℝ) := by positivity
      rwa [div_le_iff₀ hfac, mul_comm] at hexp_ge
    nlinarith [pow_pos hα 6]
  have hlam3_le : C * (lam ^ 3 + 1) * Real.exp (-t) ≤ 2 * C * (lam ^ 3 * Real.exp (-t)) := by
    have h1 : 1 ≤ lam ^ 3 := one_le_pow₀ hlam1
    have h3 : 0 ≤ C * Real.exp (-t) := by positivity
    nlinarith
  have hbd : 2 * C * ((Nat.factorial 7 : ℝ) / (α ^ 6 * t)) < 1 := by
    have : 2 * C * (Nat.factorial 7 : ℝ) < α ^ 6 * t := by
      have hmul : α ^ 6 * B < α ^ 6 * t := mul_lt_mul_of_pos_left ht_gt (by positivity)
      have heq : α ^ 6 * B = 2 * (C + 1) * (Nat.factorial 7 : ℝ) := by dsimp only [B]; field_simp
      have hfac : 0 < (Nat.factorial 7 : ℝ) := by positivity
      nlinarith
    rw [show 2 * C * ((Nat.factorial 7 : ℝ) / (α ^ 6 * t)) =
      (2 * C * (Nat.factorial 7 : ℝ)) / (α ^ 6 * t) by ring]
    exact (div_lt_one (by positivity)).mpr this
  rw [show -α * Real.sqrt lam = -t by dsimp only [t]; ring]
  calc C * (lam ^ 3 + 1) * Real.exp (-t)
      ≤ 2 * C * (lam ^ 3 * Real.exp (-t)) := hlam3_le
    _ ≤ 2 * C * ((Nat.factorial 7 : ℝ) / (α ^ 6 * t)) :=
        mul_le_mul_of_nonneg_left hlam3_exp (by positivity)
    _ < 1 := hbd

private lemma bijective_of_compact_pert {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {A B : X →L[ℂ] X}
    (hB : Function.Bijective B) (hK : IsCompactOperator (A - B))
    (hA_inj : Function.Injective A) :
    ∃ e : X ≃L[ℂ] X, ∀ x : X, e x = A x := by
  let eB : X ≃L[ℂ] X := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr hB.1) (LinearMap.range_eq_top.mpr hB.2)
  let T : X →L[ℂ] X := eB.symm.toContinuousLinearMap.comp (A - B)
  have hT : IsCompactOperator T := hK.clm_comp eB.symm.toContinuousLinearMap
  have hno_eig : ¬ Module.End.HasEigenvalue (T : Module.End ℂ X) (-1) := by
    intro heig
    obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
    have hx_ne : x ≠ 0 := hx.2
    have hTx : T x = -x := by
      have := hx.apply_eq_smul
      simpa using this
    have hAx : A x = 0 := by
      have h1 : eB (T x) = eB (-x) := congrArg eB hTx
      have h2 : eB (T x) = A x - B x := by
        dsimp only [T, ContinuousLinearMap.comp_apply, sub_apply]
        simp [eB.apply_symm_apply]
      have h3 : eB (-x) = -B x := by
        rw [map_neg]; rfl
      rw [h2, h3] at h1
      exact sub_eq_iff_eq_add.mp h1 |>.trans (neg_add_cancel _)
    exact hx_ne (hA_inj (by rw [hAx, map_zero]))
  have hres : (-1 : ℂ) ∈ resolventSet ℂ T := by
    rcases hT.hasEigenvalue_or_mem_resolventSet (by norm_num : (-1 : ℂ) ≠ 0) with h1 | h2
    · exact (hno_eig h1).elim
    · exact h2
  rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hres
  have hTp1_bij : Function.Bijective (T + 1 : X →L[ℂ] X) := by
    have heq : (T + 1 : X →L[ℂ] X) = -(algebraMap ℂ (X →L[ℂ] X) (-1) - T) := by
      ext x; simp [add_comm]
    rw [heq]
    refine ⟨fun x y h => hres.1 (neg_injective h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hres.2 (-y)
    refine ⟨x, ?_⟩
    have h1 : (-(algebraMap ℂ (X →L[ℂ] X) (-1) - T)) x = y := by
      rw [neg_apply, hx, neg_neg]
    exact h1
  have hA_eq : ∀ x, A x = B ((T + 1) x) := by
    intro x
    change A x = B (eB.symm (A x - B x) + x)
    rw [map_add]
    have : B (eB.symm (A x - B x)) = A x - B x := by
      show eB (eB.symm (A x - B x)) = A x - B x
      exact eB.apply_symm_apply (A x - B x)
    rw [this, sub_add_cancel]
  have hA_bij : Function.Bijective A := by
    have : (A : X → X) = (B : X → X) ∘ (T + 1 : X →L[ℂ] X) := funext hA_eq
    rw [this]
    exact hB.comp hTp1_bij
  exact ⟨ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA_bij.1) (LinearMap.range_eq_top.mpr hA_bij.2), fun _ => rfl⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11828.main := by
  intro D _ μ R q M_q q_min q_star s_im X _ _ _ toL2 A B pS
    hR_meas hq_meas hq_bd hq_min hq_min_le hs_im hs_im_lt hq_star_le hq_im_le
    htoL2_inj ⟨lam1, hlam1, hB_iso⟩ hK_cpt ⟨C, hC, θ, hθ, hpro1⟩ ⟨c, hc, d, hd, hKirsch⟩
    hdk1 hdk22
  set M_q' : ℝ := max M_q 1
  have hMq'_pos : 0 < M_q' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq_bd' : ∀ t : D, ‖q t‖ ≤ M_q' := fun t => le_trans (hq_bd t) (le_max_left _ _)
  have hq_star_pos : 0 < q_star := lt_of_le_of_lt hs_im hs_im_lt
  have hqm1_pos : 0 < q_min + 1 := by linarith
  set δ₀ : ℝ := (q_star - s_im) / M_q'
  have hδ₀_pos : 0 < δ₀ := div_pos (sub_pos.mpr hs_im_lt) hMq'_pos
  set M₂ : ℝ := M_q' ^ 2 / q_star
  have hM₂_pos : 0 < M₂ := div_pos (by positivity) hq_star_pos
  have hq_R_pos : ∀ t ∈ R, 0 < (q t).re := fun t ht => lt_of_lt_of_le hq_star_pos (hq_star_le t ht)
  have hq_diff_ge : ∀ t ∈ R, δ₀ ≤ 1 + (q t).re - ‖q t‖ ^ 2 / (q t).re := by
    intro t ht
    have hre_pos : 0 < (q t).re := hq_R_pos t ht
    have hre_le : (q t).re ≤ M_q' := le_trans (Complex.re_le_norm (q t)) (hq_bd' t)
    have hnorm_sq : ‖q t‖ ^ 2 = (q t).re ^ 2 + (q t).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have heq : 1 + (q t).re - ‖q t‖ ^ 2 / (q t).re =
        ((q t).re - (q t).im ^ 2) / (q t).re := by
      rw [hnorm_sq]; field_simp; ring
    rw [heq]
    have hnum : q_star - s_im ≤ (q t).re - (q t).im ^ 2 := by
      linarith [hq_star_le t ht, hq_im_le t ht]
    calc δ₀ = (q_star - s_im) / M_q' := rfl
      _ ≤ (q_star - s_im) / (q t).re :=
          div_le_div_of_nonneg_left (sub_pos.mpr hs_im_lt).le hre_pos hre_le
      _ ≤ ((q t).re - (q t).im ^ 2) / (q t).re :=
          div_le_div_of_nonneg_right hnum hre_pos.le
  have hq_M2_le : ∀ t ∈ R, ‖q t‖ ^ 2 / (q t).re ≤ M₂ := by
    intro t ht
    have hre_pos : 0 < (q t).re := hq_R_pos t ht
    calc ‖q t‖ ^ 2 / (q t).re
        ≤ M_q' ^ 2 / (q t).re :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq_bd' t) 2) hre_pos.le
      _ ≤ M_q' ^ 2 / q_star :=
          div_le_div_of_nonneg_left (by positivity) hq_star_pos (hq_star_le t ht)
      _ = M₂ := rfl
  set α : ℝ := min θ d
  have hα_pos : 0 < α := lt_min hθ hd
  set C_ε : ℝ := C + c * M_q' ^ 2 + M_q' * Real.sqrt (c * M_q') + 1
  have hCε_pos : 0 < C_ε := by positivity
  set C_tot : ℝ := 2 * (43 / (q_min + 1) + (1 + c * M_q') * 49 / q_star) * C_ε
  have hCtot_nn : 0 ≤ C_tot := by positivity
  obtain ⟨L_exp, hLexp_pos, hLexp⟩ := exists_poly_exp_lt C_tot α hCtot_nn hα_pos
  set lam0 : ℝ := max (max lam1 1) (max (M₂ / (4 * δ₀)) L_exp)
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨lam0, hlam0_pos, fun lam hlam => ?_⟩
  have hlam_lam1 : lam1 ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlam
  have hlam_1 : 1 ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hlam_1
  have hlam_M2 : M₂ ≤ 4 * lam * δ₀ := by
    have h1 : M₂ / (4 * δ₀) ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlam
    have h2 : 0 < 4 * δ₀ := by positivity
    rw [div_le_iff₀ h2] at h1; linarith
  have hlam_exp : L_exp ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlam
  refine bijective_of_compact_pert (hB_iso lam hlam_lam1) (hK_cpt lam hlam_pos) ?_
  intro x₁ x₂ hx_eq
  have hker : A lam (x₁ - x₂) = 0 := by rw [map_sub, hx_eq, sub_self]
  suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
  by_contra hne
  set x0 := x₁ - x₂
  have hl2_ne : toL2 x0 ≠ 0 := fun h => hne (htoL2_inj (by rw [h, map_zero]))
  set r : ℝ := Real.sqrt (‖(toL2 x0).1‖ ^ 2 + ‖(toL2 x0).2‖ ^ 2)
  have hr_pos : 0 < r := by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle; push Not at hle
    have h1 : ‖(toL2 x0).1‖ = 0 := by nlinarith [norm_nonneg (toL2 x0).1, norm_nonneg (toL2 x0).2]
    have h2 : ‖(toL2 x0).2‖ = 0 := by nlinarith [norm_nonneg (toL2 x0).1, norm_nonneg (toL2 x0).2]
    exact hl2_ne (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
  set x : X := ((r⁻¹ : ℝ) : ℂ) • x0
  have hAx : A lam x = 0 := by rw [map_smul, hker, smul_zero]
  set v : Lp ℂ 2 μ := (toL2 x).1
  set f : Lp ℂ 2 μ := (toL2 x).2
  have hv_eq : v = ((r⁻¹ : ℝ) : ℂ) • (toL2 x0).1 := by
    dsimp only [v, x]; rw [map_smul]; rfl
  have hf_eq : f = ((r⁻¹ : ℝ) : ℂ) • (toL2 x0).2 := by
    dsimp only [f, x]; rw [map_smul]; rfl
  have hunit : ‖v‖ ^ 2 + ‖f‖ ^ 2 = 1 := by
    rw [hv_eq, hf_eq, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    have hsq : r ^ 2 = ‖(toL2 x0).1‖ ^ 2 + ‖(toL2 x0).2‖ ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    linarith
  have hv_le1 : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v, norm_nonneg f]
  have hf_le1 : ‖f‖ ≤ 1 := by nlinarith [norm_nonneg v, norm_nonneg f]
  have hv_sq_int : Integrable (fun t => ‖v t‖ ^ 2) μ := lp_integrable_norm_sq v
  have hf_sq_int : Integrable (fun t => ‖f t‖ ^ 2) μ := lp_integrable_norm_sq f
  have hvf_int : Integrable (fun t => ‖v t‖ * ‖f t‖) μ := lp_integrable_norm_mul v f
  have hfv_int : Integrable (fun t => ‖f t‖ * ‖v t‖) μ := lp_integrable_norm_mul f v
  have hpf_int : Integrable (fun t => ‖pS lam f t‖ * ‖f t‖) μ := lp_integrable_norm_mul (pS lam f) f
  have hpv_int : Integrable (fun t => ‖pS lam f t‖ * ‖v t‖) μ := lp_integrable_norm_mul (pS lam f) v
  have hre_meas : Measurable (fun t => (q t).re) := Complex.continuous_re.measurable.comp hq_meas
  have hnorm_meas : Measurable (fun t => ‖q t‖) := continuous_norm.measurable.comp hq_meas
  have hint_q_fsq : Integrable (fun t => q t * ((‖f t‖ ^ 2 : ℝ) : ℂ)) μ := by
    refine (hf_sq_int.const_mul M_q').mono'
      (hq_meas.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hf_sq_int.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hq_bd' t) (sq_nonneg _)
  have hint_qre_fsq : Integrable (fun t => (q t).re * ‖f t‖ ^ 2) μ :=
    (Complex.reCLM.integrable_comp hint_q_fsq).congr (Filter.Eventually.of_forall fun t => by
      change (q t * ((‖f t‖ ^ 2 : ℝ) : ℂ)).re = (q t).re * ‖f t‖ ^ 2
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring)
  have hint_qabs_fsq : Integrable (fun t => |(q t).re| * ‖f t‖ ^ 2) μ := by
    refine (hf_sq_int.const_mul M_q').mono'
      ((continuous_abs.measurable.comp hre_meas).aestronglyMeasurable.mul hf_sq_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (a := ‖f t‖ ^ 2) (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (le_trans (Complex.abs_re_le_norm _) (hq_bd' t)) (sq_nonneg _)
  have hint_1qre_vsq : Integrable (fun t => (1 + (q t).re) * ‖v t‖ ^ 2) μ := by
    refine (hv_sq_int.const_mul (1 + M_q')).mono'
      ((measurable_const.add hre_meas).aestronglyMeasurable.mul hv_sq_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    have hnn : 0 ≤ 1 + (q t).re := by linarith [hq_min_le t]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by linarith [Complex.re_le_norm (q t), hq_bd' t]) (sq_nonneg _)
  have hint_qvf : Integrable (fun t => q t * v t * starRingEnd ℂ (f t)) μ := by
    refine (hvf_int.const_mul M_q').mono'
      ((hq_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq_bd' t) (by positivity)
  have hint_qfv : Integrable (fun t => q t * f t * starRingEnd ℂ (v t)) μ := by
    refine (hfv_int.const_mul M_q').mono'
      ((hq_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)))
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq_bd' t) (by positivity)
  have hint_pf : Integrable (fun t => pS lam f t * starRingEnd ℂ (f t)) μ := by
    refine hpf_int.mono'
      ((Lp.aestronglyMeasurable (pS lam f)).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))
      (Filter.Eventually.of_forall fun t => by simp)
  have hint_pv : Integrable (fun t => pS lam f t * starRingEnd ℂ (v t)) μ := by
    refine hpv_int.mono'
      ((Lp.aestronglyMeasurable (pS lam f)).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)))
      (Filter.Eventually.of_forall fun t => by simp)
  have hint_qnorm_fv : Integrable (fun t => ‖q t‖ * ‖f t‖ * ‖v t‖) μ := by
    refine (hfv_int.const_mul M_q').mono'
      ((hnorm_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).norm).mul
        (Lp.aestronglyMeasurable v).norm)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq_bd' t) (by positivity)
  have hint_q2re_vsq : Integrable (fun t => ‖q t‖ ^ 2 / (q t).re * ‖v t‖ ^ 2) (μ.restrict R) := by
    refine (hv_sq_int.restrict.const_mul M₂).mono'
      (((hnorm_meas.pow_const 2).div hre_meas).aestronglyMeasurable.mul
        hv_sq_int.restrict.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hR_meas fun t ht => ?_)
    have hre_pos : 0 < (q t).re := hq_R_pos t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hq_M2_le t ht) (sq_nonneg _)
  have hint_cs_R : Integrable (fun t =>
      (Real.sqrt (q t).re * ‖f t‖) * ((‖q t‖ / Real.sqrt (q t).re) * ‖v t‖)) (μ.restrict R) := by
    refine hint_qnorm_fv.restrict.congr (ae_restrict_of_forall_mem hR_meas fun t ht => ?_)
    have hs : Real.sqrt (q t).re ≠ 0 := (Real.sqrt_pos.mpr (hq_R_pos t ht)).ne'
    field_simp
  have hcs_R : ∫ t in R, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ ≤
      Real.sqrt (∫ t in R, (q t).re * ‖f t‖ ^ 2 ∂μ) *
      Real.sqrt (∫ t in R, ‖q t‖ ^ 2 / (q t).re * ‖v t‖ ^ 2 ∂μ) := by
    have heq_l : ∫ t in R, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ =
        ∫ t in R, (Real.sqrt (q t).re * ‖f t‖) * ((‖q t‖ / Real.sqrt (q t).re) * ‖v t‖) ∂μ :=
      setIntegral_congr_fun hR_meas fun t ht => by
        have hs : Real.sqrt (q t).re ≠ 0 := (Real.sqrt_pos.mpr (hq_R_pos t ht)).ne'
        field_simp
    have heq_g : ∫ t in R, (Real.sqrt (q t).re * ‖f t‖) ^ 2 ∂μ =
        ∫ t in R, (q t).re * ‖f t‖ ^ 2 ∂μ :=
      setIntegral_congr_fun hR_meas fun t ht => by
        rw [mul_pow, Real.sq_sqrt (hq_R_pos t ht).le]
    have heq_h : ∫ t in R, ((‖q t‖ / Real.sqrt (q t).re) * ‖v t‖) ^ 2 ∂μ =
        ∫ t in R, ‖q t‖ ^ 2 / (q t).re * ‖v t‖ ^ 2 ∂μ :=
      setIntegral_congr_fun hR_meas fun t ht => by
        rw [mul_pow, div_pow, Real.sq_sqrt (hq_R_pos t ht).le]
    rw [heq_l, ← heq_g, ← heq_h]
    refine cs_integral_le (μ.restrict R) ?_ ?_ hint_cs_R
      (fun _ => by positivity) (fun _ => by positivity)
    · exact hint_qre_fsq.restrict.congr (ae_restrict_of_forall_mem hR_meas fun t ht => by
        dsimp only; rw [mul_pow, Real.sq_sqrt (hq_R_pos t ht).le])
    · exact hint_q2re_vsq.congr (ae_restrict_of_forall_mem hR_meas fun t ht => by
        dsimp only; rw [mul_pow, div_pow, Real.sq_sqrt (hq_R_pos t ht).le])
  -- Bound the tail terms using Kirsch + pro1
  have hK_bd := hKirsch lam hlam_pos x hAx
  have htail_f : ∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ ≤ c * M_q' * Real.exp (-2 * d * Real.sqrt lam) := by
    have hR_abs : ∫ t in R, |(q t).re| * ‖f t‖ ^ 2 ∂μ ≤ M_q' := by
      calc ∫ t in R, |(q t).re| * ‖f t‖ ^ 2 ∂μ
          ≤ ∫ t in R, M_q' * ‖f t‖ ^ 2 ∂μ :=
            integral_mono hint_qabs_fsq.restrict (hf_sq_int.restrict.const_mul M_q') fun t =>
              mul_le_mul_of_nonneg_right (le_trans (Complex.abs_re_le_norm _) (hq_bd' t)) (sq_nonneg _)
        _ = M_q' * ∫ t in R, ‖f t‖ ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ M_q' * ∫ t, ‖f t‖ ^ 2 ∂μ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hf_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _))
              hMq'_pos.le
        _ = M_q' * ‖f‖ ^ 2 := by rw [lp_integral_norm_sq]
        _ ≤ M_q' * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg f) hf_le1) hMq'_pos.le
        _ = M_q' := mul_one _
    calc ∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ
        ≤ c * Real.exp (-2 * d * Real.sqrt lam) * ∫ t in R, |(q t).re| * ‖f t‖ ^ 2 ∂μ := hK_bd
      _ ≤ c * Real.exp (-2 * d * Real.sqrt lam) * M_q' :=
          mul_le_mul_of_nonneg_left hR_abs (by positivity)
      _ = c * M_q' * Real.exp (-2 * d * Real.sqrt lam) := by ring
  have htail_fv : ∫ t in Rᶜ, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ ≤
      M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam) := by
    have h1 : ∫ t in Rᶜ, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ ≤ M_q' * ∫ t in Rᶜ, ‖f t‖ * ‖v t‖ ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono hint_qnorm_fv.restrict (hfv_int.restrict.const_mul M_q') fun t => ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hq_bd' t) (by positivity)
    have h2 : ∫ t in Rᶜ, ‖f t‖ * ‖v t‖ ∂μ ≤
        Real.sqrt (∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ) * Real.sqrt (∫ t in Rᶜ, ‖v t‖ ^ 2 ∂μ) :=
      cs_integral_le (μ.restrict Rᶜ) hf_sq_int.restrict hv_sq_int.restrict hfv_int.restrict
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hv_Rc : ∫ t in Rᶜ, ‖v t‖ ^ 2 ∂μ ≤ 1 := by
      calc ∫ t in Rᶜ, ‖v t‖ ^ 2 ∂μ
          ≤ ∫ t, ‖v t‖ ^ 2 ∂μ :=
            setIntegral_le_integral hv_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ = ‖v‖ ^ 2 := lp_integral_norm_sq v
        _ ≤ 1 := pow_le_one₀ (norm_nonneg v) hv_le1
    have hsf : Real.sqrt (∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ) ≤
        Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam) := by
      calc Real.sqrt (∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ)
          ≤ Real.sqrt (c * M_q' * Real.exp (-2 * d * Real.sqrt lam)) := Real.sqrt_le_sqrt htail_f
        _ = Real.sqrt (c * M_q' * (Real.exp (-d * Real.sqrt lam)) ^ 2) := by
            congr 2; rw [← Real.exp_nat_mul]; congr 1; ring
        _ = Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
    calc ∫ t in Rᶜ, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ
        ≤ M_q' * (Real.sqrt (∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ) * Real.sqrt (∫ t in Rᶜ, ‖v t‖ ^ 2 ∂μ)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hMq'_pos.le)
      _ ≤ M_q' * (Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam) * Real.sqrt 1) := by
          gcongr
      _ = M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam) := by simp; ring
  have hp_bd : ‖pS lam f‖ ≤ C * Real.exp (-θ * Real.sqrt lam) := by
    calc ‖pS lam f‖
        ≤ C * Real.exp (-θ * Real.sqrt lam) * ‖f‖ := hpro1 lam hlam_pos f
      _ ≤ C * Real.exp (-θ * Real.sqrt lam) * 1 :=
          mul_le_mul_of_nonneg_left hf_le1 (by positivity)
      _ = C * Real.exp (-θ * Real.sqrt lam) := mul_one _
  have hpf_bd : ∫ t, ‖pS lam f t‖ * ‖f t‖ ∂μ ≤ C * Real.exp (-θ * Real.sqrt lam) := by
    have := cs_integral_le μ (lp_integrable_norm_sq (pS lam f)) hf_sq_int hpf_int
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [lp_integral_norm_sq, lp_integral_norm_sq, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at this
    calc ∫ t, ‖pS lam f t‖ * ‖f t‖ ∂μ
        ≤ ‖pS lam f‖ * ‖f‖ := this
      _ ≤ (C * Real.exp (-θ * Real.sqrt lam)) * 1 :=
          mul_le_mul hp_bd hf_le1 (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-θ * Real.sqrt lam) := mul_one _
  have hpv_bd : ∫ t, ‖pS lam f t‖ * ‖v t‖ ∂μ ≤ C * Real.exp (-θ * Real.sqrt lam) := by
    have := cs_integral_le μ (lp_integrable_norm_sq (pS lam f)) hv_sq_int hpv_int
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [lp_integral_norm_sq, lp_integral_norm_sq, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at this
    calc ∫ t, ‖pS lam f t‖ * ‖v t‖ ∂μ
        ≤ ‖pS lam f‖ * ‖v‖ := this
      _ ≤ (C * Real.exp (-θ * Real.sqrt lam)) * 1 :=
          mul_le_mul hp_bd hv_le1 (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-θ * Real.sqrt lam) := mul_one _
  -- Combine into ε(λ)
  set ε : ℝ := Real.sqrt (C_ε * (lam + 1) * Real.exp (-α * Real.sqrt lam))
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  have hε_sq : ε ^ 2 = C_ε * (lam + 1) * Real.exp (-α * Real.sqrt lam) :=
    Real.sq_sqrt (by positivity)
  have hexp_θ : Real.exp (-θ * Real.sqrt lam) ≤ Real.exp (-α * Real.sqrt lam) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left θ d, Real.sqrt_nonneg lam])
  have hexp_d : Real.exp (-d * Real.sqrt lam) ≤ Real.exp (-α * Real.sqrt lam) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right θ d, Real.sqrt_nonneg lam])
  have hexp_2d : Real.exp (-2 * d * Real.sqrt lam) ≤ Real.exp (-α * Real.sqrt lam) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right θ d, Real.sqrt_nonneg lam])
  have htail1 :
      c * M_q' ^ 2 * Real.exp (-2 * d * Real.sqrt lam) +
      C * Real.exp (-θ * Real.sqrt lam) +
      lam * (M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam)) ≤ ε ^ 2 := by
    have ha : c * M_q' ^ 2 * Real.exp (-2 * d * Real.sqrt lam) ≤
        c * M_q' ^ 2 * (lam + 1) * Real.exp (-α * Real.sqrt lam) := by
      have h1 : c * M_q' ^ 2 * Real.exp (-2 * d * Real.sqrt lam) ≤
          c * M_q' ^ 2 * Real.exp (-α * Real.sqrt lam) :=
        mul_le_mul_of_nonneg_left hexp_2d (by positivity)
      have h2 : c * M_q' ^ 2 * Real.exp (-α * Real.sqrt lam) ≤
          c * M_q' ^ 2 * ((lam + 1) * Real.exp (-α * Real.sqrt lam)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)) (by positivity)
      linarith
    have hb : C * Real.exp (-θ * Real.sqrt lam) ≤
        C * (lam + 1) * Real.exp (-α * Real.sqrt lam) := by
      have h1 : C * Real.exp (-θ * Real.sqrt lam) ≤ C * Real.exp (-α * Real.sqrt lam) :=
        mul_le_mul_of_nonneg_left hexp_θ hC.le
      have h2 : C * Real.exp (-α * Real.sqrt lam) ≤
          C * ((lam + 1) * Real.exp (-α * Real.sqrt lam)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)) hC.le
      linarith
    have hc' : lam * (M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam)) ≤
        M_q' * Real.sqrt (c * M_q') * (lam + 1) * Real.exp (-α * Real.sqrt lam) := by
      have h1 : Real.exp (-d * Real.sqrt lam) ≤ Real.exp (-α * Real.sqrt lam) := hexp_d
      have h2 : lam * Real.exp (-d * Real.sqrt lam) ≤ (lam + 1) * Real.exp (-α * Real.sqrt lam) :=
        mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ M_q' * Real.sqrt (c * M_q') by positivity)
      linarith
    have hd' : 0 ≤ 1 * (lam + 1) * Real.exp (-α * Real.sqrt lam) := by positivity
    rw [hε_sq]; dsimp only [C_ε]
    linarith
  have htail2 :
      M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam) +
      C * Real.exp (-θ * Real.sqrt lam) ≤ ε ^ 2 := by
    have hnn : 0 ≤ c * M_q' ^ 2 * Real.exp (-2 * d * Real.sqrt lam) := by positivity
    have hlam_ge : M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam) ≤
        lam * (M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam)) := by
      calc M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam)
          = 1 * (M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam)) := (one_mul _).symm
        _ ≤ lam * (M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam)) :=
            mul_le_mul_of_nonneg_right hlam_1 (by positivity)
    linarith [htail1, hnn, hlam_ge]
  -- Define A_val, B_val, X_val
  set A_val : ℝ := Real.sqrt (∫ t in R, (q t).re * ‖f t‖ ^ 2 ∂μ)
  set Q_v : ℝ := Real.sqrt (∫ t in R, ‖q t‖ ^ 2 / (q t).re * ‖v t‖ ^ 2 ∂μ)
  set B_val : ℝ := lam * Q_v
  have hA_sq : A_val ^ 2 = ∫ t in R, (q t).re * ‖f t‖ ^ 2 ∂μ :=
    Real.sq_sqrt (setIntegral_nonneg hR_meas fun t ht => mul_nonneg (hq_R_pos t ht).le (sq_nonneg _))
  have hQv_sq : Q_v ^ 2 = ∫ t in R, ‖q t‖ ^ 2 / (q t).re * ‖v t‖ ^ 2 ∂μ :=
    Real.sq_sqrt (setIntegral_nonneg hR_meas fun t ht => mul_nonneg (div_nonneg (sq_nonneg _) (hq_R_pos t ht).le) (sq_nonneg _))
  have hA_nn : 0 ≤ A_val := Real.sqrt_nonneg _
  have hQv_nn : 0 ≤ Q_v := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B_val := mul_nonneg hlam_pos.le hQv_nn
  -- Derive NPT:1 from hdk1
  have hNPT1_sq : A_val ^ 2 ≤ ε ^ 2 + A_val * B_val := by
    have heq1 := congrArg Complex.re (hdk1 lam hlam_pos x hAx)
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at heq1
    have hlhs_eq : (∫ t, q t * ((‖f t‖ ^ 2 : ℝ) : ℂ) ∂μ).re =
        ∫ t in R, (q t).re * ‖f t‖ ^ 2 ∂μ + ∫ t in Rᶜ, (q t).re * ‖f t‖ ^ 2 ∂μ := by
      change Complex.reCLM (∫ t, q t * ((‖f t‖ ^ 2 : ℝ) : ℂ) ∂μ) = _
      rw [← Complex.reCLM.integral_comp_comm hint_q_fsq]
      have hcongr : (fun t => Complex.reCLM (q t * ((‖f t‖ ^ 2 : ℝ) : ℂ))) =
          fun t => (q t).re * ‖f t‖ ^ 2 := by
        ext t; change (q t * ((‖f t‖ ^ 2 : ℝ) : ℂ)).re = _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hcongr, ← integral_add_compl hR_meas hint_qre_fsq]
    rw [hlhs_eq] at heq1
    have hqre_Rc : -(∫ t in Rᶜ, (q t).re * ‖f t‖ ^ 2 ∂μ) ≤
        c * M_q' ^ 2 * Real.exp (-2 * d * Real.sqrt lam) := by
      calc -(∫ t in Rᶜ, (q t).re * ‖f t‖ ^ 2 ∂μ)
          ≤ |∫ t in Rᶜ, (q t).re * ‖f t‖ ^ 2 ∂μ| := neg_le_abs _
        _ ≤ ∫ t in Rᶜ, |(q t).re * ‖f t‖ ^ 2| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ t in Rᶜ, M_q' * ‖f t‖ ^ 2 ∂μ :=
            integral_mono hint_qre_fsq.restrict.abs (hf_sq_int.restrict.const_mul M_q') fun t => by
              rw [abs_mul, abs_of_nonneg (a := ‖f t‖ ^ 2) (sq_nonneg _)]
              exact mul_le_mul_of_nonneg_right (le_trans (Complex.abs_re_le_norm _) (hq_bd' t)) (sq_nonneg _)
        _ = M_q' * ∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ M_q' * (c * M_q' * Real.exp (-2 * d * Real.sqrt lam)) :=
            mul_le_mul_of_nonneg_left htail_f hMq'_pos.le
        _ = c * M_q' ^ 2 * Real.exp (-2 * d * Real.sqrt lam) := by ring
    have hpf_re : -(∫ t, pS lam f t * starRingEnd ℂ (f t) ∂μ).re ≤
        C * Real.exp (-θ * Real.sqrt lam) := by
      calc -(∫ t, pS lam f t * starRingEnd ℂ (f t) ∂μ).re
          ≤ ‖∫ t, pS lam f t * starRingEnd ℂ (f t) ∂μ‖ :=
            le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
        _ ≤ ∫ t, ‖pS lam f t * starRingEnd ℂ (f t)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ t, ‖pS lam f t‖ * ‖f t‖ ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun t => by simp)
        _ ≤ C * Real.exp (-θ * Real.sqrt lam) := hpf_bd
    have hqvf_re : -(∫ t, q t * v t * starRingEnd ℂ (f t) ∂μ).re ≤
        A_val * Q_v + M_q' * Real.sqrt (c * M_q') * Real.exp (-d * Real.sqrt lam) := by
      have h1 : -(∫ t, q t * v t * starRingEnd ℂ (f t) ∂μ).re ≤
          ∫ t, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ := by
        calc -(∫ t, q t * v t * starRingEnd ℂ (f t) ∂μ).re
            ≤ ‖∫ t, q t * v t * starRingEnd ℂ (f t) ∂μ‖ :=
              le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
          _ ≤ ∫ t, ‖q t * v t * starRingEnd ℂ (f t)‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ t, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ :=
              integral_congr_ae (Filter.Eventually.of_forall fun t => by
                dsimp only; rw [norm_mul, norm_mul, Complex.norm_conj]; ring)
      rw [← integral_add_compl hR_meas hint_qnorm_fv] at h1
      linarith [hcs_R, htail_fv]
    rw [hA_sq]
    have hlam_qvf := mul_le_mul_of_nonneg_left hqvf_re hlam_pos.le
    rw [mul_add, show lam * (A_val * Q_v) = A_val * B_val by dsimp only [B_val]; ring] at hlam_qvf
    linarith [heq1, hqre_Rc, hpf_re, hlam_qvf, htail1]
  have hNPT1 : A_val ≤ ε + B_val := by
    nlinarith only [hNPT1_sq, hA_nn, hB_nn, hε_nn, sq_nonneg (A_val - B_val / 2),
      sq_nonneg (ε + B_val / 2)]
  -- Derive NPT:2 from hdk22
  have hNPT2_full : lam * ∫ t, (1 + (q t).re) * ‖v t‖ ^ 2 ∂μ ≤ A_val * Q_v + ε ^ 2 := by
    have h22 := hdk22 lam hlam_pos x hAx
    have hfv_re : (-(∫ t, q t * f t * starRingEnd ℂ (v t) ∂μ) -
        ∫ t, pS lam f t * starRingEnd ℂ (v t) ∂μ).re ≤
        ∫ t, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ + ∫ t, ‖pS lam f t‖ * ‖v t‖ ∂μ := by
      rw [Complex.sub_re, Complex.neg_re]
      have ha : -(∫ t, q t * f t * starRingEnd ℂ (v t) ∂μ).re ≤
          ∫ t, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ := by
        calc -(∫ t, q t * f t * starRingEnd ℂ (v t) ∂μ).re
            ≤ ‖∫ t, q t * f t * starRingEnd ℂ (v t) ∂μ‖ :=
              le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
          _ ≤ ∫ t, ‖q t * f t * starRingEnd ℂ (v t)‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ t, ‖q t‖ * ‖f t‖ * ‖v t‖ ∂μ :=
              integral_congr_ae (Filter.Eventually.of_forall fun t => by
                dsimp only; rw [norm_mul, norm_mul, Complex.norm_conj])
      have hb : -(∫ t, pS lam f t * starRingEnd ℂ (v t) ∂μ).re ≤
          ∫ t, ‖pS lam f t‖ * ‖v t‖ ∂μ := by
        calc -(∫ t, pS lam f t * starRingEnd ℂ (v t) ∂μ).re
            ≤ ‖∫ t, pS lam f t * starRingEnd ℂ (v t) ∂μ‖ :=
              le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
          _ ≤ ∫ t, ‖pS lam f t * starRingEnd ℂ (v t)‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ t, ‖pS lam f t‖ * ‖v t‖ ∂μ :=
              integral_congr_ae (Filter.Eventually.of_forall fun t => by simp)
      linarith
    rw [← integral_add_compl hR_meas hint_qnorm_fv] at hfv_re
    linarith [h22, hfv_re, hcs_R, htail_fv, hpv_bd, htail2]
  have hNPT2_R : lam * ∫ t in R, (1 + (q t).re) * ‖v t‖ ^ 2 ∂μ ≤ A_val * Q_v + ε ^ 2 := by
    have hle : ∫ t in R, (1 + (q t).re) * ‖v t‖ ^ 2 ∂μ ≤
        ∫ t, (1 + (q t).re) * ‖v t‖ ^ 2 ∂μ :=
      setIntegral_le_integral hint_1qre_vsq (Filter.Eventually.of_forall fun t =>
        mul_nonneg (by linarith [hq_min_le t]) (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hle hlam_pos.le, hNPT2_full]
  -- Combine NPT:1 and NPT:2 to bound X_val = √(λ δ₀ ∫_R ‖v‖²)
  set X_val : ℝ := Real.sqrt (lam * δ₀ * ∫ t in R, ‖v t‖ ^ 2 ∂μ)
  have hX_nn : 0 ≤ X_val := Real.sqrt_nonneg _
  have hX_sq : X_val ^ 2 = lam * δ₀ * ∫ t in R, ‖v t‖ ^ 2 ∂μ :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hlam_pos.le hδ₀_pos.le)
      (setIntegral_nonneg hR_meas fun t _ => sq_nonneg ‖v t‖))
  have hdelta_int : δ₀ * ∫ t in R, ‖v t‖ ^ 2 ∂μ + ∫ t in R, ‖q t‖ ^ 2 / (q t).re * ‖v t‖ ^ 2 ∂μ ≤
      ∫ t in R, (1 + (q t).re) * ‖v t‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_add (hv_sq_int.restrict.const_mul δ₀) hint_q2re_vsq]
    exact setIntegral_mono_on ((hv_sq_int.restrict.const_mul δ₀).add hint_q2re_vsq)
      hint_1qre_vsq.restrict hR_meas fun t ht => by
        have hdg := hq_diff_ge t ht
        nlinarith only [hdg, sq_nonneg ‖v t‖]
  have hX_sub : X_val ^ 2 ≤ ε * Q_v + ε ^ 2 := by
    have h1 : A_val * Q_v ≤ (ε + B_val) * Q_v := mul_le_mul_of_nonneg_right hNPT1 hQv_nn
    have h2 : B_val * Q_v = lam * ∫ t in R, ‖q t‖ ^ 2 / (q t).re * ‖v t‖ ^ 2 ∂μ := by
      dsimp only [B_val]; rw [mul_assoc, ← sq, hQv_sq]
    have h3 := mul_le_mul_of_nonneg_left hdelta_int hlam_pos.le
    rw [hX_sq]
    nlinarith only [h1, h2, h3, hNPT2_R]
  have hQv_le_2X : Q_v ≤ 2 * X_val := by
    have hsq : Q_v ^ 2 ≤ (2 * X_val) ^ 2 := by
      rw [hQv_sq, mul_pow, hX_sq]
      calc ∫ t in R, ‖q t‖ ^ 2 / (q t).re * ‖v t‖ ^ 2 ∂μ
          ≤ ∫ t in R, M₂ * ‖v t‖ ^ 2 ∂μ :=
            setIntegral_mono_on hint_q2re_vsq (hv_sq_int.restrict.const_mul M₂) hR_meas
              fun t ht => mul_le_mul_of_nonneg_right (hq_M2_le t ht) (sq_nonneg _)
        _ = M₂ * ∫ t in R, ‖v t‖ ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ (4 * lam * δ₀) * ∫ t in R, ‖v t‖ ^ 2 ∂μ :=
            mul_le_mul_of_nonneg_right hlam_M2 (setIntegral_nonneg hR_meas fun _ _ => sq_nonneg _)
        _ = 2 ^ 2 * (lam * δ₀ * ∫ t in R, ‖v t‖ ^ 2 ∂μ) := by ring
    nlinarith only [hsq, hQv_nn, hX_nn]
  have hX_le : X_val ≤ 3 * ε := by
    have h1 : ε * Q_v ≤ ε * (2 * X_val) := mul_le_mul_of_nonneg_left hQv_le_2X hε_nn
    nlinarith only [hX_sub, h1, hX_nn, hε_nn]
  have hQv_le : Q_v ≤ 6 * ε := by linarith only [hQv_le_2X, hX_le]
  have hB_le : B_val ≤ 6 * lam * ε := by
    dsimp only [B_val]
    have := mul_le_mul_of_nonneg_left hQv_le hlam_pos.le
    linarith only [this]
  -- Deduce bounds on ‖v‖², ∫_R ‖f‖², ∫_{Rᶜ} ‖f‖²
  have hv_norm_bd : ‖v‖ ^ 2 ≤ 43 / (q_min + 1) * ε ^ 2 := by
    have hlow : (q_min + 1) * ‖v‖ ^ 2 ≤ ∫ t, (1 + (q t).re) * ‖v t‖ ^ 2 ∂μ := by
      rw [← lp_integral_norm_sq v, ← integral_const_mul]
      exact integral_mono (hv_sq_int.const_mul (q_min + 1)) hint_1qre_vsq fun t =>
        mul_le_mul_of_nonneg_right (by linarith [hq_min_le t]) (sq_nonneg _)
    have hup : lam * ∫ t, (1 + (q t).re) * ‖v t‖ ^ 2 ∂μ ≤ 43 * lam * ε ^ 2 := by
      have hAQ : A_val * Q_v ≤ (ε + 6 * lam * ε) * (6 * ε) :=
        mul_le_mul (by linarith only [hNPT1, hB_le]) hQv_le hQv_nn (by positivity)
      have hlin : (ε + 6 * lam * ε) * (6 * ε) + ε ^ 2 ≤ 43 * lam * ε ^ 2 := by
        nlinarith only [hlam_1, sq_nonneg ε]
      linarith only [hNPT2_full, hAQ, hlin]
    have hdiv : ∫ t, (1 + (q t).re) * ‖v t‖ ^ 2 ∂μ ≤ 43 * ε ^ 2 := by
      nlinarith only [hup, hlam_pos]
    rw [show 43 / (q_min + 1) * ε ^ 2 = 43 * ε ^ 2 / (q_min + 1) by ring]
    rw [le_div_iff₀ hqm1_pos]
    linarith only [hlow, hdiv]
  have hfR_bd : ∫ t in R, ‖f t‖ ^ 2 ∂μ ≤ 49 / q_star * lam ^ 2 * ε ^ 2 := by
    have hlow : q_star * ∫ t in R, ‖f t‖ ^ 2 ∂μ ≤ A_val ^ 2 := by
      rw [hA_sq, ← integral_const_mul]
      exact setIntegral_mono_on (hf_sq_int.restrict.const_mul q_star) hint_qre_fsq.restrict
        hR_meas fun t ht => mul_le_mul_of_nonneg_right (hq_star_le t ht) (sq_nonneg _)
    have hA_le : A_val ≤ 7 * lam * ε := by
      have : ε ≤ lam * ε := by nlinarith only [hlam_1, hε_nn]
      linarith only [hNPT1, hB_le, this]
    have hA_sq_le : A_val ^ 2 ≤ 49 * lam ^ 2 * ε ^ 2 := by
      calc A_val ^ 2 ≤ (7 * lam * ε) ^ 2 := pow_le_pow_left₀ hA_nn hA_le 2
        _ = 49 * lam ^ 2 * ε ^ 2 := by ring
    rw [show 49 / q_star * lam ^ 2 * ε ^ 2 = (49 * lam ^ 2 * ε ^ 2) / q_star by ring]
    rw [le_div_iff₀ hq_star_pos]
    linarith only [hlow, hA_sq_le]
  have hfRc_bd : ∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ ≤ c * M_q' * (49 / q_star * lam ^ 2 * ε ^ 2) := by
    have hR_abs : ∫ t in R, |(q t).re| * ‖f t‖ ^ 2 ∂μ ≤ M_q' * ∫ t in R, ‖f t‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hint_qabs_fsq.restrict (hf_sq_int.restrict.const_mul M_q') fun t =>
        mul_le_mul_of_nonneg_right (le_trans (Complex.abs_re_le_norm _) (hq_bd' t)) (sq_nonneg _)
    have hexp_le1 : Real.exp (-2 * d * Real.sqrt lam) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hd, Real.sqrt_nonneg lam])
    calc ∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ
        ≤ c * Real.exp (-2 * d * Real.sqrt lam) * ∫ t in R, |(q t).re| * ‖f t‖ ^ 2 ∂μ := hK_bd
      _ ≤ c * 1 * (M_q' * ∫ t in R, ‖f t‖ ^ 2 ∂μ) := by
          gcongr
      _ = c * M_q' * ∫ t in R, ‖f t‖ ^ 2 ∂μ := by ring
      _ ≤ c * M_q' * (49 / q_star * lam ^ 2 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hfR_bd (by positivity)
  have hf_norm_bd : ‖f‖ ^ 2 ≤ (1 + c * M_q') * 49 / q_star * lam ^ 2 * ε ^ 2 := by
    rw [← lp_integral_norm_sq f, ← integral_add_compl hR_meas hf_sq_int]
    have heq_rhs : (1 + c * M_q') * 49 / q_star * lam ^ 2 * ε ^ 2 =
        49 / q_star * lam ^ 2 * ε ^ 2 + c * M_q' * (49 / q_star * lam ^ 2 * ε ^ 2) := by ring
    linarith only [hfR_bd, hfRc_bd, heq_rhs]
  have h1_le : 1 ≤ C_tot * (lam ^ 3 + 1) * Real.exp (-α * Real.sqrt lam) := by
    have hlam2_le : 1 ≤ lam ^ 2 := one_le_pow₀ hlam_1
    have hsum1 : 1 ≤ (43 / (q_min + 1) + (1 + c * M_q') * 49 / q_star) * lam ^ 2 * ε ^ 2 := by
      have hv_up : 43 / (q_min + 1) * ε ^ 2 ≤ 43 / (q_min + 1) * lam ^ 2 * ε ^ 2 := by
        calc 43 / (q_min + 1) * ε ^ 2
            = (43 / (q_min + 1) * ε ^ 2) * 1 := (mul_one _).symm
          _ ≤ (43 / (q_min + 1) * ε ^ 2) * lam ^ 2 :=
              mul_le_mul_of_nonneg_left hlam2_le (by positivity)
          _ = 43 / (q_min + 1) * lam ^ 2 * ε ^ 2 := by ring
      linarith only [hunit, hv_norm_bd, hf_norm_bd, hv_up]
    have hlam_poly : lam ^ 2 * (lam + 1) ≤ 2 * (lam ^ 3 + 1) := by
      nlinarith only [hlam_1, sq_nonneg (lam - 1)]
    rw [hε_sq] at hsum1
    calc (1 : ℝ)
        ≤ (43 / (q_min + 1) + (1 + c * M_q') * 49 / q_star) * lam ^ 2 *
            (C_ε * (lam + 1) * Real.exp (-α * Real.sqrt lam)) := hsum1
      _ = (43 / (q_min + 1) + (1 + c * M_q') * 49 / q_star) * C_ε *
            (lam ^ 2 * (lam + 1)) * Real.exp (-α * Real.sqrt lam) := by ring
      _ ≤ (43 / (q_min + 1) + (1 + c * M_q') * 49 / q_star) * C_ε *
            (2 * (lam ^ 3 + 1)) * Real.exp (-α * Real.sqrt lam) := by
          gcongr
      _ = C_tot * (lam ^ 3 + 1) * Real.exp (-α * Real.sqrt lam) := by dsimp only [C_tot]; ring
  linarith [hLexp lam hlam_exp]
