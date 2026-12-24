import OMAStatements.S_mo_214502
import Mathlib

open Real MeasureTheory OMA.S_mo_214502

private lemma hasDerivAt_integral_both (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ → ℝ)
    (a' b' t : ℝ) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => ∫ y in a s..b s, g y) (g (b t) * b' - g (a t) * a') t := by
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, g y
  have hF : ∀ x : ℝ, HasDerivAt F (g x) x :=
    fun x => intervalIntegral.integral_hasDerivAt_right (f := g)
      (hg.intervalIntegrable 0 x) (hg.stronglyMeasurableAtFilter (volume : Measure ℝ) (nhds x)) hg.continuousAt
  have heq : (fun s => ∫ y in a s..b s, g y) = fun s => F (b s) - F (a s) := by
    ext s
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 (a s)) (hg.intervalIntegrable (a s) (b s))
    dsimp only [F]
    linarith
  rw [heq]
  exact ((hF (b t)).comp t hb).fun_sub ((hF (a t)).comp t ha)

private lemma coneEnergy_hasDerivAt (u : ℝ → ℝ → ℝ) (x0 T t : ℝ)
    (_hT : 0 < T) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ s x : ℝ,
      deriv (fun r => deriv (fun q => u q x) r) s =
      deriv (fun z => deriv (fun w => u s w) z) x) :
    HasDerivAt (coneEnergy u x0 T)
      (-(1 / 2 : ℝ) *
        ((deriv (fun s => u s (x0 + (T - t))) t -
            deriv (fun z => u t z) (x0 + (T - t))) ^ 2 +
         (deriv (fun s => u s (x0 - (T - t))) t +
            deriv (fun z => u t z) (x0 - (T - t))) ^ 2)) t := by
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  have hU : ContDiff ℝ 2 U := hu
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hdU : ContDiff ℝ 1 (fderiv ℝ U) := (contDiff_succ_iff_fderiv.mp hU).2.2
  have hut_eq : ∀ s y, deriv (fun r => u r y) s = fderiv ℝ U (s, y) (1, 0) := by
    intro s y
    have hg : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    exact ((hU1.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt s hg).deriv
  have hux_eq : ∀ s y, deriv (fun z => u s z) y = fderiv ℝ U (s, y) (0, 1) := by
    intro s y
    have hg : HasDerivAt (fun z : ℝ => (s, z)) (0, 1) y :=
      (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
    exact ((hU1.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt y hg).deriv
  let ut : ℝ × ℝ → ℝ := fun p => fderiv ℝ U p (1, 0)
  let ux : ℝ × ℝ → ℝ := fun p => fderiv ℝ U p (0, 1)
  have hut_c1 : ContDiff ℝ 1 ut := hdU.clm_apply contDiff_const
  have hux_c1 : ContDiff ℝ 1 ux := hdU.clm_apply contDiff_const
  let F : ℝ × ℝ → ℝ := fun p => (ut p) ^ 2 + (ux p) ^ 2
  have hF_c1 : ContDiff ℝ 1 F := (hut_c1.pow 2).add (hux_c1.pow 2)
  let Ft : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (1, 0)
  have hFt_cont : Continuous Ft := (hF_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF_dt : ∀ s y, HasDerivAt (fun r => F (r, y)) (Ft (s, y)) s := by
    intro s y
    have hg : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    exact (hF_c1.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt s hg
  -- Schwarz symmetry: ∂_t u_x = ∂_x u_t
  have hschwarz : ∀ s y,
      fderiv ℝ ux (s, y) (1, 0) = fderiv ℝ ut (s, y) (0, 1) := by
    intro s y
    have hsym := (hU.contDiffAt (x := (s, y))).isSymmSndFDerivAt (by simp)
    have hsym_eq : fderiv ℝ (fderiv ℝ U) (s, y) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ U) (s, y) (0, 1) (1, 0) := hsym (1, 0) (0, 1)
    have h1 : fderiv ℝ ux (s, y) (1, 0) = fderiv ℝ (fderiv ℝ U) (s, y) (1, 0) (0, 1) := by
      have hhd := ((hdU.differentiable one_ne_zero (s, y)).hasFDerivAt).clm_apply
        (hasFDerivAt_const (0, 1) (s, y))
      simpa [ux] using congr_arg (fun L => L (1, 0)) hhd.fderiv
    have h2 : fderiv ℝ ut (s, y) (0, 1) = fderiv ℝ (fderiv ℝ U) (s, y) (0, 1) (1, 0) := by
      have hhd := ((hdU.differentiable one_ne_zero (s, y)).hasFDerivAt).clm_apply
        (hasFDerivAt_const (1, 0) (s, y))
      simpa [ut] using congr_arg (fun L => L (0, 1)) hhd.fderiv
    rw [h1, h2]
    exact hsym_eq
  -- Spatial flux derivative: ∂_y (2 ut ux) = Ft
  have hflux_deriv : ∀ y : ℝ,
      HasDerivAt (fun z => 2 * ut (t, z) * ux (t, z)) (Ft (t, y)) y := by
    intro y
    have hg_t : HasDerivAt (fun r : ℝ => (r, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hg_y : HasDerivAt (fun z : ℝ => (t, z)) (0, 1) y :=
      (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    have hut_t : HasDerivAt (fun r => ut (r, y)) (fderiv ℝ ut (t, y) (1, 0)) t := by
      simpa [Function.comp_def] using
        (hut_c1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t hg_t
    have hux_t : HasDerivAt (fun r => ux (r, y)) (fderiv ℝ ux (t, y) (1, 0)) t := by
      simpa [Function.comp_def] using
        (hux_c1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t hg_t
    have hut_y : HasDerivAt (fun z => ut (t, z)) (fderiv ℝ ut (t, y) (0, 1)) y :=
      (hut_c1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt y hg_y
    have hux_y : HasDerivAt (fun z => ux (t, z)) (fderiv ℝ ux (t, y) (0, 1)) y :=
      (hux_c1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt y hg_y
    have hFt_eq : Ft (t, y) = 2 * ut (t, y) * fderiv ℝ ut (t, y) (1, 0) +
        2 * ux (t, y) * fderiv ℝ ux (t, y) (1, 0) := by
      have h1 : HasDerivAt (fun r => (ut (r, y)) ^ 2 + (ux (r, y)) ^ 2)
          (2 * ut (t, y) * fderiv ℝ ut (t, y) (1, 0) +
           2 * ux (t, y) * fderiv ℝ ux (t, y) (1, 0)) t := by
        have h := (hut_t.pow 2).fun_add (hux_t.pow 2)
        refine h.congr_deriv ?_; ring
      exact (hF_dt t y).unique h1
    have hutt_eq : fderiv ℝ ut (t, y) (1, 0) = fderiv ℝ ux (t, y) (0, 1) := by
      have h1 : deriv (fun r => deriv (fun q => u q y) r) t = fderiv ℝ ut (t, y) (1, 0) := by
        have heq : (fun r => deriv (fun q => u q y) r) = fun r => ut (r, y) := funext fun r => hut_eq r y
        rw [heq]; exact hut_t.deriv
      have h2 : deriv (fun z => deriv (fun w => u t w) z) y = fderiv ℝ ux (t, y) (0, 1) := by
        have heq : (fun z => deriv (fun w => u t w) z) = fun z => ux (t, z) := funext fun z => hux_eq t z
        rw [heq]; exact hux_y.deriv
      rw [← h1, ← h2, hpde t y]
    have hres : HasDerivAt (fun z => 2 * ut (t, z) * ux (t, z))
        (2 * fderiv ℝ ut (t, y) (0, 1) * ux (t, y) +
         2 * ut (t, y) * fderiv ℝ ux (t, y) (0, 1)) y := by
      exact ((hut_y.const_mul 2).fun_mul hux_y).congr_deriv (by ring)
    convert hres using 1
    rw [hFt_eq, hutt_eq, hschwarz t y]; ring
  let a : ℝ → ℝ := fun s => x0 - (T - s)
  let b : ℝ → ℝ := fun s => x0 + (T - s)
  have ha : HasDerivAt a 1 t := by
    have : HasDerivAt (fun s => T - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub T
    simpa [a] using this.const_sub x0
  have hb : HasDerivAt b (-1) t := by
    have : HasDerivAt (fun s => T - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub T
    simpa [b] using this.const_add x0
  -- Differentiate I(s) = ∫ y in a s..b s, F (s, y) by splitting at b t, a t and using Leibniz
  have hI_deriv : HasDerivAt (fun s => ∫ y in a s..b s, F (s, y))
      (-(F (t, b t)) - F (t, a t) + ∫ y in a t..b t, Ft (t, y)) t := by
    -- Write ∫_{a s}^{b s} F(s, y) = ∫_{a s}^{a t} F(s, y) + ∫_{a t}^{b t} F(s, y) + ∫_{b t}^{b s} F(s, y)
    have hmid : HasDerivAt (fun s => ∫ y in a t..b t, F (s, y))
        (∫ y in a t..b t, Ft (t, y)) t := by
      have hK : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (min (a t) (b t)) (max (a t) (b t))) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFt_cont.continuousOn
      have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        (F := fun s y => F (s, y)) (F' := fun s y => Ft (s, y))
        (bound := fun _ => max M 0)
        (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
        (Filter.Eventually.of_forall fun s =>
          (hF_c1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF_c1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (a t) (b t))
        (hFt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y hy s hs => by
          have hs_mem : s ∈ Set.Icc (t - 1) (t + 1) := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; constructor <;> linarith
          have hy_mem : y ∈ Set.Icc (min (a t) (b t)) (max (a t) (b t)) :=
            Set.uIoc_subset_uIcc hy
          exact le_trans (hM (s, y) ⟨hs_mem, hy_mem⟩) (le_max_left _ _))
        (intervalIntegrable_const)
        (Filter.Eventually.of_forall fun y _ s _ => hF_dt s y)
      exact h.2
    have hside : ∀ (c : ℝ → ℝ) (c' : ℝ), HasDerivAt c c' t →
        HasDerivAt (fun s => ∫ y in c t..c s, F (s, y)) (F (t, c t) * c') t := by
      intro c c' hc
      have hsub : HasDerivAt (fun s => (∫ y in c t..c s, (F (s, y) - F (t, y)))) 0 t := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        have hK : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (c t - 1) (c t + 1)) :=
          isCompact_Icc.prod isCompact_Icc
        obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFt_cont.continuousOn
        have hMnn : 0 ≤ max M 0 := le_max_right _ _
        -- |∫_{c t}^{c (t+h)} (F(t+h, y) - F(t, y))| ≤ max M 0 * |h| * |c(t+h) - c t| = o(h)
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        have hc_tend : Filter.Tendsto (fun h => c (t + h) - c t) (nhds 0) (nhds 0) := by
          have hadd : Filter.Tendsto (fun h : ℝ => t + h) (nhds 0) (nhds t) := by
            simpa using (continuous_const_add t).continuousAt (x := (0 : ℝ)).tendsto
          simpa using (hc.continuousAt.tendsto.comp hadd).sub_const (c t)
        have hbound_ev : ∀ᶠ h : ℝ in nhds 0,
            |h| ≤ 1 ∧ |c (t + h) - c t| ≤ min 1 (ε / (max M 0 + 1)) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos,
            hc_tend.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < min 1 (ε / (max M 0 + 1))))]
            with h hh1 hh2
          change dist h 0 < 1 at hh1
          change dist (c (t + h) - c t) 0 < min 1 (ε / (max M 0 + 1)) at hh2
          rw [Real.dist_eq, sub_zero] at hh1 hh2
          exact ⟨hh1.le, hh2.le⟩
        filter_upwards [hbound_ev] with h ⟨hh1, hh2⟩
        simp only [sub_zero, smul_eq_mul, intervalIntegral.integral_same]
        have hpt : ∀ y ∈ Set.uIcc (c t) (c (t + h)),
            ‖F (t + h, y) - F (t, y)‖ ≤ max M 0 * |h| := by
          intro y hy
          have hy_mem : y ∈ Set.Icc (c t - 1) (c t + 1) := by
            have h1 : |c (t + h) - c t| ≤ 1 := le_trans hh2 (min_le_left _ _)
            rw [abs_le] at h1
            have : Set.uIcc (c t) (c (t + h)) ⊆ Set.Icc (c t - 1) (c t + 1) :=
              Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            exact this hy
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun s => F (s, y)) (f' := fun s => Ft (s, y))
            (s := Set.Icc (t - 1) (t + 1)) (C := max M 0)
            (fun s _ => (hF_dt s y).hasDerivWithinAt)
            (fun s hs => le_trans (hM (s, y) ⟨hs, hy_mem⟩) (le_max_left _ _))
            (convex_Icc _ _)
            (show t ∈ Set.Icc (t - 1) (t + 1) by constructor <;> linarith)
            (show t + h ∈ Set.Icc (t - 1) (t + 1) by rw [abs_le] at hh1; constructor <;> linarith)
          simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmv
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun y hy => hpt y (Set.uIoc_subset_uIcc hy))
        rw [show h * 0 = 0 from mul_zero h, sub_zero]
        calc ‖∫ y in c t..c (t + h), (F (t + h, y) - F (t, y))‖
            ≤ max M 0 * |h| * |c (t + h) - c t| := hint_le
          _ ≤ max M 0 * |h| * (ε / (max M 0 + 1)) :=
              mul_le_mul_of_nonneg_left (le_trans hh2 (min_le_right _ _)) (by positivity)
          _ ≤ ε * |h| := by
              have hdiv : max M 0 / (max M 0 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
              have : max M 0 * |h| * (ε / (max M 0 + 1)) = (max M 0 / (max M 0 + 1)) * (ε * |h|) := by ring
              rw [this]
              nlinarith [mul_nonneg hε.le (abs_nonneg h)]
          _ = ε * ‖h‖ := by simp [Real.norm_eq_abs]
      have hfix : HasDerivAt (fun s => ∫ y in c t..c s, F (t, y)) (F (t, c t) * c') t := by
        simpa using hasDerivAt_integral_both (fun y => F (t, y))
          (hF_c1.continuous.comp (continuous_const.prodMk continuous_id))
          (fun _ => c t) c 0 c' t (hasDerivAt_const t (c t)) hc
      have hcomb := hsub.fun_add hfix
      have heq : (fun s => (∫ y in c t..c s, (F (s, y) - F (t, y))) + ∫ y in c t..c s, F (t, y)) =
          fun s => ∫ y in c t..c s, F (s, y) := by
        ext s
        rw [← intervalIntegral.integral_add
          (f := fun y => F (s, y) - F (t, y)) (g := fun y => F (t, y))
          (((hF_c1.continuous.comp (continuous_const.prodMk continuous_id)).sub
            (hF_c1.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
          ((hF_c1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
        simp
      rw [heq] at hcomb
      simpa using hcomb
    have heq : (fun s => ∫ y in a s..b s, F (s, y)) =
        fun s => (∫ y in a t..b t, F (s, y)) + (∫ y in b t..b s, F (s, y)) -
          (∫ y in a t..a s, F (s, y)) := by
      ext s
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun y => F (s, y))
        ((hF_c1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (a t) (b t))
        ((hF_c1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (b t) (b s))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun y => F (s, y))
        ((hF_c1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (a t) (a s))
        ((hF_c1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (a s) (b s))
      linarith
    rw [heq]
    have hres := (hmid.fun_add (hside b (-1) hb)).fun_sub (hside a 1 ha)
    exact hres.congr_deriv (by ring)
  have hftc : ∫ y in a t..b t, Ft (t, y) =
      2 * ut (t, b t) * ux (t, b t) - 2 * ut (t, a t) * ux (t, a t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hflux_deriv y)
      ((hFt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (a t) (b t))
  have hE_eq : coneEnergy u x0 T = fun s => (1 / 2 : ℝ) * ∫ y in a s..b s, F (s, y) := by
    ext s
    unfold coneEnergy
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [F, ut, ux]
    rw [hut_eq s y, hux_eq s y]
  rw [hE_eq]
  have hfinal := hI_deriv.const_mul (1 / 2 : ℝ)
  refine hfinal.congr_deriv ?_
  rw [hftc]
  dsimp only [F, a, b, ut, ux]
  rw [hut_eq t (x0 + (T - t)), hux_eq t (x0 + (T - t)),
      hut_eq t (x0 - (T - t)), hux_eq t (x0 - (T - t))]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_214502.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Spectral mode propagator
    intro lam hlam
    by_cases h0 : lam = 0
    · subst h0
      have hw : waveMode 0 = id := by ext t; simp [waveMode]
      rw [hw]
      refine ⟨rfl, by simp, fun t => by simp, fun t => le_rfl⟩
    · have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
      have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hpos
      have hw : waveMode lam = fun t => Real.sin (t * Real.sqrt lam) / Real.sqrt lam := by
        ext t; simp [waveMode, h0]
      have hd1 : ∀ t : ℝ, HasDerivAt (waveMode lam) (Real.cos (t * Real.sqrt lam)) t := by
        intro t
        rw [hw]
        have hlin : HasDerivAt (fun s => s * Real.sqrt lam) (Real.sqrt lam) t := by
          simpa using (hasDerivAt_id t).mul_const (Real.sqrt lam)
        exact ((hlin.sin).div_const (Real.sqrt lam)).congr_deriv
          (mul_div_cancel_right₀ _ hsq_pos.ne')
      have hd2 : ∀ t : ℝ,
          HasDerivAt (deriv (waveMode lam)) (-Real.sqrt lam * Real.sin (t * Real.sqrt lam)) t := by
        intro t
        have heq : deriv (waveMode lam) = fun s => Real.cos (s * Real.sqrt lam) :=
          funext fun s => (hd1 s).deriv
        rw [heq]
        have hlin : HasDerivAt (fun s => s * Real.sqrt lam) (Real.sqrt lam) t := by
          simpa using (hasDerivAt_id t).mul_const (Real.sqrt lam)
        convert hlin.cos using 1
        ring
      refine ⟨by simp [waveMode, h0], (hd1 0).deriv.trans (by simp), ?_, ?_⟩
      · intro t
        rw [(hd2 t).deriv, hw]
        have hsq2 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hpos.le
        have hsimp : -Real.sqrt lam * Real.sin (t * Real.sqrt lam) +
            lam * (Real.sin (t * Real.sqrt lam) / Real.sqrt lam) =
            Real.sin (t * Real.sqrt lam) * (lam - Real.sqrt lam ^ 2) / Real.sqrt lam := by
          field_simp [hsq_pos.ne']; ring
        rw [hsimp, hsq2, sub_self, mul_zero, zero_div]
      · intro t
        rw [hw, abs_div, abs_of_pos hsq_pos]
        have hle := Real.abs_sin_le_abs (x := t * Real.sqrt lam)
        rw [abs_mul, abs_of_pos hsq_pos] at hle
        exact (div_le_iff₀ hsq_pos).mpr hle
  · -- (2a) Light-cone support of riesz1D
    intro t x y ht hne
    unfold riesz1D at hne
    by_cases h : |x - y| ≤ t
    · have : |x - y| ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using this
    · simp [h] at hne
  · -- (2b) Whole-line d'Alembert solution for C¹ datum
    intro f hf
    have hfc : Continuous f := hf.continuous
    have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
    have hdt : ∀ t x : ℝ,
        HasDerivAt (fun s => dalembert f s x) ((1 / 2 : ℝ) * (f (x + t) + f (x - t))) t := by
      intro t x
      have h := hasDerivAt_integral_both f hfc (fun s => x - s) (fun s => x + s) (-1) 1 t
        (by simpa using (hasDerivAt_id t).const_sub x)
        (by simpa using (hasDerivAt_id t).const_add x)
      unfold dalembert
      exact (h.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hdx : ∀ t x : ℝ,
        HasDerivAt (fun w => dalembert f t w) ((1 / 2 : ℝ) * (f (x + t) - f (x - t))) x := by
      intro t x
      have h := hasDerivAt_integral_both f hfc (fun w => w - t) (fun w => w + t) 1 1 x
        (by simpa using (hasDerivAt_id x).sub_const t)
        (by simpa using (hasDerivAt_id x).add_const t)
      unfold dalembert
      exact (h.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    refine ⟨fun x => by simp [dalembert], fun x => ?_, fun t x => ?_⟩
    · rw [(hdt 0 x).deriv]; simp; ring
    · have h1 : (fun s => deriv (fun r => dalembert f r x) s) =
          fun s => (1 / 2 : ℝ) * (f (x + s) + f (x - s)) := funext fun s => (hdt s x).deriv
      have h2 : (fun z => deriv (fun w => dalembert f t w) z) =
          fun z => (1 / 2 : ℝ) * (f (z + t) - f (z - t)) := funext fun z => (hdx t z).deriv
      rw [h1, h2]
      have hd_tt : HasDerivAt (fun s => (1 / 2 : ℝ) * (f (x + s) + f (x - s)))
          ((1 / 2 : ℝ) * (deriv f (x + t) - deriv f (x - t))) t := by
        have ha : HasDerivAt (fun s => f (x + s)) (deriv f (x + t)) t := by
          have h := (hfd (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
          simpa [Function.comp_def] using h
        have hb : HasDerivAt (fun s => f (x - s)) (-deriv f (x - t)) t := by
          have h := (hfd (x - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub x)
          simpa [Function.comp_def] using h
        exact ((ha.fun_add hb).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      have hd_xx : HasDerivAt (fun z => (1 / 2 : ℝ) * (f (z + t) - f (z - t)))
          ((1 / 2 : ℝ) * (deriv f (x + t) - deriv f (x - t))) x := by
        have ha : HasDerivAt (fun z => f (z + t)) (deriv f (x + t)) x := by
          have h := (hfd (x + t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)
          simpa [Function.comp_def] using h
        have hb : HasDerivAt (fun z => f (z - t)) (deriv f (x - t)) x := by
          have h := (hfd (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)
          simpa [Function.comp_def] using h
        exact ((ha.fun_sub hb).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      rw [hd_tt.deriv, hd_xx.deriv]
  · -- (3a) Half-line Dirichlet kernel vanishing & light-cone support
    intro t x y ht hx hy
    refine ⟨?_, ?_⟩
    · unfold rieszHalf1D riesz1D
      simp [abs_of_nonneg hy]
    · intro hne
      unfold rieszHalf1D riesz1D at hne
      by_cases h1 : |x - y| ≤ t
      · have : |x - y| ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs] using this
      · have h2 : ¬ x + y ≤ t := by
          intro hle
          have : |x - y| ≤ x + y := abs_le.mpr ⟨by linarith, by linarith⟩
          exact h1 (le_trans this hle)
        simp [h1, h2] at hne
  · -- (3b) Odd-extension Dirichlet half-line wave solution
    intro f hf hf0 hodd
    have hfc : Continuous f := hf.continuous
    have hodd_int : ∀ a : ℝ, ∫ y in (-a)..a, f y = 0 := by
      intro a
      have hcomp := intervalIntegral.integral_comp_neg f (a := -a) (b := a)
      simp only [neg_neg] at hcomp
      have hneg : ∫ y in (-a)..a, f (-y) = -(∫ y in (-a)..a, f y) := by
        simp_rw [hodd, intervalIntegral.integral_neg]
      linarith
    refine ⟨?_, fun x => by simp [dalembert], ?_, ?_⟩
    · intro t
      unfold dalembert
      simp [hodd_int t]
    · intro x
      have h := hasDerivAt_integral_both f hfc (fun s => x - s) (fun s => x + s) (-1) 1 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub x)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_add x)
      have hd : HasDerivAt (fun s => dalembert f s x) ((1 / 2 : ℝ) * (f (x + 0) + f (x - 0))) 0 := by
        unfold dalembert; exact (h.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      rw [hd.deriv]; simp; ring
    · intro t x
      refine ⟨rfl, fun ht hx => ?_⟩
      by_cases hle : t ≤ x
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      · push Not at hle
        rw [abs_of_neg (sub_neg.mpr hle)]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (f := f)
          (hfc.intervalIntegrable (x - t) (-(x - t)))
          (hfc.intervalIntegrable (-(x - t)) (x + t))
        have hzero : ∫ y in (x - t)..(-(x - t)), f y = 0 := by
          have := hodd_int (t - x)
          simpa [neg_sub] using this
        have hneg : -(x - t) = t - x := by ring
        rw [hzero, zero_add] at hsplit
        simpa [hneg] using hsplit
  · -- (4) Backward light-cone energy monotonicity and uniqueness
    intro u x0 T hT hu hpde
    refine ⟨fun t _ => coneEnergy_hasDerivAt u x0 T t hT hu hpde, ?_⟩
    intro hinit
    have hE0 : coneEnergy u x0 T 0 = 0 := by
      unfold coneEnergy
      have hzero : Set.EqOn (fun y => (deriv (fun s => u s y) 0) ^ 2 +
          (deriv (fun z => u 0 z) y) ^ 2) 0 (Set.uIcc (x0 - (T - 0)) (x0 + (T - 0))) := by
        intro y hy
        have hmem : y ∈ Set.Icc (x0 - T) (x0 + T) := by
          rw [Set.uIcc_of_le (by linarith)] at hy; simpa using hy
        have hdu_t : deriv (fun s => u s y) 0 = 0 := (hinit y hmem).2
        have hdu_x : deriv (fun z => u 0 z) y = 0 := by
          have hcont_dx : Continuous (fun z : ℝ => deriv (fun w => u 0 w) z) := by
            have h1 : ∀ z : ℝ, deriv (fun w => u 0 w) z =
                fderiv ℝ (Function.uncurry u) (0, z) ((0 : ℝ), (1 : ℝ)) := by
              intro z
              have hg : HasDerivAt (fun w : ℝ => ((0 : ℝ), w)) ((0 : ℝ), (1 : ℝ)) z :=
                (hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)
              exact ((hu.differentiable (by norm_num) ((0 : ℝ), z)).hasFDerivAt.comp_hasDerivAt z hg).deriv
            simp_rw [h1]
            exact ((hu.continuous_fderiv (by norm_num)).comp
              (continuous_const.prodMk continuous_id)).clm_apply continuous_const
          have hzero_ioo : ∀ z ∈ Set.Ioo (x0 - T) (x0 + T), deriv (fun w => u 0 w) z = 0 := by
            intro z hz
            have hev : (fun w => u 0 w) =ᶠ[nhds z] fun _ => 0 := by
              filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
              exact (hinit w ⟨hw.1.le, hw.2.le⟩).1
            exact (hev.hasDerivAt_iff.mpr (hasDerivAt_const z 0)).deriv
          have hcl : y ∈ closure (Set.Ioo (x0 - T) (x0 + T)) := by
            rw [closure_Ioo (by linarith : x0 - T ≠ x0 + T)]; exact hmem
          exact (isClosed_eq hcont_dx continuous_const).closure_subset_iff.mpr hzero_ioo hcl
        simp [hdu_t, hdu_x]
      simp only [sub_zero] at hzero ⊢
      have hz := (intervalIntegral.integral_congr (μ := volume) hzero).trans
        (intervalIntegral.integral_zero (μ := volume) (a := x0 - T) (b := x0 + T))
      rw [hz, mul_zero]
    have hE_le : ∀ t ∈ Set.Icc (0 : ℝ) T, coneEnergy u x0 T t ≤ 0 := by
      have hanti : AntitoneOn (coneEnergy u x0 T) (Set.Icc 0 T) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
          (fun t ht => (coneEnergy_hasDerivAt u x0 T t hT hu hpde).continuousAt.continuousWithinAt)
          (fun t ht => (coneEnergy_hasDerivAt u x0 T t hT hu hpde).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(coneEnergy_hasDerivAt u x0 T t hT hu hpde).deriv]
            nlinarith [sq_nonneg (deriv (fun s => u s (x0 + (T - t))) t -
                deriv (fun z => u t z) (x0 + (T - t))),
              sq_nonneg (deriv (fun s => u s (x0 - (T - t))) t +
                deriv (fun z => u t z) (x0 - (T - t)))])
      intro t ht
      calc coneEnergy u x0 T t ≤ coneEnergy u x0 T 0 := hanti ⟨le_rfl, hT.le⟩ ht ht.1
        _ = 0 := hE0
    have hut_cont : Continuous (fun p : ℝ × ℝ => deriv (fun s => u s p.2) p.1) := by
      have h1 : ∀ p : ℝ × ℝ, deriv (fun s => u s p.2) p.1 =
          fderiv ℝ (Function.uncurry u) p (1, 0) := by
        intro p
        have hg : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact ((hu.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 hg).deriv
      simp_rw [h1]
      exact (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hut_zero : ∀ t ∈ Set.Ico (0 : ℝ) T, deriv (fun s => u s x0) t = 0 := by
      intro t ht
      have hE_eq : coneEnergy u x0 T t = 0 :=
        le_antisymm (hE_le t ⟨ht.1, ht.2.le⟩) (by
          unfold coneEnergy
          refine mul_nonneg (by positivity) ?_
          exact intervalIntegral.integral_nonneg (by linarith [ht.2]) fun y _ =>
            add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hint0 : ∫ y in (x0 - (T - t))..(x0 + (T - t)),
          ((deriv (fun s => u s y) t) ^ 2 + (deriv (fun z => u t z) y) ^ 2) = 0 := by
        unfold coneEnergy at hE_eq; linarith
      let g : ℝ → ℝ := fun y =>
        (deriv (fun s => u s y) t) ^ 2 + (deriv (fun z => u t z) y) ^ 2
      have hg_cont : Continuous g := by
        have hdx_c : Continuous (fun y => deriv (fun z => u t z) y) := by
          have h1 : ∀ y, deriv (fun z => u t z) y = fderiv ℝ (Function.uncurry u) (t, y) (0, 1) := by
            intro y
            have hg' : HasDerivAt (fun z : ℝ => (t, z)) (0, 1) y :=
              (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
            exact ((hu.differentiable (by norm_num) (t, y)).hasFDerivAt.comp_hasDerivAt y hg').deriv
          simp_rw [h1]
          exact ((hu.continuous_fderiv (by norm_num)).comp
            (continuous_const.prodMk continuous_id)).clm_apply continuous_const
        exact ((hut_cont.comp (continuous_const.prodMk continuous_id)).pow 2).add (hdx_c.pow 2)
      have hgx0 : g x0 = 0 := by
        by_contra hne
        have hpos : 0 < g x0 := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne)
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
          (hg_cont.continuousAt.eventually (lt_mem_nhds (by linarith : g x0 / 2 < g x0)))
        set r : ℝ := min (T - t) (δ / 2)
        have hr : 0 < r := lt_min (sub_pos.mpr ht.2) (by linarith)
        have hge : (2 * r) * (g x0 / 2) ≤ ∫ y in (x0 - r)..(x0 + r), g y := by
          have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x0 - r ≤ x0 + r)
            (continuous_const.intervalIntegrable (x0 - r) (x0 + r))
            (hg_cont.intervalIntegrable (x0 - r) (x0 + r))
            (fun y hy => by
              have hd : dist y x0 < δ := by
                rw [Real.dist_eq, abs_lt]
                have hrδ : r ≤ δ / 2 := min_le_right _ _
                constructor <;> linarith [hy.1, hy.2]
              exact (hball hd).le)
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc, show (x0 + r) - (x0 - r) = 2 * r by ring] using this
        have hsplit : ∫ y in (x0 - (T - t))..(x0 + (T - t)), g y =
            (∫ y in (x0 - (T - t))..(x0 - r), g y) +
            (∫ y in (x0 - r)..(x0 + r), g y) +
            (∫ y in (x0 + r)..(x0 + (T - t)), g y) := by
          rw [intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := g)
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := g)
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
        have hrT : r ≤ T - t := min_le_left _ _
        have h1 : 0 ≤ ∫ y in (x0 - (T - t))..(x0 - r), g y :=
          intervalIntegral.integral_nonneg (by linarith) fun y _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
        have h3 : 0 ≤ ∫ y in (x0 + r)..(x0 + (T - t)), g y :=
          intervalIntegral.integral_nonneg (by linarith) fun y _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith [mul_pos (by linarith : 0 < 2 * r) (by linarith : 0 < g x0 / 2)]
      exact sq_eq_zero_iff.mp (by
        dsimp only [g] at hgx0
        nlinarith [sq_nonneg (deriv (fun s => u s x0) t), sq_nonneg (deriv (fun z => u t z) x0)])
    have hconst : ∀ t ∈ Set.Icc (0 : ℝ) T, u t x0 = u 0 x0 := by
      have hut_all : ∀ t ∈ Set.Icc (0 : ℝ) T, deriv (fun s => u s x0) t = 0 := by
        intro t ht
        have hcl : t ∈ closure (Set.Ico (0 : ℝ) T) := by
          rw [closure_Ico hT.ne]; exact ht
        exact (isClosed_eq (hut_cont.comp (continuous_id.prodMk continuous_const)) continuous_const).closure_subset_iff.mpr
          hut_zero hcl
      have hu_diff : Differentiable ℝ (fun s => u s x0) :=
        (hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
      intro t ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hu_diff s).hasDerivAt)
        ((hut_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t)
      have hz : ∫ s in (0 : ℝ)..t, deriv (fun r => u r x0) s = 0 := by
        refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le ht.1] at hs
        exact hut_all s ⟨hs.1, le_trans hs.2 ht.2⟩
      linarith
    have hu0 : u 0 x0 = 0 := (hinit x0 ⟨by linarith, by linarith⟩).1
    exact (hconst T ⟨hT.le, le_rfl⟩).trans hu0
