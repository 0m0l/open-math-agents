import OMAStatements.S_arxiv_2501_15026
import Mathlib

open MeasureTheory Metric Set OMA.S_arxiv_2501_15026

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d4744ce6064bd9c3c6132a8b23aa30d67f27300/proofs/mo-452695.lean#L261-L377 (via LTS Wiki)
private lemma integral_ball_eq_polar {n : ℕ}
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) {R : ℝ} (hR : 0 < R) (hc : Continuous g) :
    (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, g z) =
      ∫ r in Set.Ioo (0 : ℝ) R, r ^ n *
        ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          g (r • ω.1) ∂(MeasureTheory.volume.toSphere) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have : Nontrivial E := ⟨⟨WithLp.toLp 2 (fun _ => 1), 0, by
    intro h; have := congrArg (fun v : E => v 0) h; simp at this⟩⟩
  have hdim : Module.finrank ℝ E - 1 = n := by simp [E]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb : MeasurableEmbedding (homeomorphUnitSphereProd E) :=
    (homeomorphUnitSphereProd E).measurableEmbedding
  have hstep1 : (∫ z in Metric.ball (0 : E) R, g z) =
      ∫ z : ({(0 : E)}ᶜ : Set E), (Metric.ball (0 : E) R).indicator g z.1
        ∂((volume : Measure E).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl
      (fun z => (Metric.ball (0 : E) R).indicator g z),
      restrict_compl_singleton, integral_indicator measurableSet_ball]
  have hstep2 : (∫ z : ({(0 : E)}ᶜ : Set E), (Metric.ball (0 : E) R).indicator g z.1
        ∂((volume : Measure E).comap Subtype.val)) =
      ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ),
        (univ ×ˢ Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator
          (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1)) p
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow n)) := by
    have hcomp := hmp.integral_comp hemb
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
        (univ ×ˢ Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator
          (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1)) p)
    rw [hdim] at hcomp
    rw [← hcomp]
    congr 1 with z
    by_cases hz : z.1 ∈ Metric.ball (0 : E) R
    · rw [indicator_of_mem hz, indicator_of_mem]
      · congr 1
        calc z.1 = ((homeomorphUnitSphereProd E).symm (homeomorphUnitSphereProd E z)).1 := by
              rw [Homeomorph.symm_apply_apply]
          _ = (homeomorphUnitSphereProd E z).2.1 • (homeomorphUnitSphereProd E z).1.1 :=
              homeomorphUnitSphereProd_symm_apply_coe E (homeomorphUnitSphereProd E z)
      · refine ⟨mem_univ _, Set.mem_Iio.mpr (Subtype.coe_lt_coe.mp ?_)⟩
        rw [homeomorphUnitSphereProd_apply_snd_coe E z]
        exact mem_ball_zero_iff.mp hz
    · rw [indicator_of_notMem hz, indicator_of_notMem]
      intro h
      have hlt : (homeomorphUnitSphereProd E z).2 < ⟨R, hR⟩ := h.2
      exact hz (mem_ball_zero_iff.mpr (by
        rw [← homeomorphUnitSphereProd_apply_snd_coe E z]
        exact Subtype.coe_lt_coe.mpr hlt))
  rw [hstep1, hstep2, integral_indicator (MeasurableSet.univ.prod measurableSet_Iio)]
  have hcont_p : Continuous (fun p : Ioi (0 : ℝ) × sphere (0 : E) 1 => g (p.1.1 • p.2.1)) :=
    hc.comp ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))
  have hbound : ∃ C : ℝ, ∀ p ∈ Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) ×ˢ (univ : Set (sphere (0 : E) 1)),
      ‖g (p.1.1 • p.2.1)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_closedBall (0 : E) R |>.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, fun p hp => hC (p.1.1 • p.2.1) ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos p.1.2]
    have hnorm1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    rw [hnorm1, mul_one]
    exact hp.1.le
  obtain ⟨C, hC⟩ := hbound
  have hmeas_fin : (Measure.volumeIoiPow n |>.prod (volume : Measure E).toSphere)
      (Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) ×ˢ (univ : Set (sphere (0 : E) 1))) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by
      rw [Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  have hint_prod : IntegrableOn (fun p : Ioi (0 : ℝ) × sphere (0 : E) 1 => g (p.1.1 • p.2.1))
      (Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) ×ˢ (univ : Set (sphere (0 : E) 1)))
      ((Measure.volumeIoiPow n).prod (volume : Measure E).toSphere) :=
    IntegrableOn.of_bound hmeas_fin hcont_p.aestronglyMeasurable C
      (ae_restrict_of_forall_mem (measurableSet_Iio.prod MeasurableSet.univ) hC)
  have hswap := setIntegral_prod_swap
    (μ := (volume : Measure E).toSphere) (ν := Measure.volumeIoiPow n)
    (univ : Set (sphere (0 : E) 1)) (Iio (⟨R, hR⟩ : Ioi (0 : ℝ)))
    (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1))
  rw [← hswap]
  change (∫ p in Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) ×ˢ (univ : Set (sphere (0 : E) 1)),
    g (p.1.1 • p.2.1) ∂(Measure.volumeIoiPow n).prod (volume : Measure E).toSphere) = _
  rw [setIntegral_prod _ hint_prod]
  let H : ℝ → ℝ := fun r => ∫ ω : sphere (0 : E) 1, g (r • ω.1) ∂(volume : Measure E).toSphere
  have hH_eq : ∫ r in Iio (⟨R, hR⟩ : Ioi (0 : ℝ)),
      (∫ ω in (univ : Set (sphere (0 : E) 1)), g (r.1 • ω.1) ∂(volume : Measure E).toSphere)
      ∂Measure.volumeIoiPow n =
      ∫ r in Iio (⟨R, hR⟩ : Ioi (0 : ℝ)), H r.1 ∂Measure.volumeIoiPow n := by
    refine setIntegral_congr_fun measurableSet_Iio fun r _ => ?_
    simp [H]
  rw [hH_eq, ← integral_indicator measurableSet_Iio]
  have hwd : ∫ r : Ioi (0 : ℝ), (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator (fun r => H r.1) r
      ∂Measure.volumeIoiPow n =
      ∫ r : Ioi (0 : ℝ), Real.toNNReal (r.1 ^ n) •
        (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator (fun r => H r.1) r
      ∂(volume.comap Subtype.val) := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    exact (measurable_subtype_coe.pow_const n).real_toNNReal
  have hsub_ind : (fun r : Ioi (0 : ℝ) =>
      Real.toNNReal (r.1 ^ n) •
        (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator (fun r => H r.1) r) =
      fun r : Ioi (0 : ℝ) => Real.toNNReal (r.1 ^ n) • (Iio R).indicator H r.1 := by
    ext r
    by_cases h1 : r.1 < R
    · have h2 : r < ⟨R, hR⟩ := Subtype.coe_lt_coe.mp h1
      simp [indicator, mem_Iio, h1, h2]
    · have h2 : ¬ r < ⟨R, hR⟩ := fun h => h1 (Subtype.coe_lt_coe.mpr h)
      simp [indicator, mem_Iio, h1, h2]
  rw [hwd, hsub_ind, integral_subtype_comap measurableSet_Ioi fun r : ℝ =>
    Real.toNNReal (r ^ n) • (Iio R).indicator H r]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr0 : 0 < r
  · by_cases hrR : r < R
    · simp only [indicator, mem_Ioi, mem_Iio, mem_Ioo, hr0, hrR, and_self, ↓reduceIte,
        NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hr0.le n)]
      rfl
    · simp [hr0, hrR]
  · simp [hr0]

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15026.main := by
  intro n R hR
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z => deflection (n + 1) R ‖z‖
  have hc : Continuous g := by
    unfold g deflection
    fun_prop
  change (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, g x) = _
  rw [integral_ball_eq_polar g hR hc]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g (r • ω.1)
        ∂(MeasureTheory.volume.toSphere)) =
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ *
        deflection (n + 1) R r := by
    intro r hr
    have hconst : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        g (r • ω.1) = deflection (n + 1) R r := by
      intro ω
      simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        mem_sphere_zero_iff_norm.mp ω.2, mul_one]
    simp_rw [hconst, integral_const, smul_eq_mul]
  calc
    (∫ r in Set.Ioo (0 : ℝ) R, r ^ n *
        ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          g (r • ω.1) ∂(MeasureTheory.volume.toSphere))
      = ∫ r in Set.Ioo (0 : ℝ) R,
          (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ *
            (r ^ n * deflection (n + 1) R r) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [hinner r hr]
          ring
    _ = (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ *
          ∫ r in Set.Ioo (0 : ℝ) R, r ^ n * deflection (n + 1) R r := by
          rw [integral_const_mul]
    _ = (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ *
          (R ^ (n + 5) / (((n : ℝ) + 1) ^ 2 * (n + 3) ^ 2 * (n + 5))) := by
          congr 1
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
          have hfun : (fun r : ℝ => r ^ n * deflection (n + 1) R r) =
              fun r : ℝ => (R ^ 4 * r ^ n - 2 * R ^ 2 * r ^ (n + 2) + r ^ (n + 4)) /
                (8 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
            ext r
            simp only [deflection, Nat.cast_add, Nat.cast_one]
            ring
          rw [hfun, intervalIntegral.integral_div]
          have h1 : IntervalIntegrable (fun r : ℝ => R ^ 4 * r ^ n) volume 0 R :=
            (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 R
          have h2 : IntervalIntegrable (fun r : ℝ => 2 * R ^ 2 * r ^ (n + 2)) volume 0 R :=
            (continuous_const.mul (continuous_pow (n + 2))).intervalIntegrable 0 R
          have h3 : IntervalIntegrable (fun r : ℝ => r ^ (n + 4)) volume 0 R :=
            (continuous_pow (n + 4)).intervalIntegrable 0 R
          rw [intervalIntegral.integral_add (h1.sub h2) h3,
            intervalIntegral.integral_sub h1 h2,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul,
            integral_pow, integral_pow, integral_pow]
          simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
          push_cast
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
          have hn5 : (n : ℝ) + 5 ≠ 0 := by positivity
          field_simp
          ring
