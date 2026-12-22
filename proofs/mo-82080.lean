import OMAStatements.S_mo_82080

open OMA.S_mo_82080
open Filter MeasureTheory Polynomial
open scoped ENNReal Topology

namespace OMA.P_mo_82080

noncomputable def g (q : Ambient) : ℂ := q.2.2 - Complex.exp q.1

noncomputable def h (q : Ambient) : ℂ := q.1 - q.2.2 + Complex.exp q.1

noncomputable def logNormSqSum (f₁ f₂ : Ambient → ℂ) (q : Ambient) : EReal :=
  ENNReal.log (ENNReal.ofReal (‖f₁ q‖ ^ 2 + ‖f₂ q‖ ^ 2))

noncomputable def u (q : Ambient) : EReal := logNormSqSum (fun q => q.2.1) g q

noncomputable def v (q : Ambient) : EReal := logNormSqSum (fun q => q.2.1) h q

noncomputable def polyX : Coordinates := Polynomial.X

noncomputable def polyY : Coordinates := Polynomial.C (Polynomial.C Polynomial.X)

noncomputable def algX : AlgLocal :=
  IsLocalization.mk' AlgLocal polyX (1 : pointIdeal.primeCompl)

noncomputable def algXY : AlgLocal :=
  IsLocalization.mk' AlgLocal (polyX * polyY) (1 : pointIdeal.primeCompl)

noncomputable def targetIdeal : Ideal AlgLocal := Ideal.span {algX}

/-! Part 1: Plurisubharmonicity -/

lemma ereal_max_toReal (x y : ℝ) : (max (x : EReal) (y : EReal)).toReal = max x y := by
  by_cases h : x ≤ y
  · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), EReal.toReal_coe, max_eq_right h]
  · rw [max_eq_left (EReal.coe_le_coe_iff.mpr (le_of_not_ge h)), EReal.toReal_coe,
      max_eq_left (le_of_not_ge h)]

lemma cauchy_schwarz_two (a b c d : ℂ) :
    ‖starRingEnd ℂ a * c + starRingEnd ℂ b * d‖ ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖starRingEnd ℂ a * c + starRingEnd ℂ b * d‖ ≤ ‖a‖ * ‖c‖ + ‖b‖ * ‖d‖ := by
    calc ‖starRingEnd ℂ a * c + starRingEnd ℂ b * d‖
        ≤ ‖starRingEnd ℂ a * c‖ + ‖starRingEnd ℂ b * d‖ := norm_add_le _ _
      _ = ‖a‖ * ‖c‖ + ‖b‖ * ‖d‖ := by simp [norm_mul]
  have h2 : (‖starRingEnd ℂ a * c + starRingEnd ℂ b * d‖) ^ 2 ≤ (‖a‖ * ‖c‖ + ‖b‖ * ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ * ‖d‖ - ‖b‖ * ‖c‖)]

lemma locallySubmean_logNormSqSum {φ ψ : ℂ → ℂ}
    (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ) :
    LocallySubmean (fun z => ENNReal.log (ENNReal.ofReal (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2))) := by
  intro c
  set M : ℝ := ‖φ c‖ ^ 2 + ‖ψ c‖ ^ 2
  by_cases hM : M = 0
  · refine ⟨1, zero_lt_one, fun r _ _ => ?_⟩
    dsimp only
    have : ENNReal.log (ENNReal.ofReal (‖φ c‖ ^ 2 + ‖ψ c‖ ^ 2)) = ⊥ := by
      simp [M, hM]
    rw [this]
    exact bot_le
  · have hM_pos : 0 < M := lt_of_le_of_ne (by positivity) (Ne.symm hM)
    set F : ℂ → ℂ := fun z => starRingEnd ℂ (φ c) * φ z + starRingEnd ℂ (ψ c) * ψ z
    have hF_diff : Differentiable ℂ F :=
      ((differentiable_const _).mul hφ).add ((differentiable_const _).mul hψ)
    have hFc : F c = (M : ℂ) := by
      simp only [F, M, Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow]
    have hF_re_cont : Continuous (fun z => (F z).re) :=
      Complex.continuous_re.comp hF_diff.continuous
    have hF_re_pos_c : 0 < (F c).re := by
      rw [hFc, Complex.ofReal_re]
      exact hM_pos
    have h_nhds : {z : ℂ | 0 < (F z).re} ∈ 𝓝 c :=
      (isOpen_lt continuous_const hF_re_cont).mem_nhds hF_re_pos_c
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp h_nhds
    refine ⟨δ / 2, half_pos hδ_pos, fun r hr_pos hr_lt => ?_⟩
    have hsub_closed : Metric.closedBall c |r| ⊆ Metric.ball c δ := by
      rw [abs_of_pos hr_pos]
      exact Metric.closedBall_subset_ball (by linarith)
    have hF_slit : ∀ z ∈ Metric.closedBall c |r|, F z ∈ Complex.slitPlane := fun z hz =>
      Or.inl (hδ_ball (hsub_closed hz))
    have hF_ne : ∀ z ∈ Metric.closedBall c |r|, F z ≠ 0 := fun z hz =>
      Complex.slitPlane_ne_zero (hF_slit z hz)
    have hlogF_diff : DifferentiableOn ℂ (Complex.log ∘ F) (Metric.closedBall c |r|) := fun z hz =>
      ((Complex.differentiableAt_log (hF_slit z hz)).comp z (hF_diff z)).differentiableWithinAt
    have hlogF_dcc : DiffContOnCl ℂ (Complex.log ∘ F) (Metric.ball c |r|) :=
      ⟨hlogF_diff.mono Metric.ball_subset_closedBall,
        hlogF_diff.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have havg_C : Real.circleAverage (Complex.log ∘ F) c r = Complex.log (F c) :=
      hlogF_dcc.circleAverage
    have hlogF_ci : CircleIntegrable (Complex.log ∘ F) c r := by
      have hcont := hlogF_diff.continuousOn.mono Metric.sphere_subset_closedBall
      rw [abs_of_pos hr_pos] at hcont
      exact hcont.circleIntegrable hr_pos.le
    have havg_R : Real.circleAverage (fun z => Real.log ‖F z‖) c r = Real.log M := by
      have hre := Complex.reCLM.circleAverage_comp_comm hlogF_ci
      have hfun : (Complex.reCLM ∘ (Complex.log ∘ F)) = fun z => Real.log ‖F z‖ := by
        ext z
        simp [Complex.log_re]
      rw [hfun, havg_C, hFc] at hre
      rw [hre]
      simp [Complex.log_re, abs_of_pos hM_pos]
    dsimp only
    rw [ENNReal.log_ofReal_of_pos hM_pos]
    refine le_iInf fun n => ?_
    rw [EReal.coe_le_coe_iff]
    have h_pos_sphere : ∀ z ∈ Metric.sphere c |r|, 0 < ‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2 := by
      intro z hz
      have hFz_pos : 0 < ‖F z‖ := norm_pos_iff.mpr (hF_ne z (Metric.sphere_subset_closedBall hz))
      have hcs : ‖F z‖ ^ 2 ≤ M * (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2) :=
        cauchy_schwarz_two (φ c) (ψ c) (φ z) (ψ z)
      by_contra hle
      push_neg at hle
      have : ‖F z‖ ^ 2 ≤ 0 := le_trans hcs (mul_nonpos_of_nonneg_of_nonpos hM_pos.le hle)
      nlinarith [sq_pos_of_pos hFz_pos]
    have h_le_sphere : ∀ z ∈ Metric.sphere c |r|,
        2 * Real.log ‖F z‖ - Real.log M ≤
          (max (ENNReal.log (ENNReal.ofReal (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2))) (-(n : ℝ) : EReal)).toReal := by
      intro z hz
      have hz_pos : 0 < ‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2 := h_pos_sphere z hz
      have hFz_pos : 0 < ‖F z‖ := norm_pos_iff.mpr (hF_ne z (Metric.sphere_subset_closedBall hz))
      have hcs : ‖F z‖ ^ 2 ≤ M * (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2) :=
        cauchy_schwarz_two (φ c) (ψ c) (φ z) (ψ z)
      have hlog_le : 2 * Real.log ‖F z‖ ≤ Real.log M + Real.log (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2) := by
        calc 2 * Real.log ‖F z‖
            = Real.log (‖F z‖ ^ 2) := by rw [Real.log_pow]; ring
          _ ≤ Real.log (M * (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2)) :=
              Real.log_le_log (sq_pos_of_pos hFz_pos) hcs
          _ = Real.log M + Real.log (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2) :=
              Real.log_mul hM_pos.ne' hz_pos.ne'
      have hmax_ge : Real.log (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2) ≤
          (max (ENNReal.log (ENNReal.ofReal (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2))) (-(n : ℝ) : EReal)).toReal := by
        rw [ENNReal.log_ofReal_of_pos hz_pos, ← EReal.coe_neg, ereal_max_toReal]
        exact le_max_left _ _
      linarith
    have hci_lhs : CircleIntegrable (fun z => 2 * Real.log ‖F z‖ - Real.log M) c r := by
      have hcont : ContinuousOn (fun z => 2 * Real.log ‖F z‖ - Real.log M) (Metric.sphere c |r|) := by
        refine ((continuousOn_const.mul ?_).sub continuousOn_const)
        exact ContinuousOn.log (hF_diff.continuous.norm.continuousOn)
          (fun z hz => norm_ne_zero_iff.mpr (hF_ne z (Metric.sphere_subset_closedBall hz)))
      rw [abs_of_pos hr_pos] at hcont
      exact hcont.circleIntegrable hr_pos.le
    have hci_rhs : CircleIntegrable
        (fun z => (max (ENNReal.log (ENNReal.ofReal (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2))) (-(n : ℝ) : EReal)).toReal)
        c r := by
      have hcont : ContinuousOn
          (fun z => max (Real.log (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2)) (-(n : ℝ))) (Metric.sphere c |r|) := by
        have hsum_cont : Continuous (fun z => ‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2) :=
          (hφ.continuous.norm.pow 2).add (hψ.continuous.norm.pow 2)
        exact (hsum_cont.continuousOn.log (fun z hz => (h_pos_sphere z hz).ne')).sup continuousOn_const
      have hcongr : Set.EqOn
          (fun z => max (Real.log (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2)) (-(n : ℝ)))
          (fun z => (max (ENNReal.log (ENNReal.ofReal (‖φ z‖ ^ 2 + ‖ψ z‖ ^ 2))) (-(n : ℝ) : EReal)).toReal)
          (Metric.sphere c |r|) := by
        intro z hz
        dsimp only
        rw [ENNReal.log_ofReal_of_pos (h_pos_sphere z hz), ← EReal.coe_neg, ereal_max_toReal]
      have hcont' := hcont.congr hcongr.symm
      rw [abs_of_pos hr_pos] at hcont'
      exact hcont'.circleIntegrable hr_pos.le
    have hmono := Real.circleAverage_mono hci_lhs hci_rhs h_le_sphere
    have hlhs_val : Real.circleAverage (fun z => 2 * Real.log ‖F z‖ - Real.log M) c r = Real.log M := by
      have hci_log2 : CircleIntegrable (fun z => (2 : ℝ) • Real.log ‖F z‖) c r := by
        have hcont : ContinuousOn (fun z => (2 : ℝ) • Real.log ‖F z‖) (Metric.sphere c |r|) :=
          (ContinuousOn.log hF_diff.continuous.norm.continuousOn
            (fun z hz => norm_ne_zero_iff.mpr (hF_ne z (Metric.sphere_subset_closedBall hz)))).const_smul (2 : ℝ)
        rw [abs_of_pos hr_pos] at hcont
        exact hcont.circleIntegrable hr_pos.le
      have hsub : (fun z => 2 * Real.log ‖F z‖ - Real.log M) =
          (fun z => (2 : ℝ) • Real.log ‖F z‖ + (-Real.log M)) := by
        ext z; simp [sub_eq_add_neg]
      rw [hsub, Real.circleAverage_fun_add hci_log2 (circleIntegrable_const _ _ _),
        Real.circleAverage_fun_smul, Real.circleAverage_const, havg_R]
      simp [smul_eq_mul]
      ring
    linarith

lemma plurisubharmonic_logNormSqSum {f₁ f₂ : Ambient → ℂ}
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    (hf₁_line : ∀ p v : Ambient, Differentiable ℂ (fun z : ℂ => f₁ (p + z • v)))
    (hf₂_line : ∀ p v : Ambient, Differentiable ℂ (fun z : ℂ => f₂ (p + z • v))) :
    Plurisubharmonic (logNormSqSum f₁ f₂) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Continuous (logNormSqSum f₁ f₂) :=
      ENNReal.continuous_log.comp
        (ENNReal.continuous_ofReal.comp ((hf₁_cont.norm.pow 2).add (hf₂_cont.norm.pow 2)))
    exact hcont.upperSemicontinuous
  · intro x
    simp only [logNormSqSum, ENNReal.log_ofReal]
    split_ifs <;> simp
  · intro p v
    exact locallySubmean_logNormSqSum (hf₁_line p v) (hf₂_line p v)

lemma plurisubharmonic_u : Plurisubharmonic u := by
  apply plurisubharmonic_logNormSqSum
  · exact continuous_fst.comp continuous_snd
  · exact (continuous_snd.comp continuous_snd).sub (Complex.continuous_exp.comp continuous_fst)
  · intro p v
    change Differentiable ℂ (fun z : ℂ => p.2.1 + z * v.2.1)
    exact (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  · intro p v
    change Differentiable ℂ (fun z : ℂ => (p.2.2 + z * v.2.2) - Complex.exp (p.1 + z * v.1))
    exact ((differentiable_const _).add (differentiable_id.mul (differentiable_const _))).sub
      (Complex.differentiable_exp.comp
        ((differentiable_const _).add (differentiable_id.mul (differentiable_const _))))

lemma plurisubharmonic_v : Plurisubharmonic v := by
  apply plurisubharmonic_logNormSqSum
  · exact continuous_fst.comp continuous_snd
  · exact (continuous_fst.sub (continuous_snd.comp continuous_snd)).add
      (Complex.continuous_exp.comp continuous_fst)
  · intro p v
    change Differentiable ℂ (fun z : ℂ => p.2.1 + z * v.2.1)
    exact (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  · intro p v
    change Differentiable ℂ
      (fun z : ℂ => (p.1 + z * v.1) - (p.2.2 + z * v.2.2) + Complex.exp (p.1 + z * v.1))
    exact (((differentiable_const _).add (differentiable_id.mul (differentiable_const _))).sub
      ((differentiable_const _).add (differentiable_id.mul (differentiable_const _)))).add
      (Complex.differentiable_exp.comp
        ((differentiable_const _).add (differentiable_id.mul (differentiable_const _))))

/-! Part 2: 1D Complex Integrals via Polar Coordinates -/

lemma lintegral_inv_sq_add_norm_sq_sq (a : ℝ) (ha : 0 < a) :
    ∫⁻ w : ℂ, (ENNReal.ofReal (a ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹ = ENNReal.ofReal (Real.pi / a ^ 2) := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  simp only [smul_eq_mul, Complex.norm_polarCoord_symm, sq_abs]
  rw [polarCoord_target, Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod]
  · have hfactor : ∀ r ∈ Set.Ioi (0 : ℝ),
        ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * (ENNReal.ofReal (a ^ 2 + r ^ 2) ^ 2)⁻¹ =
        ENNReal.ofReal (r / (a ^ 2 + r ^ 2) ^ 2) * ENNReal.ofReal (2 * Real.pi) := by
      intro r hr
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      congr 1
      · have hpos : 0 < a ^ 2 + r ^ 2 := by positivity
        rw [← ENNReal.ofReal_pow hpos.le, ← ENNReal.ofReal_inv_of_pos (pow_pos hpos 2),
          ← ENNReal.ofReal_mul (le_of_lt hr), div_eq_mul_inv]
      · congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hfactor, lintegral_mul_const]
    · have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun t : ℝ => -(2 * (a ^ 2 + t ^ 2))⁻¹) (r / (a ^ 2 + r ^ 2) ^ 2) r := by
        intro r _
        have hpos : 2 * (a ^ 2 + r ^ 2) ≠ 0 := by positivity
        have hpos2 : a ^ 2 + r ^ 2 ≠ 0 := by positivity
        have h1 : HasDerivAt (fun t : ℝ => 2 * (a ^ 2 + t ^ 2)) (4 * r) r := by
          have := ((hasDerivAt_pow 2 r).const_add (a ^ 2)).const_mul 2
          exact this.congr_deriv (by norm_num; ring)
        have h2 := (h1.inv hpos).neg
        exact h2.congr_deriv (by field_simp [hpos, hpos2]; ring)
      have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r / (a ^ 2 + r ^ 2) ^ 2 := fun r hr => by
        have : 0 < r := hr
        positivity
      have htend : Tendsto (fun t : ℝ => -(2 * (a ^ 2 + t ^ 2))⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => 2 * (a ^ 2 + t ^ 2)) atTop atTop := by
          refine Filter.Tendsto.const_mul_atTop zero_lt_two ?_
          exact Filter.tendsto_atTop_add_const_left _ (a ^ 2) (tendsto_pow_atTop (n := 2) (by norm_num))
        simpa using (tendsto_inv_atTop_zero.comp h1).neg
      have hint_eq := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
      have hint_able := integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
      have hlint : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / (a ^ 2 + r ^ 2) ^ 2) =
          ENNReal.ofReal (1 / (2 * a ^ 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_able
          (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg), hint_eq]
        congr 1
        ring
      rw [hlint, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · exact ENNReal.measurable_ofReal.comp
        (measurable_id.div ((measurable_const.add (measurable_id.pow_const 2)).pow_const 2))
  · exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.add (measurable_fst.pow_const 2))).pow_const 2).inv).aemeasurable

lemma lintegral_inv_norm_ball_lt_top :
    ∫⁻ w in Metric.ball (0 : ℂ) 1, (ENNReal.ofReal ‖w‖)⁻¹ < ⊤ := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  simp only [smul_eq_mul]
  have hle : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 * Set.indicator (Metric.ball (0 : ℂ) 1)
        (fun w => (ENNReal.ofReal ‖w‖)⁻¹) (Complex.polarCoord.symm p) ≤
      Set.indicator (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) (fun _ => (1 : ℝ≥0∞)) p := by
    intro p hp
    rw [polarCoord_target] at hp
    have hp1 : 0 < p.1 := hp.1
    by_cases hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1
    · rw [Set.indicator_of_mem hmem]
      simp only [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
        abs_of_pos hp1] at hmem ⊢
      have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hmem⟩, hp.2⟩
      rw [Set.indicator_of_mem hp_mem, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp1).ne'
        ENNReal.ofReal_ne_top]
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      exact zero_le
  calc ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * Set.indicator (Metric.ball (0 : ℂ) 1)
          (fun w => (ENNReal.ofReal ‖w‖)⁻¹) (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target,
          Set.indicator (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) (fun _ => (1 : ℝ≥0∞)) p :=
        setLIntegral_mono_ae' (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo)
          (ae_of_all _ hle)
    _ ≤ ∫⁻ p, Set.indicator (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)
          (fun _ => (1 : ℝ≥0∞)) p := setLIntegral_le_lintegral _ _
    _ = volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), setLIntegral_one]
    _ < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma lintegral_inv_norm_sq_ball_eq_top (r : ℝ) (hr : 0 < r) :
    ∫⁻ w in Metric.ball (0 : ℂ) r, (ENNReal.ofReal (‖w‖ ^ 2))⁻¹ = ⊤ := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  simp only [smul_eq_mul]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  set ε : ℝ := r * Real.exp (-(M : ℝ))
  have hε_pos : 0 < ε := mul_pos hr (Real.exp_pos _)
  have hε_le : ε ≤ r := by
    have : Real.exp (-(M : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr M.coe_nonneg)
    nlinarith
  have hsub : Set.Ioo ε r ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono (fun t ht => lt_trans hε_pos ht.1) Set.Subset.rfl
  have hmeas_int : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1⁻¹) :=
    ENNReal.measurable_ofReal.comp measurable_fst.inv
  have heq : ∀ p ∈ Set.Ioo ε r ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * Set.indicator (Metric.ball (0 : ℂ) r)
        (fun w => (ENNReal.ofReal (‖w‖ ^ 2))⁻¹) (Complex.polarCoord.symm p) =
      ENNReal.ofReal p.1⁻¹ := by
    intro p hp
    have hp1_pos : 0 < p.1 := lt_trans hε_pos hp.1.1
    have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r := by
      simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hp1_pos, hp.1.2]
    rw [Set.indicator_of_mem hmem, Complex.norm_polarCoord_symm, sq_abs,
      ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hp1_pos), ← ENNReal.ofReal_mul hp1_pos.le]
    congr 1
    field_simp
  have hprod : ∫⁻ p in Set.Ioo ε r ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1⁻¹ =
      (∫⁻ t in Set.Ioo ε r, ENNReal.ofReal t⁻¹) * ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas_int.aemeasurable]
    have h1 : ∀ t ∈ Set.Ioo ε r,
        ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal t⁻¹ =
          ENNReal.ofReal t⁻¹ * ENNReal.ofReal (2 * Real.pi) := by
      intro t _
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_mul_const]
    exact ENNReal.measurable_ofReal.comp measurable_id.inv
  have hlog : ∫⁻ t in Set.Ioo ε r, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (M : ℝ) := by
    have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc ε r) :=
      continuousOn_inv₀.mono (fun t ht => (lt_of_lt_of_le hε_pos ht.1).ne')
    have hint_able : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioo ε r) :=
      (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_able
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => inv_nonneg.mpr (lt_trans hε_pos ht.1).le)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε_le,
      integral_inv_of_pos hε_pos hr]
    congr 1
    have : r / ε = Real.exp (M : ℝ) := by
      simp only [ε]
      rw [Real.exp_neg, div_mul_eq_div_div, div_self hr.ne', div_inv_eq_mul, one_mul]
    rw [this, Real.log_exp]
  have h2pi_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.pi) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
  calc (M : ℝ≥0∞)
      = ENNReal.ofReal (M : ℝ) * 1 := by simp
    _ ≤ ENNReal.ofReal (M : ℝ) * ENNReal.ofReal (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left h2pi_ge_one zero_le
    _ = ∫⁻ p in Set.Ioo ε r ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1⁻¹ := by
        rw [hprod, hlog]
    _ = ∫⁻ p in Set.Ioo ε r ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * Set.indicator (Metric.ball (0 : ℂ) r)
            (fun w => (ENNReal.ofReal (‖w‖ ^ 2))⁻¹) (Complex.polarCoord.symm p) :=
        (setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) heq).symm
    _ ≤ ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 * Set.indicator (Metric.ball (0 : ℂ) r)
            (fun w => (ENNReal.ofReal (‖w‖ ^ 2))⁻¹) (Complex.polarCoord.symm p) :=
        lintegral_mono_set hsub

lemma volume_ball_complex (c : ℂ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hshift : volume (Metric.ball c r) = volume (Metric.ball (0 : ℂ) r) := by
    have : Metric.ball c r = (fun w => w + (-c)) ⁻¹' Metric.ball (0 : ℂ) r := by
      ext w; simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
    rw [this, MeasureTheory.measure_preimage_add_right]
  rw [hshift, ← setLIntegral_one, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  simp only [smul_eq_mul]
  have heq : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 * Set.indicator (Metric.ball (0 : ℂ) r) (fun _ => (1 : ℝ≥0∞))
        (Complex.polarCoord.symm p) =
      Set.indicator (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi)
        (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p := by
    intro p hp
    rw [polarCoord_target] at hp
    have hp1 : 0 < p.1 := hp.1
    by_cases hmem : p.1 < r
    · have h1 : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r := by
        simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hp1, hmem]
      have h2 : p ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hmem⟩, hp.2⟩
      rw [Set.indicator_of_mem h1, mul_one, Set.indicator_of_mem h2]
    · have h1 : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) r := by
        simp [Metric.mem_ball, Complex.norm_polarCoord_symm, abs_of_pos hp1, hmem]
      have h2 : p ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun hx => hmem hx.1.2
      rw [Set.indicator_of_notMem h1, mul_zero, Set.indicator_of_notMem h2]
  rw [setLIntegral_congr_fun (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo) heq,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_left.mpr (by rw [polarCoord_target]; exact Set.prod_mono (fun t ht => ht.1) Set.Subset.rfl),
    Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod]
  · have h1 : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal t =
          ENNReal.ofReal t * ENNReal.ofReal (2 * Real.pi) := by
      intro t _
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_mul_const]
    · have hint : ∫⁻ t in Set.Ioo (0 : ℝ) r, ENNReal.ofReal t = ENNReal.ofReal (r ^ 2 / 2) := by
        have hint_able : IntegrableOn (fun t : ℝ => t) (Set.Ioo 0 r) :=
          (continuousOn_id.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint_able
          (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => ht.1.le)),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
          integral_id]
        congr 1; ring
      rw [hint, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · exact ENNReal.measurable_ofReal.comp measurable_id
  · exact (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable

/-! Part 3: Transcendence of `c * y + exp y` -/

lemma eval_poly_tendsto_zero_imp (q : Polynomial ℂ)
    (hq : Tendsto (fun t : ℝ => q.eval (t : ℂ)) atTop (𝓝 0)) : q = 0 := by
  by_contra hq0
  set d : ℕ := q.natDegree
  have hlead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have h1 : Tendsto (fun t : ℝ => q.eval (t : ℂ) / ((t : ℂ) ^ d)) atTop (𝓝 q.leadingCoeff) := by
    have hev : (fun t : ℝ => q.eval (t : ℂ) / ((t : ℂ) ^ d)) =ᶠ[atTop]
        (fun t : ℝ => q.leadingCoeff +
          ∑ i ∈ Finset.range d, q.coeff i * ((t : ℂ) ^ (d - i))⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, add_div,
        mul_div_cancel_right₀ _ (pow_ne_zero d htC), Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      have hpow : (t : ℂ) ^ d = (t : ℂ) ^ i * (t : ℂ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid.le]
      rw [hpow]
      field_simp [pow_ne_zero i htC, pow_ne_zero (d - i) htC]
    rw [tendsto_congr' hev]
    have hsum : Tendsto (fun t : ℝ => ∑ i ∈ Finset.range d, q.coeff i * ((t : ℂ) ^ (d - i))⁻¹)
        atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range d)]
      refine tendsto_finset_sum _ fun i hi => ?_
      have hpos : 0 < d - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
      have hnorm : Tendsto (fun t : ℝ => ‖((t : ℂ) ^ (d - i))⁻¹‖) atTop (𝓝 0) := by
        have : (fun t : ℝ => ‖((t : ℂ) ^ (d - i))⁻¹‖) =ᶠ[atTop] (fun t : ℝ => (t ^ (d - i))⁻¹) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          simp [norm_inv, norm_pow, abs_of_pos ht]
        rw [tendsto_congr' this]
        exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hpos.ne')
      have hinv : Tendsto (fun t : ℝ => ((t : ℂ) ^ (d - i))⁻¹) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      simpa using tendsto_const_nhds.mul hinv
    simpa using tendsto_const_nhds.add hsum
  have h2 : Tendsto (fun t : ℝ => q.eval (t : ℂ) / ((t : ℂ) ^ d)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun t : ℝ => ‖q.eval (t : ℂ) / ((t : ℂ) ^ d)‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => ‖q.eval (t : ℂ)‖) ?_
        (tendsto_zero_iff_norm_tendsto_zero.mp hq)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ ht)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  exact hlead (tendsto_nhds_unique h1 h2)

lemma tendsto_eval_mul_exp_neg_nat_zero (q : Polynomial ℂ) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun t : ℝ => q.eval (t : ℂ) * Complex.exp (-((m : ℝ) * (t : ℂ)))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖q.eval (t : ℂ) * Complex.exp (-((m : ℝ) * (t : ℂ)))‖ ≤
        ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ * (t ^ j * Real.exp (-t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, Polynomial.eval_eq_sum_range]
    have hexp_norm : ‖Complex.exp (-((m : ℝ) * (t : ℂ)))‖ = Real.exp (-(m : ℝ) * t) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, neg_mul]
    rw [hexp_norm]
    have hexp_le : Real.exp (-(m : ℝ) * t) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    calc ‖∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * (t : ℂ) ^ j‖ * Real.exp (-(m : ℝ) * t)
        ≤ (∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j * (t : ℂ) ^ j‖) * Real.exp (-t) := by
          gcongr
          exact norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ * (t ^ j * Real.exp (-t)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]
          ring
  have hsum_zero : Tendsto
      (fun t : ℝ => ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ * (t ^ j * Real.exp (-t)))
      atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range (q.natDegree + 1))]
    refine tendsto_finset_sum _ fun j _ => ?_
    simpa using tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hsum_zero

lemma evalYZ_linear_add_exp_eq_zero_imp (c : ℂ) (p : YZPolynomials)
    (hp : ∀ y : ℂ, evalYZ y (c * y + Complex.exp y) p = 0) : p = 0 := by
  by_contra hp0
  set n : ℕ := p.natDegree
  have hcn : p.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  set α : ℝ → ℂ := fun t => c * (t : ℂ) * Complex.exp (-(t : ℂ)) + 1
  have hα_tendsto : Tendsto α atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ => c * (t : ℂ) * Complex.exp (-(t : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hev : (fun t : ℝ => ‖c * (t : ℂ) * Complex.exp (-(t : ℂ))‖) =ᶠ[atTop]
          (fun t : ℝ => ‖c‖ * (t ^ 1 * Real.exp (-t))) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp]
        simp [pow_one, mul_assoc]
      rw [tendsto_congr' hev]
      simpa using tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    simpa [α] using h0.add tendsto_const_nhds
  have heq : ∀ t : ℝ, (p.coeff n).eval (t : ℂ) * (α t) ^ n =
      - ∑ k ∈ Finset.range n,
          (p.coeff k).eval (t : ℂ) * (α t) ^ k * Complex.exp (-(((n - k : ℕ) : ℝ) * (t : ℂ))) := by
    intro t
    have h0 := hp (t : ℂ)
    rw [evalYZ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range] at h0
    have hmul : (∑ k ∈ Finset.range (n + 1),
        (p.coeff k).eval (t : ℂ) * (c * (t : ℂ) + Complex.exp (t : ℂ)) ^ k) *
        Complex.exp (-((n : ℝ) * (t : ℂ))) = 0 := by
      simpa [Polynomial.coe_evalRingHom] using congrArg (· * Complex.exp (-((n : ℝ) * (t : ℂ)))) h0
    rw [Finset.sum_mul, Finset.sum_range_succ] at hmul
    have hterm : ∀ k ≤ n,
        (p.coeff k).eval (t : ℂ) * (c * (t : ℂ) + Complex.exp (t : ℂ)) ^ k *
          Complex.exp (-((n : ℝ) * (t : ℂ))) =
        (p.coeff k).eval (t : ℂ) * (α t) ^ k * Complex.exp (-(((n - k : ℕ) : ℝ) * (t : ℂ))) := by
      intro k hk
      have hfactor : (c * (t : ℂ) + Complex.exp (t : ℂ)) * Complex.exp (-(t : ℂ)) = α t := by
        simp only [α, add_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hexp_split : Complex.exp (-((n : ℝ) * (t : ℂ))) =
          (Complex.exp (-(t : ℂ))) ^ k * Complex.exp (-(((n - k : ℕ) : ℝ) * (t : ℂ))) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        have hnk : (n : ℂ) = (k : ℂ) + ((n - k : ℕ) : ℂ) := by
          exact_mod_cast (Nat.add_sub_of_le hk).symm
        push_cast [hnk]
        ring
      rw [hexp_split]
      calc (p.coeff k).eval (t : ℂ) * (c * (t : ℂ) + Complex.exp (t : ℂ)) ^ k *
            ((Complex.exp (-(t : ℂ))) ^ k * Complex.exp (-(((n - k : ℕ) : ℝ) * (t : ℂ))))
          = (p.coeff k).eval (t : ℂ) *
              ((c * (t : ℂ) + Complex.exp (t : ℂ)) * Complex.exp (-(t : ℂ))) ^ k *
              Complex.exp (-(((n - k : ℕ) : ℝ) * (t : ℂ))) := by
            rw [mul_pow]; ring
        _ = (p.coeff k).eval (t : ℂ) * (α t) ^ k *
              Complex.exp (-(((n - k : ℕ) : ℝ) * (t : ℂ))) := by
            rw [hfactor]
    have hlast := hterm n le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, Complex.ofReal_zero, zero_mul, neg_zero,
      Complex.exp_zero, mul_one] at hlast
    rw [hlast] at hmul
    have hsum_eq : ∑ k ∈ Finset.range n,
        (p.coeff k).eval (t : ℂ) * (c * (t : ℂ) + Complex.exp (t : ℂ)) ^ k *
          Complex.exp (-((n : ℝ) * (t : ℂ))) =
        ∑ k ∈ Finset.range n,
          (p.coeff k).eval (t : ℂ) * (α t) ^ k * Complex.exp (-(((n - k : ℕ) : ℝ) * (t : ℂ))) :=
      Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk).le
    rw [hsum_eq] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  have hrhs_zero : Tendsto (fun t : ℝ => (p.coeff n).eval (t : ℂ) * (α t) ^ n) atTop (𝓝 0) := by
    simp_rw [heq]
    have hsum : Tendsto (fun t : ℝ => ∑ k ∈ Finset.range n,
        (p.coeff k).eval (t : ℂ) * (α t) ^ k * Complex.exp (-(((n - k : ℕ) : ℝ) * (t : ℂ))))
        atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range n)]
      refine tendsto_finset_sum _ fun k hk => ?_
      have hpos : 0 < n - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
      have h1 := tendsto_eval_mul_exp_neg_nat_zero (p.coeff k) hpos
      have h2 := hα_tendsto.pow k
      have h3 := h1.mul h2
      simp only [zero_mul] at h3
      convert h3 using 1
      ext t; ring
    simpa using hsum.neg
  have hcn_zero : Tendsto (fun t : ℝ => (p.coeff n).eval (t : ℂ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ => ((α t) ^ n)⁻¹) atTop (𝓝 (1 : ℂ)) := by
      simpa using (hα_tendsto.pow n).inv₀ (by norm_num)
    have hmul := hrhs_zero.mul hpow
    simp only [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [(hα_tendsto.pow n).eventually_ne (by simp : (1 : ℂ) ^ n ≠ 0)] with t ht
    simp [mul_assoc, mul_inv_cancel₀ ht]
  exact hcn (eval_poly_tendsto_zero_imp (p.coeff n) hcn_zero)

/-! Part 4: Contraction Characterization for `u` and `v` -/

lemma evalYZ_differentiable (p : YZPolynomials) {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) :
    Differentiable ℂ (fun y : ℂ => evalYZ y (φ y) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun y : ℂ => evalYZ y (φ y) (p + q)) =
        (fun y : ℂ => evalYZ y (φ y) p + evalYZ y (φ y) q) := by
      ext y; simp [map_add]
    rw [hadd]
    exact hp.add hq
  | monomial n a =>
    have hfun : (fun y : ℂ => evalYZ y (φ y) (Polynomial.monomial n a)) =
        (fun y : ℂ => a.eval y * (φ y) ^ n) := by
      ext y
      simp [evalYZ, Polynomial.eval₂_monomial]
    rw [hfun]
    exact a.differentiable.mul (hφ.pow n)

lemma evalYZ_continuous (a : YZPolynomials) :
    Continuous (fun q : Ambient => evalYZ q.1 q.2.2 a) := by
  induction a using Polynomial.induction_on' with
  | add b c hb hc =>
    have hadd : (fun q : Ambient => evalYZ q.1 q.2.2 (b + c)) =
        (fun q : Ambient => evalYZ q.1 q.2.2 b + evalYZ q.1 q.2.2 c) := by
      ext q; simp [map_add]
    rw [hadd]
    exact hb.add hc
  | monomial m b =>
    have hfun2 : (fun q : Ambient => evalYZ q.1 q.2.2 (Polynomial.monomial m b)) =
        (fun q : Ambient => b.eval q.1 * q.2.2 ^ m) := by
      ext q
      simp [evalYZ, Polynomial.eval₂_monomial]
    rw [hfun2]
    exact (b.continuous.comp continuous_fst).mul ((continuous_snd.comp continuous_snd).pow m)

lemma evalCoordinates_continuous (p : Coordinates) :
    Continuous (fun q : Ambient => evalCoordinates q p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun x : Ambient => evalCoordinates x (p + q)) =
        (fun x : Ambient => evalCoordinates x p + evalCoordinates x q) := by
      ext x; simp [map_add]
    rw [hadd]
    exact hp.add hq
  | monomial n a =>
    have hfun : (fun q : Ambient => evalCoordinates q (Polynomial.monomial n a)) =
        (fun q : Ambient => evalYZ q.1 q.2.2 a * q.2.1 ^ n) := by
      ext q
      simp [evalCoordinates, Polynomial.eval₂_monomial]
    rw [hfun]
    exact (evalYZ_continuous a).mul ((continuous_fst.comp continuous_snd).pow n)

lemma weightDensity_logNormSqSum {f₁ f₂ : Ambient → ℂ} (F : Ambient → ℂ) (q : Ambient) :
    weightDensity (logNormSqSum f₁ f₂) F q =
      ENNReal.ofReal (‖F q‖ ^ 2) * (ENNReal.ofReal (‖f₁ q‖ ^ 2 + ‖f₂ q‖ ^ 2) ^ 2)⁻¹ := by
  unfold weightDensity logNormSqSum
  have hexp : EReal.exp (2 * ENNReal.log (ENNReal.ofReal (‖f₁ q‖ ^ 2 + ‖f₂ q‖ ^ 2))) =
      ENNReal.ofReal (‖f₁ q‖ ^ 2 + ‖f₂ q‖ ^ 2) ^ 2 := by
    have h2 : (2 : EReal) = ((2 : ℕ) : EReal) := by norm_num
    rw [h2, EReal.exp_nmul, ENNReal.exp_log]
  rw [hexp]

lemma contractedByFractions_eq_targetIdeal {φ : ℂ → ℂ}
    (hφ_diff : Differentiable ℂ φ) (hφ0 : φ 0 = 1)
    (hφ_trans : ∀ p : YZPolynomials, (∀ y : ℂ, evalYZ y (φ y) p = 0) → p = 0) :
    contractedByFractions (logNormSqSum (fun q => q.2.1) (fun q => q.2.2 - φ q.1)) =
      (targetIdeal : Set AlgLocal) := by
  set w : Ambient → EReal := logNormSqSum (fun q => q.2.1) (fun q => q.2.2 - φ q.1)
  ext a
  constructor
  · rintro ⟨p, d, rfl, s, hs, hfin⟩
    change IsLocalization.mk' AlgLocal p d ∈ targetIdeal
    by_cases hp0 : p.coeff 0 = 0
    · have hdvd : polyX ∣ p := by
        rw [polyX, Polynomial.X_dvd_iff]
        exact hp0
      obtain ⟨r, rfl⟩ := hdvd
      have hmk : IsLocalization.mk' AlgLocal (polyX * r) d =
          IsLocalization.mk' AlgLocal r d * algX := by
        rw [algX, ← IsLocalization.mk'_mul AlgLocal, mul_one, mul_comm]
      rw [hmk, targetIdeal, Ideal.mem_span_singleton]
      exact ⟨IsLocalization.mk' AlgLocal r d, mul_comm _ _⟩
    · exfalso
      have hd_ne : evalCoordinates center d ≠ 0 := d.2
      have hd_cont : Continuous (fun q : Ambient => evalCoordinates q d) :=
        evalCoordinates_continuous d
      have hs_open : {q : Ambient | evalCoordinates q d ≠ 0} ∈ 𝓝 center :=
        (isOpen_ne.preimage hd_cont).mem_nhds hd_ne
      have hboth : s ∩ {q : Ambient | evalCoordinates q d ≠ 0} ∈ 𝓝 center :=
        Filter.inter_mem hs hs_open
      rw [nhds_prod_eq, nhds_prod_eq] at hboth
      obtain ⟨t₁, ht₁, t₂₃, ht₂₃, hsub1⟩ := Filter.mem_prod_iff.mp hboth
      obtain ⟨t₂, ht₂, t₃, ht₃, hsub2⟩ := Filter.mem_prod_iff.mp ht₂₃
      obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp ht₁
      obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.mem_nhds_iff.mp ht₂
      obtain ⟨ε₃, hε₃_pos, hε₃⟩ := Metric.mem_nhds_iff.mp ht₃
      set ε : ℝ := min ε₁ (min ε₂ ε₃)
      have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos)
      have hbox_sub : Metric.ball (0 : ℂ) ε ×ˢ (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (1 : ℂ) ε) ⊆
          s ∩ {q : Ambient | evalCoordinates q d ≠ 0} := by
        intro q hq
        refine hsub1 ⟨hε₁ (Metric.ball_subset_ball (min_le_left _ _) hq.1), ?_⟩
        exact hsub2 ⟨hε₂ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.2.1),
          hε₃ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hq.2.2)⟩
      have hφ_cont : ContinuousAt φ 0 := hφ_diff.continuous.continuousAt
      have hφ_ball : φ ⁻¹' Metric.ball (1 : ℂ) (ε / 2) ∈ 𝓝 (0 : ℂ) := by
        rw [← hφ0]
        exact hφ_cont (Metric.ball_mem_nhds (φ 0) (half_pos hε_pos))
      obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hφ_ball
      set ρ : ℝ := min ε η
      have hρ_pos : 0 < ρ := lt_min hε_pos hη_pos
      have hex_y0 : ∃ y0 ∈ Metric.ball (0 : ℂ) ρ, evalYZ y0 (φ y0) (p.coeff 0) ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hana : AnalyticOnNhd ℂ (fun y => evalYZ y (φ y) (p.coeff 0)) Set.univ :=
          Complex.analyticOnNhd_univ_iff_differentiable.mpr (evalYZ_differentiable (p.coeff 0) hφ_diff)
        have hev : (fun y => evalYZ y (φ y) (p.coeff 0)) =ᶠ[𝓝 (0 : ℂ)] 0 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρ_pos) hall
        have hzero : ∀ y : ℂ, evalYZ y (φ y) (p.coeff 0) = 0 := fun y =>
          hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) hev (Set.mem_univ y)
        exact hp0 (hφ_trans (p.coeff 0) hzero)
      obtain ⟨y0, hy0_mem, hy0_ne⟩ := hex_y0
      set q0 : Ambient := (y0, (0, φ y0))
      have hq0_box : q0 ∈ Metric.ball (0 : ℂ) ε ×ˢ (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (1 : ℂ) ε) := by
        refine ⟨Metric.ball_subset_ball (min_le_left _ _) hy0_mem,
          Metric.mem_ball_self hε_pos, ?_⟩
        exact Metric.ball_subset_ball (by linarith) (hη (Metric.ball_subset_ball (min_le_right _ _) hy0_mem))
      have hd_q0 : evalCoordinates q0 d ≠ 0 := (hbox_sub hq0_box).2
      have hp_q0 : evalCoordinates q0 p ≠ 0 := by
        have : evalCoordinates q0 p = evalYZ y0 (φ y0) (p.coeff 0) := by
          simp [q0, evalCoordinates, Polynomial.eval₂_at_zero]
        rw [this]
        exact hy0_ne
      set F : Ambient → ℂ := fun q => evalCoordinates q p / evalCoordinates q d
      have hFq0_pos : 0 < ‖F q0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hp_q0 hd_q0))
      set c : ℝ := ‖F q0‖ ^ 2 / 2
      have hc_pos : 0 < c := half_pos hFq0_pos
      have hF_cont_at : ContinuousAt (fun q => ‖F q‖ ^ 2) q0 :=
        (((evalCoordinates_continuous p).continuousAt.div
          (evalCoordinates_continuous d).continuousAt hd_q0).norm).pow 2
      have hF_nhds : {q : Ambient | c < ‖F q‖ ^ 2} ∈ 𝓝 q0 :=
        hF_cont_at.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hFq0_pos))
      have hbox_open : IsOpen (Metric.ball (0 : ℂ) ε ×ˢ (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (1 : ℂ) ε)) :=
        Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
      have hq0_nhds : (Metric.ball (0 : ℂ) ε ×ˢ (Metric.ball (0 : ℂ) ε ×ˢ Metric.ball (1 : ℂ) ε)) ∩
          {q : Ambient | c < ‖F q‖ ^ 2} ∈ 𝓝 q0 :=
        Filter.inter_mem (hbox_open.mem_nhds hq0_box) hF_nhds
      rw [nhds_prod_eq, nhds_prod_eq] at hq0_nhds
      obtain ⟨u₁, hu₁, u₂₃, hu₂₃, hsub_q1⟩ := Filter.mem_prod_iff.mp hq0_nhds
      obtain ⟨u₂, hu₂, u₃, hu₃, hsub_q2⟩ := Filter.mem_prod_iff.mp hu₂₃
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hu₁
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hu₂
      obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhds_iff.mp hu₃
      set δ : ℝ := min δ₁ (min δ₂ δ₃)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
      have hP_sub : Metric.ball y0 δ ×ˢ (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (φ y0) δ) ⊆
          s ∩ {q : Ambient | c < ‖F q‖ ^ 2} := by
        intro q hq
        have hmem := hsub_q1 ⟨hδ₁ (Metric.ball_subset_ball (min_le_left _ _) hq.1),
          hsub_q2 ⟨hδ₂ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.2.1),
            hδ₃ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hq.2.2)⟩⟩
        exact ⟨(hbox_sub hmem.1).1, hmem.2⟩
      have hφ_cont_y0 : ContinuousAt φ y0 := hφ_diff.continuous.continuousAt
      obtain ⟨σ, hσ_pos, hσ⟩ := Metric.mem_nhds_iff.mp
        (hφ_cont_y0 (Metric.ball_mem_nhds (φ y0) (half_pos hδ_pos)))
      set r0 : ℝ := min (δ / 2) σ
      have hr0_pos : 0 < r0 := lt_min (half_pos hδ_pos) hσ_pos
      have hmeas_wd : Measurable (weightDensity w F) := by
        have hF_meas : Measurable F :=
          (evalCoordinates_continuous p).measurable.div (evalCoordinates_continuous d).measurable
        have hw_meas : Measurable w :=
          (ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp
            (((continuous_fst.comp continuous_snd).norm.pow 2).add
              (((continuous_snd.comp continuous_snd).sub
                (hφ_diff.continuous.comp continuous_fst)).norm.pow 2)))).measurable
        exact (ENNReal.measurable_ofReal.comp (hF_meas.norm.pow_const 2)).mul
          ((EReal.measurable_exp.comp (measurable_const.mul hw_meas)).inv)
      have htop : ∫⁻ q in Metric.ball y0 r0 ×ˢ (Metric.ball (0 : ℂ) r0 ×ˢ Metric.ball (φ y0) δ),
          weightDensity w F q = ⊤ := by
        rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas_wd.aemeasurable]
        have hinner_top : ∀ y ∈ Metric.ball y0 r0,
            ∫⁻ p2 in Metric.ball (0 : ℂ) r0 ×ˢ Metric.ball (φ y0) δ,
              weightDensity w F (y, p2) = ⊤ := by
          intro y hy
          have hφy_dist : dist (φ y) (φ y0) < δ / 2 :=
            hσ (Metric.ball_subset_ball (min_le_right _ _) hy)
          have hmeas_wd_y : Measurable (fun p2 : ℂ × ℂ => weightDensity w F (y, p2)) :=
            hmeas_wd.comp (measurable_const.prodMk measurable_id)
          rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas_wd_y.aemeasurable]
          have hae_ne : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℂ) r0)), x ≠ 0 :=
            ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
          have hle_x : ∫⁻ x in Metric.ball (0 : ℂ) r0,
                ENNReal.ofReal (c * Real.pi / 4) * (ENNReal.ofReal (‖x‖ ^ 2))⁻¹ ≤
              ∫⁻ x in Metric.ball (0 : ℂ) r0,
                ∫⁻ z in Metric.ball (φ y0) δ, weightDensity w F (y, (x, z)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_ball, hae_ne] with x hx hx0
            have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
            have hx_lt : ‖x‖ < δ / 2 := by
              have : ‖x‖ < r0 := by simpa [Metric.mem_ball] using hx
              exact lt_of_lt_of_le this (min_le_left _ _)
            have hball_sub : Metric.ball (φ y) ‖x‖ ⊆ Metric.ball (φ y0) δ := by
              intro z hz
              rw [Metric.mem_ball] at hz ⊢
              calc dist z (φ y0) ≤ dist z (φ y) + dist (φ y) (φ y0) := dist_triangle _ _ _
                _ < ‖x‖ + δ / 2 := add_lt_add hz hφy_dist
                _ < δ := by linarith
            have hpoint : ∀ z ∈ Metric.ball (φ y) ‖x‖,
                ENNReal.ofReal (c / (4 * ‖x‖ ^ 4)) ≤ weightDensity w F (y, (x, z)) := by
              intro z hz
              have hq_mem : (y, (x, z)) ∈ Metric.ball y0 δ ×ˢ (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (φ y0) δ) :=
                ⟨Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_le_self hδ_pos.le)) hy,
                  Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_le_self hδ_pos.le)) hx,
                  hball_sub hz⟩
              have hFc : c < ‖F (y, (x, z))‖ ^ 2 := (hP_sub hq_mem).2
              have hz_dist : ‖z - φ y‖ < ‖x‖ := by
                simpa [Metric.mem_ball, dist_eq_norm] using hz
              have hden_le : (‖x‖ ^ 2 + ‖z - φ y‖ ^ 2) ^ 2 ≤ 4 * ‖x‖ ^ 4 := by
                have h1 : ‖z - φ y‖ ^ 2 ≤ ‖x‖ ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hz_dist.le 2
                nlinarith [sq_nonneg ‖x‖]
              have hden_pos : 0 < (‖x‖ ^ 2 + ‖z - φ y‖ ^ 2) ^ 2 := by positivity
              rw [weightDensity_logNormSqSum, ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_mul (sq_nonneg _),
                ← div_eq_mul_inv]
              exact ENNReal.ofReal_le_ofReal (div_le_div₀ (by positivity) hFc.le hden_pos hden_le)
            calc ENNReal.ofReal (c * Real.pi / 4) * (ENNReal.ofReal (‖x‖ ^ 2))⁻¹
                = ENNReal.ofReal (c / (4 * ‖x‖ ^ 4)) * ENNReal.ofReal (Real.pi * ‖x‖ ^ 2) := by
                  rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hx_pos),
                    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; field_simp
              _ = ∫⁻ _ in Metric.ball (φ y) ‖x‖, ENNReal.ofReal (c / (4 * ‖x‖ ^ 4)) := by
                  rw [setLIntegral_const, volume_ball_complex (φ y) hx_pos]
              _ ≤ ∫⁻ z in Metric.ball (φ y) ‖x‖, weightDensity w F (y, (x, z)) :=
                  setLIntegral_mono' measurableSet_ball hpoint
              _ ≤ ∫⁻ z in Metric.ball (φ y0) δ, weightDensity w F (y, (x, z)) :=
                  lintegral_mono_set hball_sub
          have hconst_top : ∫⁻ x in Metric.ball (0 : ℂ) r0,
              ENNReal.ofReal (c * Real.pi / 4) * (ENNReal.ofReal (‖x‖ ^ 2))⁻¹ = ⊤ := by
            rw [lintegral_const_mul, lintegral_inv_norm_sq_ball_eq_top r0 hr0_pos,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
            exact (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const 2)).inv
          rw [hconst_top] at hle_x
          exact top_unique hle_x
        rw [setLIntegral_congr_fun measurableSet_ball hinner_top, setLIntegral_const,
          volume_ball_complex y0 hr0_pos,
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      have hsub_s : Metric.ball y0 r0 ×ˢ (Metric.ball (0 : ℂ) r0 ×ˢ Metric.ball (φ y0) δ) ⊆ s := by
        intro q hq
        exact (hP_sub ⟨Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_le_self hδ_pos.le)) hq.1,
          Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_le_self hδ_pos.le)) hq.2.1,
          hq.2.2⟩).1
      have : ∫⁻ q in s, weightDensity w F q = ⊤ :=
        top_unique (htop ▸ lintegral_mono_set hsub_s)
      exact hfin this
  · intro ha
    rw [SetLike.mem_coe, targetIdeal, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    obtain ⟨⟨r, d⟩, rfl⟩ := IsLocalization.mk'_surjective pointIdeal.primeCompl b
    refine ⟨polyX * r, d, ?_, ?_⟩
    · rw [algX, ← IsLocalization.mk'_mul AlgLocal, one_mul]
    · set F : Ambient → ℂ := fun q => evalCoordinates q (polyX * r) / evalCoordinates q d
      set G : Ambient → ℂ := fun q => evalCoordinates q r / evalCoordinates q d
      have hd_ne : evalCoordinates center d ≠ 0 := d.2
      have hG_cont : ContinuousAt G center :=
        (evalCoordinates_continuous r).continuousAt.div
          (evalCoordinates_continuous d).continuousAt hd_ne
      set M : ℝ := ‖G center‖ + 1
      have hM_pos : 0 < M := by positivity
      have hG_nhds : {q : Ambient | ‖G q‖ < M} ∈ 𝓝 center :=
        hG_cont.norm.preimage_mem_nhds (Iio_mem_nhds (by linarith))
      rw [nhds_prod_eq, nhds_prod_eq] at hG_nhds
      obtain ⟨t₁, ht₁, t₂₃, ht₂₃, hsub1⟩ := Filter.mem_prod_iff.mp hG_nhds
      obtain ⟨t₂, ht₂, t₃, ht₃, hsub2⟩ := Filter.mem_prod_iff.mp ht₂₃
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp ht₁
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp ht₂
      obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhds_iff.mp ht₃
      set δ : ℝ := min δ₁ (min δ₂ δ₃)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
      set s : Set Ambient := Metric.ball (0 : ℂ) δ ×ˢ (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (1 : ℂ) δ)
      refine ⟨s, ?_, ?_⟩
      · exact (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
          ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩
      · have hs_bound : ∀ q ∈ s, ‖G q‖ < M := by
          intro q hq
          exact hsub1 ⟨hδ₁ (Metric.ball_subset_ball (min_le_left _ _) hq.1),
            hsub2 ⟨hδ₂ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.2.1),
              hδ₃ (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hq.2.2)⟩⟩
        have hF_le : ∀ q ∈ s, weightDensity w F q ≤
            ENNReal.ofReal (M ^ 2) *
              (ENNReal.ofReal (‖q.2.1‖ ^ 2) *
                (ENNReal.ofReal (‖q.2.1‖ ^ 2 + ‖q.2.2 - φ q.1‖ ^ 2) ^ 2)⁻¹) := by
          intro q hq
          have hFq : F q = q.2.1 * G q := by
            simp only [F, G, map_mul, mul_div_assoc]
            congr 1
            simp [polyX, evalCoordinates]
          rw [weightDensity_logNormSqSum, hFq, norm_mul, mul_pow,
            ENNReal.ofReal_mul (sq_nonneg _), mul_comm (ENNReal.ofReal (‖q.2.1‖ ^ 2)), mul_assoc]
          gcongr
          exact (hs_bound q hq).le
        have hmeas_rhs : Measurable (fun q : Ambient =>
            ENNReal.ofReal (M ^ 2) *
              (ENNReal.ofReal (‖q.2.1‖ ^ 2) *
                (ENNReal.ofReal (‖q.2.1‖ ^ 2 + ‖q.2.2 - φ q.1‖ ^ 2) ^ 2)⁻¹)) := by
          exact measurable_const.mul
            ((ENNReal.measurable_ofReal.comp ((continuous_fst.comp continuous_snd).measurable.norm.pow_const 2)).mul
              ((ENNReal.measurable_ofReal.comp
                (((continuous_fst.comp continuous_snd).measurable.norm.pow_const 2).add
                  (((continuous_snd.comp continuous_snd).sub
                    (hφ_diff.continuous.comp continuous_fst)).measurable.norm.pow_const 2))).pow_const 2).inv)
        have hle_int : ∫⁻ q in s, weightDensity w F q ≤
            ∫⁻ q in s, ENNReal.ofReal (M ^ 2) *
              (ENNReal.ofReal (‖q.2.1‖ ^ 2) *
                (ENNReal.ofReal (‖q.2.1‖ ^ 2 + ‖q.2.2 - φ q.1‖ ^ 2) ^ 2)⁻¹) :=
          setLIntegral_mono' (measurableSet_ball.prod (measurableSet_ball.prod measurableSet_ball)) hF_le
        refine ne_of_lt (lt_of_le_of_lt hle_int ?_)
        rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas_rhs.aemeasurable]
        have hinner_le : ∀ y ∈ Metric.ball (0 : ℂ) δ,
            ∫⁻ p2 in Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (1 : ℂ) δ,
              ENNReal.ofReal (M ^ 2) *
                (ENNReal.ofReal (‖p2.1‖ ^ 2) *
                  (ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖p2.2 - φ y‖ ^ 2) ^ 2)⁻¹) ≤
              ENNReal.ofReal (M ^ 2 * Real.pi) * volume (Metric.ball (0 : ℂ) δ) := by
          intro y _
          have hmeas_y : Measurable (fun p2 : ℂ × ℂ =>
              ENNReal.ofReal (M ^ 2) *
                (ENNReal.ofReal (‖p2.1‖ ^ 2) *
                  (ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖p2.2 - φ y‖ ^ 2) ^ 2)⁻¹)) :=
            measurable_const.mul
              ((ENNReal.measurable_ofReal.comp (measurable_fst.norm.pow_const 2)).mul
                ((ENNReal.measurable_ofReal.comp
                  ((measurable_fst.norm.pow_const 2).add
                    ((measurable_snd.sub measurable_const).norm.pow_const 2))).pow_const 2).inv)
          rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas_y.aemeasurable]
          have hx_le : ∀ x ∈ Metric.ball (0 : ℂ) δ,
              ∫⁻ z in Metric.ball (1 : ℂ) δ,
                ENNReal.ofReal (M ^ 2) *
                  (ENNReal.ofReal (‖x‖ ^ 2) *
                    (ENNReal.ofReal (‖x‖ ^ 2 + ‖z - φ y‖ ^ 2) ^ 2)⁻¹) ≤
                ENNReal.ofReal (M ^ 2 * Real.pi) := by
            intro x _
            by_cases hx0 : x = 0
            · subst hx0; simp
            · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
              calc ∫⁻ z in Metric.ball (1 : ℂ) δ,
                    ENNReal.ofReal (M ^ 2) *
                      (ENNReal.ofReal (‖x‖ ^ 2) *
                        (ENNReal.ofReal (‖x‖ ^ 2 + ‖z - φ y‖ ^ 2) ^ 2)⁻¹)
                  ≤ ∫⁻ z : ℂ,
                      ENNReal.ofReal (M ^ 2) *
                        (ENNReal.ofReal (‖x‖ ^ 2) *
                          (ENNReal.ofReal (‖x‖ ^ 2 + ‖z - φ y‖ ^ 2) ^ 2)⁻¹) :=
                    setLIntegral_le_lintegral _ _
                _ = ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal (‖x‖ ^ 2) *
                      ∫⁻ z : ℂ, (ENNReal.ofReal (‖x‖ ^ 2 + ‖z - φ y‖ ^ 2) ^ 2)⁻¹) := by
                    rw [lintegral_const_mul, lintegral_const_mul]
                    · exact ((ENNReal.measurable_ofReal.comp
                        (measurable_const.add ((measurable_id.sub measurable_const).norm.pow_const 2))).pow_const 2).inv
                    · exact measurable_const.mul ((ENNReal.measurable_ofReal.comp
                        (measurable_const.add ((measurable_id.sub measurable_const).norm.pow_const 2))).pow_const 2).inv
                _ = ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal (‖x‖ ^ 2) *
                      ∫⁻ z : ℂ, (ENNReal.ofReal (‖x‖ ^ 2 + ‖z‖ ^ 2) ^ 2)⁻¹) := by
                    rw [MeasureTheory.lintegral_sub_right_eq_self
                      (fun z : ℂ => (ENNReal.ofReal (‖x‖ ^ 2 + ‖z‖ ^ 2) ^ 2)⁻¹) (φ y)]
                _ = ENNReal.ofReal (M ^ 2 * Real.pi) := by
                    rw [lintegral_inv_sq_add_norm_sq_sq ‖x‖ hx_pos,
                      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
                    congr 1; field_simp
          calc ∫⁻ x in Metric.ball (0 : ℂ) δ,
                ∫⁻ z in Metric.ball (1 : ℂ) δ,
                  ENNReal.ofReal (M ^ 2) *
                    (ENNReal.ofReal (‖x‖ ^ 2) *
                      (ENNReal.ofReal (‖x‖ ^ 2 + ‖z - φ y‖ ^ 2) ^ 2)⁻¹)
              ≤ ∫⁻ _ in Metric.ball (0 : ℂ) δ, ENNReal.ofReal (M ^ 2 * Real.pi) :=
                setLIntegral_mono' measurableSet_ball hx_le
            _ = ENNReal.ofReal (M ^ 2 * Real.pi) * volume (Metric.ball (0 : ℂ) δ) := by
                rw [setLIntegral_const]
        calc ∫⁻ y in Metric.ball (0 : ℂ) δ,
              ∫⁻ p2 in Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (1 : ℂ) δ,
                ENNReal.ofReal (M ^ 2) *
                  (ENNReal.ofReal (‖p2.1‖ ^ 2) *
                    (ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖p2.2 - φ y‖ ^ 2) ^ 2)⁻¹)
            ≤ ∫⁻ _ in Metric.ball (0 : ℂ) δ,
                ENNReal.ofReal (M ^ 2 * Real.pi) * volume (Metric.ball (0 : ℂ) δ) :=
              setLIntegral_mono' measurableSet_ball hinner_le
          _ = ENNReal.ofReal (M ^ 2 * Real.pi) * volume (Metric.ball (0 : ℂ) δ) *
                volume (Metric.ball (0 : ℂ) δ) := by rw [setLIntegral_const]
          _ < ⊤ := by
              rw [volume_ball_complex 0 hδ_pos]
              exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
                ENNReal.ofReal_lt_top

lemma contractedByFractions_u : contractedByFractions u = (targetIdeal : Set AlgLocal) := by
  exact contractedByFractions_eq_targetIdeal Complex.differentiable_exp Complex.exp_zero
    (fun p hp => evalYZ_linear_add_exp_eq_zero_imp 0 p (by simpa using hp))

lemma contractedByFractions_v : contractedByFractions v = (targetIdeal : Set AlgLocal) := by
  have hv_eq : v = logNormSqSum (fun q => q.2.1) (fun q => q.2.2 - (q.1 + Complex.exp q.1)) := by
    ext q
    simp only [v, logNormSqSum, h]
    have hnorm : ‖q.1 - q.2.2 + Complex.exp q.1‖ = ‖q.2.2 - (q.1 + Complex.exp q.1)‖ := by
      rw [← norm_neg]
      congr 1; ring
    rw [hnorm]
  rw [hv_eq]
  exact contractedByFractions_eq_targetIdeal (φ := fun y => y + Complex.exp y)
    (differentiable_id.add Complex.differentiable_exp)
    (by simp)
    (fun p hp => evalYZ_linear_add_exp_eq_zero_imp 1 p (by simpa using hp))

/-! Part 5: `algXY ∈ contractedByFractions (u + v)` -/

lemma algXY_mem_contracted_add :
    algXY ∈ contractedByFractions (fun q => u q + v q) := by
  refine ⟨polyX * polyY, (1 : pointIdeal.primeCompl), rfl, ?_⟩
  set s : Set Ambient := Metric.ball (0 : ℂ) 1 ×ˢ (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ)
  refine ⟨s, ?_, ?_⟩
  · exact (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod isOpen_univ)).mem_nhds
      ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one, trivial⟩
  · have hF_eq : ∀ q : Ambient,
        evalCoordinates q (polyX * polyY) / evalCoordinates q (1 : Coordinates) = q.2.1 * q.1 := by
      intro q
      simp [polyX, polyY, evalCoordinates, evalYZ]
      ring
    have hwd_eq : ∀ q : Ambient,
        weightDensity (fun q => u q + v q)
          (fun q => evalCoordinates q (polyX * polyY) / evalCoordinates q (1 : Coordinates)) q =
        ENNReal.ofReal (‖q.2.1‖ ^ 2 * ‖q.1‖ ^ 2) *
          ((ENNReal.ofReal (‖q.2.1‖ ^ 2 + ‖g q‖ ^ 2) ^ 2)⁻¹ *
            (ENNReal.ofReal (‖q.2.1‖ ^ 2 + ‖h q‖ ^ 2) ^ 2)⁻¹) := by
      intro q
      unfold weightDensity
      dsimp only
      rw [hF_eq q, norm_mul, mul_pow, u, v, logNormSqSum, logNormSqSum]
      have h2 : (2 : EReal) = ((2 : ℕ) : EReal) := by norm_num
      rw [h2, EReal.exp_nmul, EReal.exp_add, ENNReal.exp_log, ENNReal.exp_log, mul_pow,
        ENNReal.mul_inv]
      · right; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      · left; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    simp only [Submonoid.coe_one]
    simp_rw [hwd_eq]
    have hmeas : Measurable (fun q : Ambient =>
        ENNReal.ofReal (‖q.2.1‖ ^ 2 * ‖q.1‖ ^ 2) *
          ((ENNReal.ofReal (‖q.2.1‖ ^ 2 + ‖g q‖ ^ 2) ^ 2)⁻¹ *
            (ENNReal.ofReal (‖q.2.1‖ ^ 2 + ‖h q‖ ^ 2) ^ 2)⁻¹)) := by
      have hg_m : Measurable g :=
        ((continuous_snd.comp continuous_snd).sub (Complex.continuous_exp.comp continuous_fst)).measurable
      have hh_m : Measurable h :=
        ((continuous_fst.sub (continuous_snd.comp continuous_snd)).add
          (Complex.continuous_exp.comp continuous_fst)).measurable
      exact (ENNReal.measurable_ofReal.comp
        (((continuous_fst.comp continuous_snd).measurable.norm.pow_const 2).mul
          (measurable_fst.norm.pow_const 2))).mul
        (((ENNReal.measurable_ofReal.comp
          (((continuous_fst.comp continuous_snd).measurable.norm.pow_const 2).add
            (hg_m.norm.pow_const 2))).pow_const 2).inv.mul
         ((ENNReal.measurable_ofReal.comp
          (((continuous_fst.comp continuous_snd).measurable.norm.pow_const 2).add
            (hh_m.norm.pow_const 2))).pow_const 2).inv)
    refine ne_of_lt ?_
    rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas.aemeasurable]
    have hinner_y : ∀ y ∈ Metric.ball (0 : ℂ) 1,
        ∫⁻ p2 in Metric.ball (0 : ℂ) 1 ×ˢ Set.univ,
          ENNReal.ofReal (‖p2.1‖ ^ 2 * ‖y‖ ^ 2) *
            ((ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖g (y, p2)‖ ^ 2) ^ 2)⁻¹ *
              (ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖h (y, p2)‖ ^ 2) ^ 2)⁻¹) ≤
          ENNReal.ofReal (16 * Real.pi) * (ENNReal.ofReal ‖y‖)⁻¹ *
            ∫⁻ x in Metric.ball (0 : ℂ) 1, (ENNReal.ofReal ‖x‖)⁻¹ := by
      intro y _
      have hmeas_y : Measurable (fun p2 : ℂ × ℂ =>
          ENNReal.ofReal (‖p2.1‖ ^ 2 * ‖y‖ ^ 2) *
            ((ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖g (y, p2)‖ ^ 2) ^ 2)⁻¹ *
              (ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖h (y, p2)‖ ^ 2) ^ 2)⁻¹)) := by
        have hgy : Measurable (fun p2 : ℂ × ℂ => g (y, p2)) := by
          change Measurable (fun p2 : ℂ × ℂ => p2.2 - Complex.exp y)
          exact measurable_snd.sub measurable_const
        have hhy : Measurable (fun p2 : ℂ × ℂ => h (y, p2)) := by
          change Measurable (fun p2 : ℂ × ℂ => y - p2.2 + Complex.exp y)
          exact (measurable_const.sub measurable_snd).add measurable_const
        exact (ENNReal.measurable_ofReal.comp ((measurable_fst.norm.pow_const 2).mul measurable_const)).mul
          (((ENNReal.measurable_ofReal.comp
            ((measurable_fst.norm.pow_const 2).add (hgy.norm.pow_const 2))).pow_const 2).inv.mul
           ((ENNReal.measurable_ofReal.comp
            ((measurable_fst.norm.pow_const 2).add (hhy.norm.pow_const 2))).pow_const 2).inv)
      rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hmeas_y.aemeasurable]
      have hinner_x : ∀ x ∈ Metric.ball (0 : ℂ) 1,
          ∫⁻ z in Set.univ,
            ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
              ((ENNReal.ofReal (‖x‖ ^ 2 + ‖g (y, (x, z))‖ ^ 2) ^ 2)⁻¹ *
                (ENNReal.ofReal (‖x‖ ^ 2 + ‖h (y, (x, z))‖ ^ 2) ^ 2)⁻¹) ≤
            ENNReal.ofReal (16 * Real.pi) * (ENNReal.ofReal ‖y‖)⁻¹ * (ENNReal.ofReal ‖x‖)⁻¹ := by
        intro x _
        rw [Measure.restrict_univ]
        by_cases hx0 : x = 0
        · subst hx0; simp
        by_cases hy0 : y = 0
        · subst hy0; simp
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hshift : ∫⁻ z : ℂ,
            ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
              ((ENNReal.ofReal (‖x‖ ^ 2 + ‖g (y, (x, z))‖ ^ 2) ^ 2)⁻¹ *
                (ENNReal.ofReal (‖x‖ ^ 2 + ‖h (y, (x, z))‖ ^ 2) ^ 2)⁻¹) =
            ∫⁻ w : ℂ,
              ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
                ((ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹ *
                  (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹) := by
          have hcongr : (fun z : ℂ =>
              ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
                ((ENNReal.ofReal (‖x‖ ^ 2 + ‖g (y, (x, z))‖ ^ 2) ^ 2)⁻¹ *
                  (ENNReal.ofReal (‖x‖ ^ 2 + ‖h (y, (x, z))‖ ^ 2) ^ 2)⁻¹)) =
            (fun z : ℂ =>
              (fun w : ℂ => ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
                ((ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹ *
                  (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹)) (z - Complex.exp y)) := by
            ext z
            simp only [g, h]
            have : y - (z - Complex.exp y) = y - z + Complex.exp y := by ring
            rw [this]
          rw [hcongr]
          exact MeasureTheory.lintegral_sub_right_eq_self
            (fun w : ℂ => ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
              ((ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹ *
                (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹)) (Complex.exp y)
        rw [hshift]
        set C : ℝ := 16 * ‖x‖ ^ 2 * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2
        have hpoint : ∀ w : ℂ,
            ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
              ((ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹ *
                (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹) ≤
            ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹ +
            ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹ := by
          intro w
          have htri : ‖y‖ ≤ ‖w‖ + ‖y - w‖ := by
            simpa [add_sub_cancel] using norm_add_le w (y - w)
          have hxy_pos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
          have hcases : ‖y‖ / 2 ≤ ‖w‖ ∨ ‖y‖ / 2 ≤ ‖y - w‖ := by
            by_contra hnot
            push_neg at hnot
            linarith
          rcases hcases with hw | hyw
          · refine le_trans ?_ le_self_add
            have hden : (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4 ≤ ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
              have : (‖y‖ / 2) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
              nlinarith
            have hsq : ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) ^ 2 ≤ (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hden 2
            rw [← mul_assoc]
            gcongr
            rw [← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_inv_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h1 : 16 / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 = (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) ^ 2)⁻¹ := by
              field_simp; ring
            calc ‖x‖ ^ 2 * ‖y‖ ^ 2 * ((‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹
                ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 * (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) ^ 2)⁻¹ := by
                  gcongr
              _ = C := by rw [← h1]; simp only [C]; ring
          · refine le_trans ?_ le_add_self
            have hden : (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4 ≤ ‖x‖ ^ 2 + ‖y - w‖ ^ 2 := by
              have : (‖y‖ / 2) ^ 2 ≤ ‖y - w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hyw 2
              nlinarith
            have hsq : ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) ^ 2 ≤ (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hden 2
            rw [mul_comm (ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹, ← mul_assoc]
            gcongr
            rw [← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_inv_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h1 : 16 / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 = (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) ^ 2)⁻¹ := by
              field_simp; ring
            calc ‖x‖ ^ 2 * ‖y‖ ^ 2 * ((‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹
                ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 * (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) ^ 2)⁻¹ := by
                  gcongr
              _ = C := by rw [← h1]; simp only [C]; ring
        have hm1 : Measurable (fun w : ℂ =>
            ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹) :=
          measurable_const.mul ((ENNReal.measurable_ofReal.comp
            (measurable_const.add ((measurable_const.sub measurable_id).norm.pow_const 2))).pow_const 2).inv
        have hm2 : Measurable (fun w : ℂ =>
            ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹) :=
          measurable_const.mul ((ENNReal.measurable_ofReal.comp
            (measurable_const.add (measurable_id.norm.pow_const 2))).pow_const 2).inv
        have hint_yw : ∫⁻ w : ℂ, (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹ =
            ENNReal.ofReal (Real.pi / ‖x‖ ^ 2) := by
          have : (fun w : ℂ => (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹) =
              (fun w : ℂ => (ENNReal.ofReal (‖x‖ ^ 2 + ‖w - y‖ ^ 2) ^ 2)⁻¹) := by
            ext w; rw [norm_sub_rev]
          rw [this, MeasureTheory.lintegral_sub_right_eq_self
            (fun w : ℂ => (ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹) y]
          exact lintegral_inv_sq_add_norm_sq_sq ‖x‖ hx_pos
        calc ∫⁻ w : ℂ, ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
              ((ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹ *
                (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹)
            ≤ ∫⁻ w : ℂ, (ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹ +
                ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹) :=
              lintegral_mono hpoint
          _ = (∫⁻ w : ℂ, ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ 2 + ‖y - w‖ ^ 2) ^ 2)⁻¹) +
              (∫⁻ w : ℂ, ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2)⁻¹) :=
              lintegral_add_left hm1 _
          _ = ENNReal.ofReal C * ENNReal.ofReal (Real.pi / ‖x‖ ^ 2) +
              ENNReal.ofReal C * ENNReal.ofReal (Real.pi / ‖x‖ ^ 2) := by
              rw [lintegral_const_mul, lintegral_const_mul, hint_yw,
                lintegral_inv_sq_add_norm_sq_sq ‖x‖ hx_pos]
              · exact ((ENNReal.measurable_ofReal.comp
                  (measurable_const.add (measurable_id.norm.pow_const 2))).pow_const 2).inv
              · exact ((ENNReal.measurable_ofReal.comp
                  (measurable_const.add ((measurable_const.sub measurable_id).norm.pow_const 2))).pow_const 2).inv
          _ ≤ ENNReal.ofReal (16 * Real.pi) * (ENNReal.ofReal ‖y‖)⁻¹ * (ENNReal.ofReal ‖x‖)⁻¹ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_inv_of_pos hy_pos, ← ENNReal.ofReal_inv_of_pos hx_pos,
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hamgm : 2 * ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
                nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
              have hle1 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
              have hxy_pos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
              simp only [C]
              have hsimp : 16 * ‖x‖ ^ 2 * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 * (Real.pi / ‖x‖ ^ 2) +
                  16 * ‖x‖ ^ 2 * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 * (Real.pi / ‖x‖ ^ 2) =
                  32 * Real.pi * ‖y‖ ^ 2 / (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 := by
                field_simp; ring
              rw [hsimp]
              rw [div_le_iff₀ (pow_pos hxy_pos 2)]
              have hprod_le : 2 * ‖x‖ * ‖y‖ * ‖y‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 := by
                nlinarith [sq_nonneg ‖y‖, sq_nonneg ‖x‖, hamgm, hle1]
              have hrhs : 16 * Real.pi * ‖y‖⁻¹ * ‖x‖⁻¹ * (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 =
                  16 * Real.pi * ((‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 / (‖x‖ * ‖y‖)) := by
                field_simp
              rw [hrhs]
              have : 2 * ‖y‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 / (‖x‖ * ‖y‖) := by
                rw [le_div_iff₀ (mul_pos hx_pos hy_pos)]
                linarith
              nlinarith [Real.pi_pos]
      calc ∫⁻ x in Metric.ball (0 : ℂ) 1,
            ∫⁻ z in Set.univ,
              ENNReal.ofReal (‖x‖ ^ 2 * ‖y‖ ^ 2) *
                ((ENNReal.ofReal (‖x‖ ^ 2 + ‖g (y, (x, z))‖ ^ 2) ^ 2)⁻¹ *
                  (ENNReal.ofReal (‖x‖ ^ 2 + ‖h (y, (x, z))‖ ^ 2) ^ 2)⁻¹)
          ≤ ∫⁻ x in Metric.ball (0 : ℂ) 1,
              ENNReal.ofReal (16 * Real.pi) * (ENNReal.ofReal ‖y‖)⁻¹ * (ENNReal.ofReal ‖x‖)⁻¹ :=
            setLIntegral_mono' measurableSet_ball hinner_x
        _ = ENNReal.ofReal (16 * Real.pi) * (ENNReal.ofReal ‖y‖)⁻¹ *
              ∫⁻ x in Metric.ball (0 : ℂ) 1, (ENNReal.ofReal ‖x‖)⁻¹ :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp measurable_norm).inv
    calc ∫⁻ y in Metric.ball (0 : ℂ) 1,
          ∫⁻ p2 in Metric.ball (0 : ℂ) 1 ×ˢ Set.univ,
            ENNReal.ofReal (‖p2.1‖ ^ 2 * ‖y‖ ^ 2) *
              ((ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖g (y, p2)‖ ^ 2) ^ 2)⁻¹ *
                (ENNReal.ofReal (‖p2.1‖ ^ 2 + ‖h (y, p2)‖ ^ 2) ^ 2)⁻¹)
        ≤ ∫⁻ y in Metric.ball (0 : ℂ) 1,
            ENNReal.ofReal (16 * Real.pi) * (ENNReal.ofReal ‖y‖)⁻¹ *
              ∫⁻ x in Metric.ball (0 : ℂ) 1, (ENNReal.ofReal ‖x‖)⁻¹ :=
          setLIntegral_mono' measurableSet_ball hinner_y
      _ = ENNReal.ofReal (16 * Real.pi) *
            (∫⁻ y in Metric.ball (0 : ℂ) 1, (ENNReal.ofReal ‖y‖)⁻¹) *
            (∫⁻ x in Metric.ball (0 : ℂ) 1, (ENNReal.ofReal ‖x‖)⁻¹) := by
          rw [lintegral_mul_const, lintegral_const_mul]
          · exact (ENNReal.measurable_ofReal.comp measurable_norm).inv
          · exact measurable_const.mul (ENNReal.measurable_ofReal.comp measurable_norm).inv
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_inv_norm_ball_lt_top)
          lintegral_inv_norm_ball_lt_top

/-! Part 6: `algXY ∉ targetIdeal * targetIdeal` -/

lemma algXY_notMem_targetIdeal_sq : algXY ∉ targetIdeal * targetIdeal := by
  intro hmem
  have hprod : targetIdeal * targetIdeal = Ideal.span {algX * algX} := by
    simp [targetIdeal, Ideal.span_singleton_mul_span_singleton]
  rw [hprod, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  obtain ⟨⟨r, d⟩, rfl⟩ := IsLocalization.mk'_surjective pointIdeal.primeCompl b
  dsimp only at hb
  have hmk : algX * algX * IsLocalization.mk' AlgLocal r d =
      IsLocalization.mk' AlgLocal (polyX * polyX * r) d := by
    rw [algX, ← IsLocalization.mk'_mul (M := pointIdeal.primeCompl) AlgLocal,
      ← IsLocalization.mk'_mul (M := pointIdeal.primeCompl) AlgLocal, one_mul, one_mul]
  have hb' : IsLocalization.mk' AlgLocal (polyX * polyY) (1 : pointIdeal.primeCompl) =
      IsLocalization.mk' AlgLocal (polyX * polyX * r) d := by
    rw [← algXY, ← hmk]
    exact hb
  obtain ⟨s, hs⟩ := (IsLocalization.eq (M := pointIdeal.primeCompl) (S := AlgLocal)).mp hb'
  simp only [Submonoid.coe_one, one_mul] at hs
  have hcoeff := congrArg (fun P : Coordinates => P.coeff 1) hs
  have hrhs : ((s : Coordinates) * (polyX * polyX * r)).coeff 1 = 0 := by
    have : (s : Coordinates) * (polyX * polyX * r) =
        ((s : Coordinates) * r) * Polynomial.X ^ 2 := by
      simp only [polyX]; ring
    rw [this, Polynomial.coeff_mul_X_pow']
    simp
  have hlhs : ((s : Coordinates) * ((d : Coordinates) * (polyX * polyY))).coeff 1 =
      ((s : Coordinates).coeff 0) * ((d : Coordinates).coeff 0) * (Polynomial.C Polynomial.X) := by
    have : (s : Coordinates) * ((d : Coordinates) * (polyX * polyY)) =
        ((s : Coordinates) * (d : Coordinates) * polyY) * Polynomial.X := by
      simp only [polyX]; ring
    rw [this, Polynomial.coeff_mul_X, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      polyY, Polynomial.coeff_C_zero]
  rw [hlhs, hrhs] at hcoeff
  have hs0 : (s : Coordinates).coeff 0 ≠ 0 := by
    intro h0
    have : evalCoordinates center (s : Coordinates) = 0 := by
      simp [center, evalCoordinates, Polynomial.eval₂_at_zero, h0]
    exact s.2 this
  have hd0 : (d : Coordinates).coeff 0 ≠ 0 := by
    intro h0
    have : evalCoordinates center (d : Coordinates) = 0 := by
      simp [center, evalCoordinates, Polynomial.eval₂_at_zero, h0]
    exact d.2 this
  have hY0 : (Polynomial.C Polynomial.X : YZPolynomials) ≠ 0 :=
    Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  exact mul_ne_zero (mul_ne_zero hs0 hd0) hY0 hcoeff

end OMA.P_mo_82080

theorem OMA.solution : type_of% @OMA.S_mo_82080.main := by
  exact ⟨OMA.P_mo_82080.u, OMA.P_mo_82080.v,
    OMA.P_mo_82080.targetIdeal, OMA.P_mo_82080.targetIdeal,
    OMA.P_mo_82080.plurisubharmonic_u, OMA.P_mo_82080.plurisubharmonic_v,
    OMA.P_mo_82080.contractedByFractions_u, OMA.P_mo_82080.contractedByFractions_v,
    OMA.P_mo_82080.algXY, OMA.P_mo_82080.algXY_mem_contracted_add,
    OMA.P_mo_82080.algXY_notMem_targetIdeal_sq⟩
