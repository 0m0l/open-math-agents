import OMAStatements.S_mo_380248

namespace OMAProof_mo_380248

open MeasureTheory ProbabilityTheory Finset OMA.S_mo_380248
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

private lemma integrable_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] {L : ℝ≥0} {F : E → ℝ} (hF : LipschitzWith L F) :
    Integrable F μ := by
  have hid : Integrable (fun x : E => ‖x‖) μ := (IsGaussian.integrable_id (μ := μ)).norm
  have hbound : Integrable (fun x : E => |F 0| + (L : ℝ) * ‖x‖) μ :=
    (integrable_const _).add (hid.const_mul _)
  refine hbound.mono hF.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hdist : |F x - F 0| ≤ (L : ℝ) * ‖x‖ := by
    simpa [Real.dist_eq, dist_zero_right] using hF.dist_le_mul x 0
  have hle : ‖F x‖ ≤ |F 0| + (L : ℝ) * ‖x‖ := by
    calc
      ‖F x‖ = |F x| := Real.norm_eq_abs _
      _ ≤ |F x - F 0| + |F 0| := by simpa using abs_add_le (F x - F 0) (F 0)
      _ ≤ (L : ℝ) * ‖x‖ + |F 0| := by linarith
      _ = |F 0| + (L : ℝ) * ‖x‖ := by ring
  calc
    ‖F x‖ ≤ |F 0| + (L : ℝ) * ‖x‖ := hle
    _ = ‖|F 0| + (L : ℝ) * ‖x‖‖ := (Real.norm_of_nonneg (by positivity)).symm

private lemma integrable_exp_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] (A : ℝ) :
    Integrable (fun x : E => Real.exp (A * ‖x‖)) μ := by
  obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq μ
  refine (hint.const_mul (Real.exp (A ^ 2 / (4 * C)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (2 * C * ‖x‖ - A)]

private lemma integrable_exp_mul_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] {L : ℝ≥0} {F : E → ℝ} (hF : LipschitzWith L F) (t : ℝ) :
    Integrable (fun x : E => Real.exp (t * F x)) μ := by
  refine ((integrable_exp_mul_norm μ (|t| * L)).const_mul (Real.exp (t * F 0))).mono'
    (Real.continuous_exp.comp (continuous_const.mul hF.continuous)).aestronglyMeasurable
    (.of_forall fun x => ?_)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have hd := hF.dist_le_mul x 0
  simp only [Real.dist_eq, dist_zero_right] at hd
  have h := mul_le_mul_of_nonneg_left hd (abs_nonneg t)
  rw [← abs_mul] at h
  linarith [(le_abs_self _).trans h]

private lemma pisier_c1_mgf {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (_hS : S.PosSemidef)
    {L : ℝ≥0} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hFc : ContDiff ℝ 1 F)
    (hFlip : LipschitzWith L F) {σ_eff : ℝ} (_hσ : 0 ≤ σ_eff)
    (hvar : ∀ x : EuclideanSpace ℝ (Fin n),
      Var[fderiv ℝ F x; multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S] ≤ σ_eff ^ 2) :
    ∀ t : ℝ,
      ∫ x, Real.exp (t * (F x - ∫ y, F y ∂multivariateGaussian 0 S))
        ∂multivariateGaussian 0 S ≤
        Real.exp (((Real.pi / 2) * σ_eff) ^ 2 * t ^ 2 / 2) := by
  intro t
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := multivariateGaussian 0 S
  have hμ0 : ∫ x : E, id x ∂μ = 0 := integral_id_multivariateGaussian
  have hF_int : Integrable F μ := integrable_of_lipschitz μ hFlip
  have hExp_pos : ∀ s : ℝ, Integrable (fun x : E => Real.exp (s * F x)) μ :=
    integrable_exp_mul_of_lipschitz μ hFlip
  have hJensen : Real.exp (-t * ∫ y, F y ∂μ) ≤ ∫ y, Real.exp (-t * F y) ∂μ := by
    have heq : -t * ∫ y, F y ∂μ = ∫ y, -t * F y ∂μ := by rw [integral_const_mul]
    rw [heq]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      (hF_int.const_mul (-t)) (hExp_pos (-t))
  have hProd_le : ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤
      ∫ p : E × E, Real.exp (t * (F p.1 - F p.2)) ∂(μ.prod μ) := by
    have h1 : ∀ x : E, Real.exp (t * (F x - ∫ y, F y ∂μ)) =
        Real.exp (t * F x) * Real.exp (-t * ∫ y, F y ∂μ) := fun x => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [h1, integral_mul_const]
    have h2 : (∫ x, Real.exp (t * F x) ∂μ) * Real.exp (-t * ∫ y, F y ∂μ) ≤
        (∫ x, Real.exp (t * F x) ∂μ) * ∫ y, Real.exp (-t * F y) ∂μ :=
      mul_le_mul_of_nonneg_left hJensen (integral_nonneg fun _ => (Real.exp_pos _).le)
    refine h2.trans_eq ?_
    rw [← integral_prod_mul (μ := μ) (ν := μ)
      (fun x => Real.exp (t * F x)) (fun y => Real.exp (-t * F y))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  let ν : Measure ℝ := ENNReal.ofReal (2 / Real.pi) • volume.restrict (Set.Ioc 0 (Real.pi / 2))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / Real.pi)]
    have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [this]
    rw [hpi, ENNReal.ofReal_one]
  let γ : E × E → ℝ → E := fun p θ => (ContinuousLinearMap.rotation θ p).1
  let γ' : E × E → ℝ → E := fun p θ => (ContinuousLinearMap.rotation θ p).2
  have hFTC : ∀ p : E × E, F p.2 - F p.1 =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), fderiv ℝ F (γ p θ) (γ' p θ) := fun p => by
    have hderiv_γ : ∀ θ : ℝ, HasDerivAt (γ p) (γ' p θ) θ := fun θ => by
      simp only [γ, γ', ContinuousLinearMap.rotation_apply]
      have h1 : HasDerivAt (fun s : ℝ => Real.cos s • p.1) (-Real.sin θ • p.1) θ :=
        (Real.hasDerivAt_cos θ).smul_const p.1
      have h2 : HasDerivAt (fun s : ℝ => Real.sin s • p.2) (Real.cos θ • p.2) θ :=
        (Real.hasDerivAt_sin θ).smul_const p.2
      exact (h1.add h2).congr_deriv (by simp)
    have hF_diff : Differentiable ℝ F := hFc.differentiable (by norm_num)
    have hderiv_comp : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2),
        HasDerivAt (fun s => F (γ p s)) (fderiv ℝ F (γ p θ) (γ' p θ)) θ := fun θ _ =>
      (hF_diff (γ p θ)).hasFDerivAt.comp_hasDerivAt θ (hderiv_γ θ)
    have hcont : Continuous (fun θ => fderiv ℝ F (γ p θ) (γ' p θ)) := by
      have hc1 : Continuous (fun θ => fderiv ℝ F (γ p θ)) :=
        (hFc.continuous_fderiv (by norm_num)).comp (by
          simp only [γ, ContinuousLinearMap.rotation_apply]; fun_prop)
      have hc2 : Continuous (γ' p) := by
        simp only [γ', ContinuousLinearMap.rotation_apply]; fun_prop
      exact hc1.clm_apply hc2
    have h_int : IntervalIntegrable (fun θ => fderiv ℝ F (γ p θ) (γ' p θ)) volume 0 (Real.pi / 2) :=
      hcont.intervalIntegrable 0 (Real.pi / 2)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp h_int
    have h0 : γ p 0 = p.1 := by simp [γ, ContinuousLinearMap.rotation_apply]
    have hpi : γ p (Real.pi / 2) = p.2 := by simp [γ, ContinuousLinearMap.rotation_apply]
    rw [h0, hpi] at hsub
    exact hsub.symm
  let a : ℝ := -(Real.pi / 2) * t
  have hpoint_exp : ∀ p : E × E, Real.exp (t * (F p.1 - F p.2)) ≤
      ∫ θ, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂ν := fun p => by
    have hcont : Continuous (fun θ => fderiv ℝ F (γ p θ) (γ' p θ)) := by
      have hc1 : Continuous (fun θ => fderiv ℝ F (γ p θ)) :=
        (hFc.continuous_fderiv (by norm_num)).comp (by
          simp only [γ, ContinuousLinearMap.rotation_apply]; fun_prop)
      have hc2 : Continuous (γ' p) := by
        simp only [γ', ContinuousLinearMap.rotation_apply]; fun_prop
      exact hc1.clm_apply hc2
    have h_int_ν : Integrable (fun θ => a * fderiv ℝ F (γ p θ) (γ' p θ)) ν := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (|a| * ((L : ℝ) * (‖p.1‖ + ‖p.2‖))) (Filter.Eventually.of_forall fun θ => ?_)
      have hDf : ‖fderiv ℝ F (γ p θ)‖ ≤ (L : ℝ) :=
        norm_fderiv_le_of_lipschitz ℝ hFlip
      have hγ' : ‖γ' p θ‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        simp only [γ', ContinuousLinearMap.rotation_apply]
        calc
          ‖-Real.sin θ • p.1 + Real.cos θ • p.2‖
            ≤ ‖-Real.sin θ • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
          _ = |Real.sin θ| * ‖p.1‖ + |Real.cos θ| * ‖p.2‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
              gcongr
              · exact Real.abs_sin_le_one θ
              · exact Real.abs_cos_le_one θ
          _ = ‖p.1‖ + ‖p.2‖ := by ring
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hDf hγ' (norm_nonneg _) (by positivity))
    have h_int_exp : Integrable (fun θ => Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ))) ν := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (Real.exp (|a| * ((L : ℝ) * (‖p.1‖ + ‖p.2‖)))) (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hDf : ‖fderiv ℝ F (γ p θ)‖ ≤ (L : ℝ) :=
        norm_fderiv_le_of_lipschitz ℝ hFlip
      have hγ' : ‖γ' p θ‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        simp only [γ', ContinuousLinearMap.rotation_apply]
        calc
          ‖-Real.sin θ • p.1 + Real.cos θ • p.2‖
            ≤ ‖-Real.sin θ • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
          _ = |Real.sin θ| * ‖p.1‖ + |Real.cos θ| * ‖p.2‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
              gcongr
              · exact Real.abs_sin_le_one θ
              · exact Real.abs_cos_le_one θ
          _ = ‖p.1‖ + ‖p.2‖ := by ring
      calc
        a * fderiv ℝ F (γ p θ) (γ' p θ) ≤ |a * fderiv ℝ F (γ p θ) (γ' p θ)| := le_abs_self _
        _ = |a| * |fderiv ℝ F (γ p θ) (γ' p θ)| := abs_mul _ _
        _ ≤ |a| * ((L : ℝ) * (‖p.1‖ + ‖p.2‖)) := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hDf hγ' (norm_nonneg _) (by positivity))
    have hval : t * (F p.1 - F p.2) = ∫ θ, a * fderiv ℝ F (γ p θ) (γ' p θ) ∂ν := by
      have hI : ∫ θ, fderiv ℝ F (γ p θ) (γ' p θ) ∂ν =
          (2 / Real.pi) * (F p.2 - F p.1) := by
        simp only [ν, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi),
          smul_eq_mul]
        rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2), hFTC p]
      rw [integral_const_mul, hI]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      dsimp [a]
      field_simp [hpi]
      ring
    rw [hval]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) h_int_ν h_int_exp
  have hint_prod : Integrable
      (Function.uncurry fun (p : E × E) (θ : ℝ) =>
        Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ))) ((μ.prod μ).prod ν) := by
    let B : E × E → ℝ := fun p =>
      Real.exp (|a| * (L : ℝ) * ‖p.1‖) * Real.exp (|a| * (L : ℝ) * ‖p.2‖)
    have hB_int : Integrable (fun z : (E × E) × ℝ => B z.1) ((μ.prod μ).prod ν) := by
      have hB_prod : Integrable B (μ.prod μ) :=
        (integrable_exp_mul_norm μ (|a| * (L : ℝ))).mul_prod
          (integrable_exp_mul_norm μ (|a| * (L : ℝ)))
      exact hB_prod.comp_fst ν
    have hcont : Continuous (fun z : (E × E) × ℝ =>
        Real.exp (a * fderiv ℝ F (γ z.1 z.2) (γ' z.1 z.2))) := by
      have hγc : Continuous (fun z : (E × E) × ℝ => γ z.1 z.2) := by
        simp only [γ, ContinuousLinearMap.rotation_apply]; fun_prop
      have hγ'c : Continuous (fun z : (E × E) × ℝ => γ' z.1 z.2) := by
        simp only [γ', ContinuousLinearMap.rotation_apply]; fun_prop
      have hDf : Continuous (fun z : (E × E) × ℝ => fderiv ℝ F (γ z.1 z.2)) :=
        (hFc.continuous_fderiv (by norm_num)).comp hγc
      exact Real.continuous_exp.comp (continuous_const.mul (hDf.clm_apply hγ'c))
    refine hB_int.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨p, θ⟩ => ?_)
    simp only [Function.uncurry, B, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hDf : ‖fderiv ℝ F (γ p θ)‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hFlip
    have hγ' : ‖γ' p θ‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      simp only [γ', ContinuousLinearMap.rotation_apply]
      calc
        ‖-Real.sin θ • p.1 + Real.cos θ • p.2‖
          ≤ ‖-Real.sin θ • p.1‖ + ‖Real.cos θ • p.2‖ := norm_add_le _ _
        _ = |Real.sin θ| * ‖p.1‖ + |Real.cos θ| * ‖p.2‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
            gcongr
            · exact Real.abs_sin_le_one θ
            · exact Real.abs_cos_le_one θ
        _ = ‖p.1‖ + ‖p.2‖ := by ring
    calc
      a * fderiv ℝ F (γ p θ) (γ' p θ) ≤ |a * fderiv ℝ F (γ p θ) (γ' p θ)| := le_abs_self _
      _ = |a| * |fderiv ℝ F (γ p θ) (γ' p θ)| := abs_mul _ _
      _ ≤ |a| * ((L : ℝ) * (‖p.1‖ + ‖p.2‖)) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hDf hγ' (norm_nonneg _) (by positivity))
      _ = |a| * (L : ℝ) * ‖p.1‖ + |a| * (L : ℝ) * ‖p.2‖ := by ring
  have hLHS_int : Integrable (fun p : E × E => Real.exp (t * (F p.1 - F p.2))) (μ.prod μ) := by
    have heq : (fun p : E × E => Real.exp (t * (F p.1 - F p.2))) =
        fun p => Real.exp (t * F p.1) * Real.exp (-t * F p.2) := by
      ext p; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (hExp_pos t).mul_prod (hExp_pos (-t))
  have hRHS_int : Integrable (fun p : E × E =>
      ∫ θ, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂ν) (μ.prod μ) :=
    hint_prod.integral_prod_left
  have h_outer : ∫ p : E × E, Real.exp (t * (F p.1 - F p.2)) ∂(μ.prod μ) ≤
      ∫ θ, (∫ p : E × E, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂(μ.prod μ)) ∂ν := by
    calc
      ∫ p : E × E, Real.exp (t * (F p.1 - F p.2)) ∂(μ.prod μ)
        ≤ ∫ p : E × E, (∫ θ, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂ν) ∂(μ.prod μ) :=
          integral_mono hLHS_int hRHS_int hpoint_exp
      _ = ∫ θ, (∫ p : E × E, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂(μ.prod μ)) ∂ν :=
          integral_integral_swap hint_prod
  have h_rot : ∀ θ : ℝ,
      ∫ p : E × E, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂(μ.prod μ) =
        ∫ p : E × E, Real.exp (a * fderiv ℝ F p.1 p.2) ∂(μ.prod μ) := fun θ => by
    have hmp := IsGaussian.map_rotation_eq_self (μ := μ) hμ0 θ
    have hmeas : Measurable (ContinuousLinearMap.rotation θ : E × E → E × E) := by fun_prop
    have hc : Continuous (fun p : E × E => Real.exp (a * fderiv ℝ F p.1 p.2)) := by
      have hDf : Continuous (fun p : E × E => fderiv ℝ F p.1) :=
        (hFc.continuous_fderiv (by norm_num)).comp continuous_fst
      exact Real.continuous_exp.comp (continuous_const.mul (hDf.clm_apply continuous_snd))
    exact (integral_map hmeas.aemeasurable hc.aestronglyMeasurable).symm.trans (by rw [hmp])
  have h_base_int : Integrable (fun p : E × E => Real.exp (a * fderiv ℝ F p.1 p.2)) (μ.prod μ) := by
    have hdom : Integrable (fun p : E × E =>
        Real.exp (|a| * (L : ℝ) * ‖p.2‖)) (μ.prod μ) :=
      (integrable_exp_mul_norm μ (|a| * (L : ℝ))).comp_snd μ
    have hc : Continuous (fun p : E × E => Real.exp (a * fderiv ℝ F p.1 p.2)) := by
      have hDf : Continuous (fun p : E × E => fderiv ℝ F p.1) :=
        (hFc.continuous_fderiv (by norm_num)).comp continuous_fst
      exact Real.continuous_exp.comp (continuous_const.mul (hDf.clm_apply continuous_snd))
    refine hdom.mono hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hDf : ‖fderiv ℝ F p.1‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hFlip
    calc
      a * fderiv ℝ F p.1 p.2 ≤ |a * fderiv ℝ F p.1 p.2| := le_abs_self _
      _ = |a| * |fderiv ℝ F p.1 p.2| := abs_mul _ _
      _ ≤ |a| * ((L : ℝ) * ‖p.2‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hDf (norm_nonneg _))
      _ = |a| * (L : ℝ) * ‖p.2‖ := by ring
  have h_base_le : ∫ p : E × E, Real.exp (a * fderiv ℝ F p.1 p.2) ∂(μ.prod μ) ≤
      Real.exp (σ_eff ^ 2 * a ^ 2 / 2) := by
    rw [integral_prod _ h_base_int]
    have h_inner : ∀ x : E, ∫ y : E, Real.exp (a * fderiv ℝ F x y) ∂μ ≤
        Real.exp (σ_eff ^ 2 * a ^ 2 / 2) := fun x => by
      let Lx : StrongDual ℝ E := fderiv ℝ F x
      have hmap : μ.map Lx = gaussianReal 0 Var[Lx; μ].toNNReal := by
        rw [IsGaussian.map_eq_gaussianReal Lx, IsGaussian.integral_dual]
        change gaussianReal (Lx (∫ x, id x ∂μ)) _ = _
        rw [hμ0, map_zero]
      have hmgf : ∫ y : E, Real.exp (a * Lx y) ∂μ =
          Real.exp ((Var[Lx; μ].toNNReal : ℝ) * a ^ 2 / 2) := by
        change mgf Lx μ a = _
        rw [mgf_gaussianReal hmap a]
        simp
      rw [hmgf]
      refine Real.exp_le_exp.mpr ?_
      have hvar_nn : (Var[Lx; μ].toNNReal : ℝ) = Var[Lx; μ] :=
        Real.coe_toNNReal _ (variance_nonneg _ _)
      rw [hvar_nn]
      have hv : Var[Lx; μ] ≤ σ_eff ^ 2 := hvar x
      nlinarith [sq_nonneg a]
    calc
      ∫ x : E, (∫ y : E, Real.exp (a * fderiv ℝ F x y) ∂μ) ∂μ
        ≤ ∫ _x : E, Real.exp (σ_eff ^ 2 * a ^ 2 / 2) ∂μ :=
          integral_mono h_base_int.integral_prod_left (integrable_const _) h_inner
      _ = Real.exp (σ_eff ^ 2 * a ^ 2 / 2) := by simp
  have h_final : ∫ θ, (∫ p : E × E, Real.exp (a * fderiv ℝ F (γ p θ) (γ' p θ)) ∂(μ.prod μ)) ∂ν ≤
      Real.exp (σ_eff ^ 2 * a ^ 2 / 2) := by
    simp_rw [h_rot]
    rw [integral_const, probReal_univ, one_smul]
    exact h_base_le
  refine hProd_le.trans (h_outer.trans (h_final.trans_eq ?_))
  congr 1
  dsimp [a]
  ring

private lemma lipschitz_gaussian_conc {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (L : ℝ≥0)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (hσ : 0 ≤ σ) (hS : S.PosSemidef)
    (hspec : ∀ v : EuclideanSpace ℝ (Fin n), v.ofLp ⬝ᵥ S *ᵥ v.ofLp ≤ σ ^ 2 * ‖v‖ ^ 2)
    (hFlip : LipschitzWith L F) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    (∀ t : ℝ,
      ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤
        Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2)) ∧
    (∀ u : ℝ, 0 ≤ u →
      μ.real {x | u ≤ F x - ∫ y, F y ∂μ} ≤
        Real.exp (-2 * u ^ 2 / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σ ^ 2))) := by
  intro μ
  have hF_int : Integrable F μ := integrable_of_lipschitz μ hFlip
  have centered {G : EuclideanSpace ℝ (Fin n) → ℝ} (hlip : LipschitzWith L G) (t : ℝ) :
      Integrable (fun x => Real.exp (t * (G x - ∫ y, G y ∂μ))) μ :=
    integrable_exp_mul_of_lipschitz μ (L := L) (LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [dist_sub_right] using hlip.dist_le_mul x y) t
  have hExp_int := centered hFlip
  have hmgf : ∀ t : ℝ, ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤
      Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2) := by
    intro t
    let approx : ℕ → ℝ := fun k =>
      Real.exp (2 * |t| * (L : ℝ) / ((k : ℝ) + 1)) *
        Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2)
    have h_step : ∀ k : ℕ, ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤ approx k := fun k => by
      let δ : ℝ := 1 / ((k : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
        ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
      let g : EuclideanSpace ℝ (Fin n) → ℝ :=
        convolution (φ.normed volume) F (ContinuousLinearMap.lsmul ℝ ℝ) volume
      have hg_cd : ContDiff ℝ 1 g := by
        have hinf : ContDiff ℝ (↑(1 : ℕ∞)) g :=
          φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            φ.contDiff_normed hFlip.continuous.locallyIntegrable
        simpa using hinf
      have hg_lip : LipschitzWith L g := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        have hI (z : EuclideanSpace ℝ (Fin n)) :
            Integrable (fun s => φ.normed volume s * F (z - s)) volume :=
          ((φ.contDiff_normed (n := 0)).continuous.mul
            (hFlip.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
              φ.hasCompactSupport_normed.mul_right
        simp only [Real.dist_eq, g, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_sub (hI x) (hI y), ← Real.norm_eq_abs]
        calc
          _ ≤ ∫ s, φ.normed volume s * ((L : ℝ) * dist x y) :=
            norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) <|
              Filter.Eventually.of_forall fun s => by
                rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed s), ← dist_eq_norm]
                apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed s)
                simpa only [dist_sub_right] using hFlip.dist_le_mul (x - s) (y - s)
          _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]
      have hg_close : ∀ x : EuclideanSpace ℝ (Fin n), |g x - F x| ≤ (L : ℝ) * δ := fun x => by
        have hball : ∀ z ∈ Metric.ball x φ.rOut, dist (F z) (F x) ≤ (L : ℝ) * δ := fun z hz =>
          (hFlip.dist_le_mul z x).trans
            (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz).le (by positivity))
        simpa [Real.dist_eq, g] using
          φ.dist_normed_convolution_le hFlip.continuous.aestronglyMeasurable hball
      have hg_var : ∀ x : EuclideanSpace ℝ (Fin n),
          Var[fderiv ℝ g x; μ] ≤ ((L : ℝ) * σ) ^ 2 := fun x => by
        let Lx : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := fderiv ℝ g x
        let v : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm Lx
        have hv_norm : ‖v‖ = ‖Lx‖ := by simp [v]
        have hv_eq : (Lx : EuclideanSpace ℝ (Fin n) → ℝ) = fun u => ⟪v, u⟫ := by
          ext u; simp [v]
        change Var[Lx; μ] ≤ ((L : ℝ) * σ) ^ 2
        rw [hv_eq, ← covariance_self (Measurable.aemeasurable (by fun_prop)),
          ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hS]
        swap
        · exact IsGaussian.memLp_two_id
        have hspec_v := hspec v
        have hLx_norm : ‖Lx‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hg_lip
        calc
          v.ofLp ⬝ᵥ S *ᵥ v.ofLp ≤ σ ^ 2 * ‖v‖ ^ 2 := hspec_v
          _ = σ ^ 2 * ‖Lx‖ ^ 2 := by rw [hv_norm]
          _ ≤ σ ^ 2 * (L : ℝ) ^ 2 := by gcongr
          _ = ((L : ℝ) * σ) ^ 2 := by ring
      have hg_mgf := pisier_c1_mgf hS hg_cd hg_lip (mul_nonneg (by positivity) hσ) hg_var t
      have hg_int : Integrable g μ := integrable_of_lipschitz μ hg_lip
      have hint_diff : |∫ y, g y ∂μ - ∫ y, F y ∂μ| ≤ (L : ℝ) * δ := by
        rw [← integral_sub hg_int hF_int, ← Real.norm_eq_abs]
        simpa using norm_integral_le_of_norm_le_const
          (μ := μ) (f := fun y => g y - F y) (Filter.Eventually.of_forall fun y => by
            simpa [Real.norm_eq_abs] using hg_close y)
      have hdom : ∀ x : EuclideanSpace ℝ (Fin n), Real.exp (t * (F x - ∫ y, F y ∂μ)) ≤
          Real.exp (2 * |t| * (L : ℝ) * δ) * Real.exp (t * (g x - ∫ y, g y ∂μ)) := fun x => by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hd := abs_add_le (g x - F x) (-(∫ y, g y ∂μ - ∫ y, F y ∂μ))
        rw [abs_neg] at hd
        have hprod := mul_le_mul_of_nonneg_left (hd.trans (add_le_add (hg_close x) hint_diff)) (abs_nonneg t)
        rw [← abs_mul] at hprod
        linarith [(abs_le.mp hprod).1]
      have hg_exp_int := centered hg_lip t
      calc
        ∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ
          ≤ ∫ x, Real.exp (2 * |t| * (L : ℝ) * δ) * Real.exp (t * (g x - ∫ y, g y ∂μ)) ∂μ :=
            integral_mono (hExp_int t) (hg_exp_int.const_mul _) hdom
        _ = Real.exp (2 * |t| * (L : ℝ) * δ) * ∫ x, Real.exp (t * (g x - ∫ y, g y ∂μ)) ∂μ :=
            integral_const_mul _ _
        _ ≤ Real.exp (2 * |t| * (L : ℝ) * δ) *
              Real.exp (((Real.pi / 2) * ((L : ℝ) * σ)) ^ 2 * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hg_mgf (Real.exp_pos _).le
        _ = approx k := by
            dsimp [approx, δ]
            ring_nf
    have h0 : Filter.Tendsto (fun k : ℕ => 2 * |t| * (L : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    apply ge_of_tendsto (f := approx) _ (Filter.eventually_atTop.2 ⟨0, fun k _ => h_step k⟩)
    simpa [approx, Function.comp_def] using ((Real.continuous_exp.tendsto 0).comp h0).mul_const (Real.exp (((Real.pi / 2) * (L : ℝ) * σ) ^ 2 * t ^ 2 / 2))
  refine ⟨hmgf, fun u hu => ?_⟩
  have h : HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂μ)
      ⟨((Real.pi / 2) * (L : ℝ) * σ)^2, sq_nonneg _⟩ μ := ⟨hExp_int, hmgf⟩
  refine (h.measure_ge_le hu).trans_eq ?_
  change Real.exp (-u ^ 2 / (2 * ((Real.pi / 2) * (L : ℝ) * σ) ^ 2)) = _
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma posSemidef_entry_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {C : ℝ} (hdiag : ∀ i, S i i ≤ C ^ 2) (i j : Fin n) : S i j ≤ C ^ 2 := by
  let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  have hv := hS.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hv
  have hsym : S j i = S i j := (hS.1.apply j i).symm
  have hexp : v ⬝ᵥ S *ᵥ v = S i i - 2 * S i j + S j j := by
    simp only [dotProduct, Matrix.mulVec, v, Pi.sub_apply, Pi.single_apply]
    simp [Finset.sum_sub_distrib, sub_mul, mul_sub, hsym]
    ring
  rw [hexp] at hv
  linarith [hdiag i, hdiag j]

private lemma logSumExp_conc {n : ℕ} (w : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (C : ℝ)
    (hC : 0 < C) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i ≤ C ^ 2) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
    (∀ t : ℝ,
      ∫ x, Real.exp (t * (logSumExp w x - ∫ y, logSumExp w y ∂μ)) ∂μ ≤
        Real.exp (((Real.pi / 2) * C) ^ 2 * t ^ 2 / 2)) ∧
    (∀ u : ℝ, 0 ≤ u →
      μ.real {x | u ≤ |logSumExp w x - ∫ y, logSumExp w y ∂μ|} ≤
        2 * Real.exp (-2 * u ^ 2 / (Real.pi ^ 2 * C ^ 2))) ∧
    (∀ t : ℝ, 1 ≤ t ∨ t ≤ 0 →
      ∫ x, Real.exp (t * logSumExp w x) ∂μ ≤ Real.exp (C ^ 2 * t ^ 2 / 2)) := by
  intro μ
  have hZ_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < ∑ i : Fin n, w i * Real.exp (x i) := fun x => by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : (∑ i : Fin n, w i) = 0 := by simp [h]
      linarith
    have hpos_i : ∃ i : Fin n, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, w i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos_i
    refine lt_of_lt_of_le (mul_pos hi₀ (Real.exp_pos (x i₀))) ?_
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hw0 i) (Real.exp_pos (x i)).le)
      (Finset.mem_univ i₀)
  have hFc : ContDiff ℝ 1 (logSumExp w) := by
    unfold logSumExp
    refine ContDiff.log ?_ fun x => (hZ_pos x).ne'
    refine ContDiff.sum fun i _ => ?_
    have hproj_cd : ContDiff ℝ 1 (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => w i * Real.exp ((EuclideanSpace.proj i) x))
    exact contDiff_const.mul (Real.contDiff_exp.comp hproj_cd)
  have hfderiv : ∀ x v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (logSumExp w) x v =
        ∑ i : Fin n, (w i * Real.exp (x i) / ∑ j, w j * Real.exp (x j)) * v i := fun x v => by
    let Z : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ∑ i : Fin n, w i * Real.exp (z i)
    have hZ_has : HasFDerivAt Z
        (∑ i : Fin n, (w i * Real.exp (x i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
      have hexp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Real.exp (z i))
          (Real.exp (x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
        change HasFDerivAt (Real.exp ∘ fun z : EuclideanSpace ℝ (Fin n) => z i) _ x
        exact (Real.hasDerivAt_exp (x i)).comp_hasFDerivAt x hproj
      simpa [smul_smul] using hexp.const_mul (w i)
    have hlog : HasFDerivAt (logSumExp w) ((Z x)⁻¹ •
        ∑ i : Fin n, (w i * Real.exp (x i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
      hZ_has.log (hZ_pos x).ne'
    rw [hlog.fderiv]
    simp only [smul_apply, _root_.sum_apply, smul_eq_mul, Finset.mul_sum, EuclideanSpace.coe_proj]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [Z]
    ring
  have hFlip : LipschitzWith 1 (logSumExp w) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hFc.differentiable (by norm_num)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, hfderiv x v, Real.norm_eq_abs]
    let Zx := ∑ j : Fin n, w j * Real.exp (x j)
    have hZx : 0 < Zx := hZ_pos x
    calc
      |∑ i : Fin n, (w i * Real.exp (x i) / Zx) * v i|
        ≤ ∑ i : Fin n, |(w i * Real.exp (x i) / Zx) * v i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, (w i * Real.exp (x i) / Zx) * |v i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (hw0 i) (Real.exp_pos _).le) hZx.le)]
      _ ≤ ∑ i : Fin n, (w i * Real.exp (x i) / Zx) * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
            (div_nonneg (mul_nonneg (hw0 i) (Real.exp_pos _).le) hZx.le)
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      _ = (∑ i : Fin n, w i * Real.exp (x i) / Zx) * ‖v‖ := by rw [← Finset.sum_mul]
      _ = ‖v‖ := by
          rw [← Finset.sum_div, div_self hZx.ne', one_mul]
  have hvar : ∀ x : EuclideanSpace ℝ (Fin n), Var[fderiv ℝ (logSumExp w) x; μ] ≤ C ^ 2 := fun x => by
    let Zx := ∑ j : Fin n, w j * Real.exp (x j)
    have hZx : 0 < Zx := hZ_pos x
    let π : Fin n → ℝ := fun i => w i * Real.exp (x i) / Zx
    have hπ0 : ∀ i, 0 ≤ π i := fun i => div_nonneg (mul_nonneg (hw0 i) (Real.exp_pos _).le) hZx.le
    have hπ1 : ∑ i, π i = 1 := by
      simp only [π, ← Finset.sum_div]
      exact div_self hZx.ne'
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 π
    have hv_coord : ∀ i : Fin n, v.ofLp i = π i := fun _ => rfl
    have hv_eq : (fderiv ℝ (logSumExp w) x : EuclideanSpace ℝ (Fin n) → ℝ) = fun u => ⟪v, u⟫ := by
      ext u
      rw [hfderiv x u]
      simp only [PiLp.inner_apply, hv_coord, mul_comm]
      rfl
    change Var[fderiv ℝ (logSumExp w) x; μ] ≤ C ^ 2
    rw [hv_eq, ← covariance_self (Measurable.aemeasurable (by fun_prop)),
      ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hS]
    swap
    · exact IsGaussian.memLp_two_id
    simp only [dotProduct, Matrix.mulVec, hv_coord, Finset.mul_sum]
    calc
      ∑ i : Fin n, ∑ j : Fin n, π i * (S i j * π j)
        ≤ ∑ i : Fin n, ∑ j : Fin n, π i * (C ^ 2 * π j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hSij := posSemidef_entry_le hS hdiag i j
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSij (hπ0 j)) (hπ0 i)
      _ = C ^ 2 * (∑ i : Fin n, π i) * (∑ j : Fin n, π j) := by
          have hrow : ∀ i : Fin n, ∑ j : Fin n, π i * (C ^ 2 * π j) =
              (π i * C ^ 2) * ∑ j : Fin n, π j := fun i => by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
          simp_rw [hrow, ← Finset.sum_mul]
          ring
      _ = C ^ 2 := by rw [hπ1]; ring
  have hmgf := pisier_c1_mgf hS hFc hFlip hC.le hvar
  let X := fun x => logSumExp w x - ∫ y, logSumExp w y ∂μ
  have hX : HasSubgaussianMGF X ⟨((Real.pi / 2) * C)^2, sq_nonneg _⟩ μ := by
    refine ⟨fun t => integrable_exp_mul_of_lipschitz μ (L := 1) ?_ t, hmgf⟩
    exact LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [X, dist_sub_right] using hFlip.dist_le_mul x y
  refine ⟨hmgf, fun u hu => ?_, fun t ht => ?_⟩
  · have hset : {x | u ≤ |X x|} = {x | u ≤ X x} ∪ {x | u ≤ -X x} := by
      ext x
      change u ≤ |X x| ↔ u ≤ X x ∨ u ≤ -X x
      exact le_abs
    change μ.real {x | u ≤ |X x|} ≤ _
    rw [hset, two_mul]
    apply (measureReal_union_le _ _).trans
    apply (add_le_add (hX.measure_ge_le hu) (hX.neg.measure_ge_le hu)).trans_eq
    change Real.exp (-u^2 / (2 * ((Real.pi / 2) * C)^2)) + Real.exp (-u^2 / (2 * ((Real.pi / 2) * C)^2)) = _
    congr 2 <;> field_simp [Real.pi_ne_zero]
  · have h_point : ∀ x : EuclideanSpace ℝ (Fin n),
        Real.exp (t * logSumExp w x) ≤ ∑ i : Fin n, w i * Real.exp (t * x i) := fun x => by
      rcases ht with ht | ht
      · have h := Real.rpow_arith_mean_le_arith_mean_rpow univ w (fun i => Real.exp (x i))
          (fun i _ => hw0 i) hw1 (fun i _ => (Real.exp_pos _).le) ht
        simpa only [logSumExp, Real.rpow_def_of_pos (hZ_pos x), ← Real.exp_mul,
          mul_comm t] using h
      · have hj (z : Fin n → ℝ) : Real.exp (∑ i, w i * z i) ≤ ∑ i, w i * Real.exp (z i) :=
          convexOn_exp.map_sum_le (fun i _ => hw0 i) hw1 (fun i _ => Set.mem_univ (z i))
        have hmean : ∑ i, w i * x i ≤ logSumExp w x := by
          simpa only [logSumExp, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hj _)
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmean ht)).trans ?_
        simpa only [Finset.mul_sum, mul_left_comm t] using hj (fun i => t * x i)
    have h_int_x : ∀ i : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (t * x i)) μ := by
      intro i
      have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
      have heq : (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (t * x i)) =
          (fun u : ℝ => Real.exp (t * u)) ∘ (fun x => x i) := rfl
      rw [heq, ← integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable, hmp.map_eq]
      exact integrable_exp_mul_gaussianReal t
    have h_int_sum : Integrable (fun x => ∑ i : Fin n, w i * Real.exp (t * x i)) μ :=
      integrable_finsetSum Finset.univ fun i _ => (h_int_x i).const_mul (w i)
    have h_int_lhs : Integrable (fun x => Real.exp (t * logSumExp w x)) μ :=
      integrable_exp_mul_of_lipschitz μ hFlip t
    calc
      ∫ x, Real.exp (t * logSumExp w x) ∂μ
        ≤ ∫ x, ∑ i : Fin n, w i * Real.exp (t * x i) ∂μ :=
          integral_mono h_int_lhs h_int_sum h_point
      _ = ∑ i : Fin n, w i * ∫ x, Real.exp (t * x i) ∂μ := by
          rw [integral_finsetSum _ fun i _ => (h_int_x i).const_mul _]
          refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      _ ≤ ∑ i : Fin n, w i * Real.exp (C ^ 2 * t ^ 2 / 2) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
          have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
          have hmgf_i : ∫ x, Real.exp (t * x i) ∂μ =
              Real.exp (((S i i).toNNReal : ℝ) * t ^ 2 / 2) := by
            change mgf (fun x => x i) μ t = _
            rw [mgf_gaussianReal hmp.map_eq t]
            simp
          rw [hmgf_i]
          refine Real.exp_le_exp.mpr ?_
          have hSii : ((S i i).toNNReal : ℝ) ≤ C ^ 2 := by
            rw [Real.coe_toNNReal _ hS.diag_nonneg]
            exact hdiag i
          nlinarith [sq_nonneg t]
      _ = Real.exp (C ^ 2 * t ^ 2 / 2) := by rw [← Finset.sum_mul, hw1, one_mul]

end OMAProof_mo_380248

theorem OMA.solution : type_of% @OMA.S_mo_380248.main := by
  refine ⟨?_, ?_⟩
  · intro n w S C hC hw0 hw1 hS hdiag
    exact OMAProof_mo_380248.logSumExp_conc w S C hC hw0 hw1 hS hdiag
  · intro n S σ L F hσ hS hspec hFlip
    exact OMAProof_mo_380248.lipschitz_gaussian_conc S σ L F hσ hS hspec hFlip
