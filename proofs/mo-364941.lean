import OMAStatements.S_mo_364941

open OMA.S_mo_364941

namespace OMA.P_mo_364941

open MeasureTheory Filter Topology FourierTransform Laplacian BoundedContinuousFunction
open scoped SchwartzMap ComplexConjugate InnerProductSpace

/-- The real resolvent symbol `(1 + 4π²‖ξ‖²)⁻¹` on `ℝⁿ`. -/
noncomputable def resSymbol (n : ℕ) (ξ : Rn n) : ℝ :=
  (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹

lemma resSymbol_pos (n : ℕ) (ξ : Rn n) : 0 < resSymbol n ξ := by
  unfold resSymbol
  positivity

lemma resSymbol_le_one (n : ℕ) (ξ : Rn n) : resSymbol n ξ ≤ 1 := by
  unfold resSymbol
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

lemma resSymbol_mem_Icc (n : ℕ) (ξ : Rn n) : resSymbol n ξ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(resSymbol_pos n ξ).le, resSymbol_le_one n ξ⟩

lemma resSymbol_continuous (n : ℕ) : Continuous (resSymbol n) := by
  unfold resSymbol
  refine Continuous.inv₀ (by fun_prop) fun ξ => ?_
  positivity

lemma resSymbol_hasTemperateGrowth (n : ℕ) :
    (fun ξ : Rn n => (resSymbol n ξ : ℂ)).HasTemperateGrowth := by
  have h1 : (fun ξ : Rn n => (1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth := by
    have hL : Function.HasTemperateGrowth ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Rn n)) :=
      ContinuousLinearMap.hasTemperateGrowth _
    exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Rn n) (-1)).comp hL
  have h2 : (fun ξ : Rn n => (resSymbol n ξ : ℂ)) =
      Complex.ofReal ∘ (fun ξ : Rn n => (1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ (-1 : ℝ)) := by
    funext ξ
    simp only [Function.comp_apply]
    congr 1
    rw [Real.rpow_neg_one]
    unfold resSymbol
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  rw [h2]
  exact Function.Complex.hasTemperateGrowth_ofReal.comp h1

/-- The polynomial-growth symbol `1 + 4π²‖ξ‖²` as a complex function on `ℝⁿ`. -/
noncomputable def laplSymbol (n : ℕ) (ξ : Rn n) : ℂ :=
  ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)

lemma laplSymbol_hasTemperateGrowth (n : ℕ) : (laplSymbol n).HasTemperateGrowth := by
  have h1 : (fun ξ : Rn n => 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2).HasTemperateGrowth := by
    fun_prop
  exact Function.Complex.hasTemperateGrowth_ofReal.comp h1

lemma laplSymbol_mul_resSymbol (n : ℕ) (ξ : Rn n) :
    laplSymbol n ξ * (resSymbol n ξ : ℂ) = 1 := by
  unfold laplSymbol resSymbol
  have hpos : (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  norm_cast
  exact mul_inv_cancel₀ hpos

/-- Multiplication operator on `L²(ℝⁿ)` by a bounded continuous function `b : ℝⁿ →ᵇ ℂ`. -/
noncomputable def mulOp (n : ℕ) (b : Rn n →ᵇ ℂ) : L2 n →L[ℂ] L2 n :=
  LinearMap.mkContinuous
    { toFun := fun f => (b.memLp_top (μ := volume)).toLp ⇑b • f
      map_add' := fun f g => Lp.add_smul _ f g
      map_smul' := fun c f => (Lp.smul_comm c _ f).symm }
    ‖b‖
    (fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_lpSMul (r := 2) ((b.memLp_top (μ := volume)).toLp ⇑b) f,
        (b.memLp_top (μ := volume)).coeFn_toLp] with x hx hb
      change ‖(((b.memLp_top (μ := volume)).toLp ⇑b • f : L2 n) : Rn n → ℂ) x‖ ≤
        ‖b‖ * ‖(f : Rn n → ℂ) x‖
      rw [hx, Pi.smul_apply', hb, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _))

lemma mulOp_apply (n : ℕ) (b : Rn n →ᵇ ℂ) (f : L2 n) :
    mulOp n b f = (b.memLp_top (μ := volume)).toLp ⇑b • f := rfl

lemma mulOp_ae (n : ℕ) (b : Rn n →ᵇ ℂ) (f : L2 n) :
    (mulOp n b f : Rn n → ℂ) =ᵐ[volume] fun x => b x * f x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((b.memLp_top (μ := volume)).toLp ⇑b) f,
    (b.memLp_top (μ := volume)).coeFn_toLp] with x hx hb
  rw [mulOp_apply, hx, Pi.smul_apply', hb, smul_eq_mul]

lemma norm_mulOp_le (n : ℕ) (b : Rn n →ᵇ ℂ) : ‖mulOp n b‖ ≤ ‖b‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg b) _

/-- `mulOp` bundled as a star-algebra homomorphism `(ℝⁿ →ᵇ ℂ) →⋆ₐ[ℂ] (L² →L[ℂ] L²)`. -/
noncomputable def mulOpHom (n : ℕ) : (Rn n →ᵇ ℂ) →⋆ₐ[ℂ] (L2 n →L[ℂ] L2 n) where
  toFun := mulOp n
  map_one' := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae n 1 f] with x hx
    simpa using hx
  map_mul' b₁ b₂ := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae n (b₁ * b₂) f, mulOp_ae n b₁ (mulOp n b₂ f),
      mulOp_ae n b₂ f] with x h12 h1 h2
    simp only [coe_mul, Pi.mul_apply] at h12
    rw [ContinuousLinearMap.mul_apply, h12, h1, h2, mul_assoc]
  map_zero' := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae n 0 f] with x hx
    simp [hx]
  map_add' b₁ b₂ := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae n (b₁ + b₂) f, mulOp_ae n b₁ f, mulOp_ae n b₂ f,
      Lp.coeFn_add (mulOp n b₁ f) (mulOp n b₂ f)] with x h12 h1 h2 hadd
    simp only [coe_add, Pi.add_apply] at h12
    rw [ContinuousLinearMap.add_apply, hadd, Pi.add_apply, h12, h1, h2, add_mul]
  commutes' c := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [mulOp_ae n (algebraMap ℂ (Rn n →ᵇ ℂ) c) f,
      Lp.coeFn_smul c f] with x hm hs
    conv_rhs =>
      rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        ContinuousLinearMap.one_apply]
    rw [hs, Pi.smul_apply, smul_eq_mul, hm]
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' b := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro f g
    simp only [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulOp_ae n (star b) f, mulOp_ae n b g] with x hf hg
    rw [hf, hg]
    simp [RCLike.inner_apply, mul_comm, mul_left_comm]

lemma mulOpHom_continuous (n : ℕ) : Continuous (mulOpHom n) := by
  refine AddMonoidHomClass.continuous_of_bound (mulOpHom n) 1 fun b => ?_
  rw [one_mul]
  exact norm_mulOp_le n b

/-- Conjugation by the Plancherel Fourier transform on `L²(ℝⁿ)`. -/
noncomputable def conjFourier (n : ℕ) :
    (L2 n →L[ℂ] L2 n) →⋆ₐ[ℂ] (L2 n →L[ℂ] L2 n) where
  toFun T := (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
    (Lp.fourierTransformₗᵢ (Rn n) ℂ).toLinearIsometry.toContinuousLinearMap
  map_one' := by
    ext1 f
    change (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm
      ((1 : L2 n →L[ℂ] L2 n) ((Lp.fourierTransformₗᵢ (Rn n) ℂ) f)) = f
    simp
  map_mul' T₁ T₂ := by
    ext1 f
    change (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm
        ((T₁ ∘L T₂) ((Lp.fourierTransformₗᵢ (Rn n) ℂ) f)) =
      (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm
        (T₁ ((Lp.fourierTransformₗᵢ (Rn n) ℂ)
          ((Lp.fourierTransformₗᵢ (Rn n) ℂ).symm (T₂ ((Lp.fourierTransformₗᵢ (Rn n) ℂ) f)))))
    rw [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  map_zero' := by
    ext1 f
    change (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm
      ((0 : L2 n →L[ℂ] L2 n) ((Lp.fourierTransformₗᵢ (Rn n) ℂ) f)) = 0
    simp
  map_add' T₁ T₂ := by
    ext1 f
    change (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm
        ((T₁ + T₂) ((Lp.fourierTransformₗᵢ (Rn n) ℂ) f)) =
      (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm (T₁ ((Lp.fourierTransformₗᵢ (Rn n) ℂ) f)) +
      (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm (T₂ ((Lp.fourierTransformₗᵢ (Rn n) ℂ) f))
    simp
  commutes' c := by
    ext1 f
    rw [Algebra.algebraMap_eq_smul_one]
    change (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm
        ((c • (1 : L2 n →L[ℂ] L2 n)) ((Lp.fourierTransformₗᵢ (Rn n) ℂ) f)) =
      c • f
    simp
  map_star' T := by
    conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro f g
    set U := Lp.fourierTransformₗᵢ (Rn n) ℂ
    change inner ℂ (U.symm (star T (U f))) g = inner ℂ f (U.symm (T (U g)))
    rw [← U.inner_map_map (U.symm (star T (U f))) g, U.apply_symm_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    conv_rhs => rw [← U.inner_map_map f (U.symm (T (U g))), U.apply_symm_apply]

lemma conjFourier_continuous (n : ℕ) : Continuous (conjFourier n) := by
  refine AddMonoidHomClass.continuous_of_bound (conjFourier n) 1 fun T => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f => ?_
  dsimp [conjFourier]
  rw [LinearIsometryEquiv.norm_map]
  calc
    ‖T (Lp.fourierTransformₗᵢ (Rn n) ℂ f)‖ ≤ ‖T‖ * ‖Lp.fourierTransformₗᵢ (Rn n) ℂ f‖ :=
      T.le_opNorm _
    _ = ‖T‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

/-- The bounded continuous resolvent symbol `ξ ↦ (1 + 4π²‖ξ‖²)⁻¹` on `ℝⁿ`. -/
noncomputable def resSymbolBC (n : ℕ) : Rn n →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ => (resSymbol n ξ : ℂ))
    (Complex.continuous_ofReal.comp (resSymbol_continuous n))
    1
    (fun ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (resSymbol_pos n ξ).le]
      exact resSymbol_le_one n ξ)

/-- The canonical resolvent `(1 - Δ)⁻¹` on `L²(ℝⁿ)`. -/
noncomputable def R₀ (n : ℕ) : L2 n →L[ℂ] L2 n :=
  conjFourier n (mulOpHom n (resSymbolBC n))

lemma fourier_sub_laplacian_eq (n : ℕ) (u : L2 n) :
    𝓕 (Lp.toTemperedDistribution u - Δ (Lp.toTemperedDistribution u)) =
      TemperedDistribution.smulLeftCLM ℂ (laplSymbol n) (Lp.toTemperedDistribution (𝓕 u)) := by
  change fourierCLM ℂ 𝓢'(Rn n, ℂ)
    (Lp.toTemperedDistribution u - Δ (Lp.toTemperedDistribution u)) = _
  rw [map_sub, fourierCLM_apply, fourierCLM_apply, Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply,
    ← Complex.coe_smul, fourier_smul, fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq]
  ext φ
  simp only [_root_.sub_apply, _root_.smul_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  rw [← map_smul, ← map_sub]
  congr 1
  ext ξ
  have hg2 : Function.HasTemperateGrowth (fun x : Rn n => Complex.ofReal (‖x‖ ^ 2)) := by
    fun_prop
  simp only [_root_.sub_apply, _root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg2,
    SchwartzMap.smulLeftCLM_apply_apply (laplSymbol_hasTemperateGrowth n),
    smul_eq_mul, laplSymbol]
  push_cast
  ring

lemma smul_laplSymbol_mulOp_resSymbol (n : ℕ) (v : L2 n) :
    TemperedDistribution.smulLeftCLM ℂ (laplSymbol n)
        (Lp.toTemperedDistribution (mulOp n (resSymbolBC n) v)) =
      Lp.toTemperedDistribution v := by
  ext φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae n (resSymbolBC n) v] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (laplSymbol_hasTemperateGrowth n), smul_eq_mul]
  simp only [resSymbolBC, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  calc
    (laplSymbol n ξ * φ ξ) * ((resSymbol n ξ : ℂ) * v ξ)
      = φ ξ * (laplSymbol n ξ * (resSymbol n ξ : ℂ)) * v ξ := by ring
    _ = φ ξ * v ξ := by rw [laplSymbol_mul_resSymbol, mul_one]

lemma isResolvent_R₀ (n : ℕ) : IsResolvent n (R₀ n) := by
  intro ψ
  apply (fourierEquiv ℂ 𝓢'(Rn n, ℂ)).injective
  change 𝓕 (Lp.toTemperedDistribution (R₀ n ψ) - Δ (Lp.toTemperedDistribution (R₀ n ψ))) =
    𝓕 (Lp.toTemperedDistribution ψ)
  rw [fourier_sub_laplacian_eq, Lp.fourier_toTemperedDistribution_eq]
  have hF : 𝓕 (R₀ n ψ) = mulOp n (resSymbolBC n) (𝓕 ψ) := by
    unfold R₀
    dsimp [conjFourier, mulOpHom]
    exact (Lp.fourierTransformₗᵢ (Rn n) ℂ).apply_symm_apply _
  rw [hF]
  exact smul_laplSymbol_mulOp_resSymbol n (𝓕 ψ)

lemma eq_R₀_of_isResolvent (n : ℕ) (R : L2 n →L[ℂ] L2 n) (hR : IsResolvent n R) : R = R₀ n := by
  ext1 ψ
  have h1 := hR ψ
  have h2 := isResolvent_R₀ n ψ
  have hsub : Lp.toTemperedDistribution (R ψ - R₀ n ψ) -
      Δ (Lp.toTemperedDistribution (R ψ - R₀ n ψ)) = 0 := by
    have hlin : Lp.toTemperedDistribution (R ψ - R₀ n ψ) =
        Lp.toTemperedDistribution (R ψ) - Lp.toTemperedDistribution (R₀ n ψ) :=
      map_sub (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn n)) 2) _ _
    rw [hlin]
    change Lp.toTemperedDistribution (R ψ) - Lp.toTemperedDistribution (R₀ n ψ) -
      LineDeriv.laplacianCLM ℝ (Rn n) 𝓢'(Rn n, ℂ)
        (Lp.toTemperedDistribution (R ψ) - Lp.toTemperedDistribution (R₀ n ψ)) = 0
    rw [map_sub, sub_sub_sub_comm]
    change (Lp.toTemperedDistribution (R ψ) - Δ (Lp.toTemperedDistribution (R ψ))) -
      (Lp.toTemperedDistribution (R₀ n ψ) - Δ (Lp.toTemperedDistribution (R₀ n ψ))) = 0
    rw [h1, h2, sub_self]
  have hf : 𝓕 (Lp.toTemperedDistribution (R ψ - R₀ n ψ) -
      Δ (Lp.toTemperedDistribution (R ψ - R₀ n ψ))) = 0 := by
    rw [hsub, FourierTransform.fourier_zero]
  rw [fourier_sub_laplacian_eq] at hf
  have hker : Lp.toTemperedDistribution (𝓕 (R ψ - R₀ n ψ)) = 0 := by
    ext η
    let φ : 𝓢(Rn n, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun ξ => (resSymbol n ξ : ℂ)) η
    have hφ : SchwartzMap.smulLeftCLM ℂ (laplSymbol n) φ = η := by
      ext ξ
      dsimp [φ]
      rw [SchwartzMap.smulLeftCLM_apply_apply (laplSymbol_hasTemperateGrowth n),
        SchwartzMap.smulLeftCLM_apply_apply (resSymbol_hasTemperateGrowth n),
        smul_eq_mul, smul_eq_mul, ← mul_assoc, laplSymbol_mul_resSymbol, one_mul]
    have h0 := congrArg (fun T : 𝓢'(Rn n, ℂ) => T φ) hf
    simpa [TemperedDistribution.smulLeftCLM_apply_apply, hφ] using h0
  have hFzero : 𝓕 (R ψ - R₀ n ψ) = 0 := by
    have hker' : 𝓕 (R ψ - R₀ n ψ) ∈
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rn n)) 2).ker := hker
    rw [Lp.ker_toTemperedDistributionCLM_eq_bot] at hker'
    exact hker'
  have hzero : R ψ - R₀ n ψ = 0 :=
    (Lp.fourierTransformₗᵢ (Rn n) ℂ).injective (by rw [map_zero]; exact hFzero)
  exact sub_eq_zero.mp hzero

lemma R₀_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (R₀ n) := by
  rw [IsSelfAdjoint]
  unfold R₀
  rw [← map_star, ← map_star]
  congr 2
  ext ξ
  simp [resSymbolBC]

lemma R₀_isStarNormal (n : ℕ) : IsStarNormal (R₀ n) :=
  (R₀_isSelfAdjoint n).isStarNormal

/-- The compact interval `[0, 1]` embedded in `ℂ`. -/
def unitIccC : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1

lemma isCompact_unitIccC : IsCompact unitIccC :=
  isCompact_Icc.image Complex.continuous_ofReal

lemma spectrum_R₀_subset (n : ℕ) : spectrum ℂ (R₀ n) ⊆ unitIccC := by
  intro z hz
  by_contra hz'
  have hne : unitIccC.Nonempty := ⟨0, 0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  have hpos : 0 < Metric.infDist z unitIccC :=
    (isCompact_unitIccC.isClosed.notMem_iff_infDist_pos hne).mp hz'
  let d := Metric.infDist z unitIccC
  have hbound : ∀ ξ : Rn n, ‖(z - (resSymbol n ξ : ℂ))⁻¹‖ ≤ d⁻¹ := by
    intro ξ
    have hmem : (resSymbol n ξ : ℂ) ∈ unitIccC := ⟨resSymbol n ξ, resSymbol_mem_Icc n ξ, rfl⟩
    have hd : d ≤ ‖z - (resSymbol n ξ : ℂ)‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hmem
    rw [norm_inv]
    exact inv_anti₀ hpos hd
  have hcont : Continuous (fun ξ : Rn n => (z - (resSymbol n ξ : ℂ))⁻¹) := by
    refine Continuous.inv₀ (continuous_const.sub (Complex.continuous_ofReal.comp (resSymbol_continuous n))) ?_
    intro ξ h0
    have hmem : (resSymbol n ξ : ℂ) ∈ unitIccC := ⟨resSymbol n ξ, resSymbol_mem_Icc n ξ, rfl⟩
    rw [sub_eq_zero] at h0
    exact hz' (h0 ▸ hmem)
  let invBC : Rn n →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hcont d⁻¹ hbound
  let V := conjFourier n (mulOpHom n invBC)
  have hmul : invBC * (BoundedContinuousFunction.const _ z - resSymbolBC n) = 1 := by
    ext ξ
    have hne0 : z - (resSymbol n ξ : ℂ) ≠ 0 := by
      intro h0
      have hmem : (resSymbol n ξ : ℂ) ∈ unitIccC := ⟨resSymbol n ξ, resSymbol_mem_Icc n ξ, rfl⟩
      rw [sub_eq_zero] at h0
      exact hz' (h0 ▸ hmem)
    simp [invBC, resSymbolBC, inv_mul_cancel₀ hne0]
  have hmul' : (BoundedContinuousFunction.const _ z - resSymbolBC n) * invBC = 1 := by
    rw [mul_comm]
    exact hmul
  have h1 : V * (algebraMap ℂ (L2 n →L[ℂ] L2 n) z - R₀ n) = 1 := by
    have hsub : algebraMap ℂ (L2 n →L[ℂ] L2 n) z - R₀ n =
        conjFourier n (mulOpHom n (BoundedContinuousFunction.const _ z - resSymbolBC n)) := by
      rw [map_sub, map_sub]
      congr 1
      have : BoundedContinuousFunction.const (Rn n) z = algebraMap ℂ (Rn n →ᵇ ℂ) z := rfl
      rw [this, AlgHomClass.commutes, AlgHomClass.commutes]
    rw [hsub]
    dsimp [V]
    rw [← map_mul, ← map_mul, hmul, map_one, map_one]
  have h2 : (algebraMap ℂ (L2 n →L[ℂ] L2 n) z - R₀ n) * V = 1 := by
    have hsub : algebraMap ℂ (L2 n →L[ℂ] L2 n) z - R₀ n =
        conjFourier n (mulOpHom n (BoundedContinuousFunction.const _ z - resSymbolBC n)) := by
      rw [map_sub, map_sub]
      congr 1
      have : BoundedContinuousFunction.const (Rn n) z = algebraMap ℂ (Rn n →ᵇ ℂ) z := rfl
      rw [this, AlgHomClass.commutes, AlgHomClass.commutes]
    rw [hsub]
    dsimp [V]
    rw [← map_mul, ← map_mul, hmul', map_one, map_one]
  exact hz ⟨⟨algebraMap ℂ _ z - R₀ n, V, h2, h1⟩, rfl⟩

lemma continuous_resolventSymbol (g : ℝ → ℂ) (hg : Continuous g) (N : ℕ) :
    Continuous (resolventSymbol g N) := by
  have h1 : ContinuousOn (resolventSymbol g N) (Set.Ioi (0 : ℝ)) := by
    have hg1 : ContinuousOn (fun t : ℝ => g (1 / t - 1)) (Set.Ioi (0 : ℝ)) :=
      hg.comp_continuousOn ((continuousOn_const.div continuousOn_id fun t ht =>
        (Set.mem_Ioi.mp ht).ne').sub continuousOn_const)
    have hc1 : ContinuousOn (fun t : ℝ => (cutoff N (1 / t - 1) : ℂ)) (Set.Ioi (0 : ℝ)) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      unfold cutoff
      exact (continuous_const.min (continuous_const.max continuous_id)).comp_continuousOn
        (continuousOn_const.sub ((continuousOn_const.div continuousOn_id fun t ht =>
          (Set.mem_Ioi.mp ht).ne').sub continuousOn_const))
    refine (hg1.mul hc1).congr fun t ht => ?_
    simp [resolventSymbol, Set.mem_Ioi.mp ht]
  have h2 : ContinuousOn (resolventSymbol g N) (Set.Iio (1 / ((N : ℝ) + 2))) := by
    refine (continuousOn_const (c := (0 : ℂ))).congr fun t ht => ?_
    rw [Set.mem_Iio] at ht
    by_cases ht0 : 0 < t
    · have hinv : (N : ℝ) + 2 < t⁻¹ := by
        rw [← one_div, lt_div_iff₀ ht0]
        have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        linarith [(lt_div_iff₀ hN).mp ht]
      have hcut : cutoff N (t⁻¹ - 1) = 0 := by
        unfold cutoff
        have : (N : ℝ) + 1 - (t⁻¹ - 1) ≤ 0 := by linarith
        simp [max_eq_left this]
      simp [resolventSymbol, ht0, hcut]
    · simp [resolventSymbol, ht0]
  rw [← continuousOn_univ]
  have hunion : Set.Ioi (0 : ℝ) ∪ Set.Iio (1 / ((N : ℝ) + 2)) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ, iff_true]
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    rcases lt_or_ge 0 t with ht | ht
    · exact Or.inl ht
    · exact Or.inr (ht.trans_lt hpos)
  rw [← hunion]
  exact h1.union_of_isOpen h2 isOpen_Ioi isOpen_Iio

instance instCompactSpaceUnitIccC : CompactSpace unitIccC :=
  isCompact_iff_compactSpace.mp isCompact_unitIccC

/-- Pullback of `C(unitIccC, ℂ)` along `resSymbol` into `ℝⁿ →ᵇ ℂ`. -/
noncomputable def pullbackBC (n : ℕ) : C(unitIccC, ℂ) →⋆ₐ[ℂ] (Rn n →ᵇ ℂ) where
  toFun f :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ => f ⟨(resSymbol n ξ : ℂ), ⟨resSymbol n ξ, resSymbol_mem_Icc n ξ, rfl⟩⟩)
      (f.continuous.comp (Continuous.subtype_mk
        (Complex.continuous_ofReal.comp (resSymbol_continuous n)) _))
      ‖f‖
      (fun ξ => f.norm_coe_le_norm _)
  map_one' := by ext ξ; simp
  map_mul' f₁ f₂ := by ext ξ; simp
  map_zero' := by ext ξ; simp
  map_add' f₁ f₂ := by ext ξ; simp
  commutes' c := by ext ξ; rfl
  map_star' f := by ext ξ; simp

lemma pullbackBC_continuous (n : ℕ) : Continuous (pullbackBC n) := by
  refine AddMonoidHomClass.continuous_of_bound (pullbackBC n) 1 fun f => ?_
  rw [one_mul]
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f)
    (fun ξ => f.norm_coe_le_norm _)

lemma cfc_resolventSymbol_eq (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) (N : ℕ) :
    cfc (fun z : ℂ => resolventSymbol g N z.re) (R₀ n) =
      conjFourier n (mulOpHom n (pullbackBC n
        ⟨fun z : unitIccC => resolventSymbol g N z.1.re,
          (continuous_resolventSymbol g hg N).comp
            (Complex.continuous_re.comp continuous_subtype_val)⟩)) := by
  let h_spec := spectrum_R₀_subset n
  let ι : C(spectrum ℂ (R₀ n), unitIccC) :=
    ⟨Set.inclusion h_spec, continuous_inclusion h_spec⟩
  let φ₁ : C(unitIccC, ℂ) →⋆ₐ[ℂ] (L2 n →L[ℂ] L2 n) :=
    (cfcHom (R₀_isStarNormal n)).comp (ContinuousMap.compStarAlgHom' ℂ ℂ ι)
  let φ₂ : C(unitIccC, ℂ) →⋆ₐ[ℂ] (L2 n →L[ℂ] L2 n) :=
    (conjFourier n).comp ((mulOpHom n).comp (pullbackBC n))
  have hφ₁ : Continuous φ₁ :=
    (cfcHom_continuous (R₀_isStarNormal n)).comp (ContinuousMap.continuous_precomp ι)
  have hφ₂ : Continuous φ₂ :=
    (conjFourier_continuous n).comp ((mulOpHom_continuous n).comp (pullbackBC_continuous n))
  have hid : φ₁ (Polynomial.toContinuousMapOnAlgHom unitIccC Polynomial.X) =
      φ₂ (Polynomial.toContinuousMapOnAlgHom unitIccC Polynomial.X) := by
    have hX1 : φ₁ (Polynomial.toContinuousMapOnAlgHom unitIccC Polynomial.X) = R₀ n := by
      change cfcHom (R₀_isStarNormal n)
        ((Polynomial.toContinuousMapOnAlgHom unitIccC Polynomial.X).comp ι) = R₀ n
      have hcomp : (Polynomial.toContinuousMapOnAlgHom unitIccC Polynomial.X).comp ι =
          ContinuousMap.restrict (spectrum ℂ (R₀ n)) (.id ℂ) := by
        ext z
        simp [ι]
      rw [hcomp, cfcHom_id]
    have hX2 : φ₂ (Polynomial.toContinuousMapOnAlgHom unitIccC Polynomial.X) = R₀ n := by
      dsimp [φ₂, R₀]
      congr 2
      ext ξ
      simp [pullbackBC, resSymbolBC]
    rw [hX1, hX2]
  have heq := ContinuousMap.starAlgHom_ext_map_X hφ₁ hφ₂ hid
  let fN : C(unitIccC, ℂ) :=
    ⟨fun z : unitIccC => resolventSymbol g N z.1.re,
      (continuous_resolventSymbol g hg N).comp
        (Complex.continuous_re.comp continuous_subtype_val)⟩
  have hcfc : cfc (fun z : ℂ => resolventSymbol g N z.re) (R₀ n) = φ₁ fN := by
    have hcont : ContinuousOn (fun z : ℂ => resolventSymbol g N z.re) (spectrum ℂ (R₀ n)) :=
      ((continuous_resolventSymbol g hg N).comp Complex.continuous_re).continuousOn
    rw [cfc_apply (fun z : ℂ => resolventSymbol g N z.re) (R₀ n) (R₀_isStarNormal n) hcont]
    dsimp [φ₁]
    congr 1
  rw [hcfc, heq]
  rfl

lemma mulOp_cutoff_ae (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) (N : ℕ) (ψ : L2 n) :
    (mulOp n (pullbackBC n
      ⟨fun z : unitIccC => resolventSymbol g N z.1.re,
        (continuous_resolventSymbol g hg N).comp
          (Complex.continuous_re.comp continuous_subtype_val)⟩) (𝓕 ψ) : Rn n → ℂ) =ᵐ[volume]
      fun ξ => g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
        (cutoff N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ := by
  filter_upwards [mulOp_ae n _ (𝓕 ψ)] with ξ hξ
  rw [hξ]
  simp only [pullbackBC]
  have hpos : 0 < resSymbol n ξ := resSymbol_pos n ξ
  have h1 : (resSymbol n ξ)⁻¹ - 1 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    unfold resSymbol
    rw [inv_inv]
    ring
  simp [resolventSymbol, hpos, h1, mul_assoc]

lemma cutoff_eventually_one (x : ℝ) : ∀ᶠ N : ℕ in atTop, cutoff N x = 1 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge x
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  unfold cutoff
  have hle : 1 ≤ (N : ℝ) + 1 - x := by
    have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have hmax : max 0 ((N : ℝ) + 1 - x) = (N : ℝ) + 1 - x := max_eq_right (by linarith)
  rw [hmax, min_eq_left hle]

lemma cutoff_nonneg_le_one (N : ℕ) (x : ℝ) : 0 ≤ cutoff N x ∧ cutoff N x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma l2_norm_sq_eq_integral (n : ℕ) (h : L2 n) :
    ‖h‖ ^ 2 = ∫ ξ : Rn n, ‖(h : Rn n → ℂ) ξ‖ ^ 2 ∂volume := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) h, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) h h)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp [← Complex.ofReal_pow]

lemma integrable_l2_norm_sq (n : ℕ) (h : L2 n) :
    Integrable (fun ξ : Rn n => ‖(h : Rn n → ℂ) ξ‖ ^ 2) volume := by
  refine (L2.integrable_inner (𝕜 := ℂ) h h).re.congr (ae_of_all _ fun ξ => ?_)
  simp [← Complex.ofReal_pow]

lemma funcCalcGraph_R₀_eq (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) :
    funcCalcGraph n (R₀ n) g = fourierMultiplierGraph n g := by
  ext ⟨ψ, u⟩
  simp only [funcCalcGraph, fourierMultiplierGraph, Set.mem_ofPred_eq]
  have hcfc : ∀ N : ℕ, cfc (fun z : ℂ => resolventSymbol g N z.re) (R₀ n) ψ =
      (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm
        (mulOp n (pullbackBC n
          ⟨fun z : unitIccC => resolventSymbol g N z.1.re,
            (continuous_resolventSymbol g hg N).comp
              (Complex.continuous_re.comp continuous_subtype_val)⟩) (𝓕 ψ)) := by
    intro N
    rw [cfc_resolventSymbol_eq n g hg N]
    dsimp [conjFourier, mulOpHom]
    rfl
  simp_rw [hcfc]
  let f : ℕ → L2 n := fun N =>
    mulOp n (pullbackBC n
      ⟨fun z : unitIccC => resolventSymbol g N z.1.re,
        (continuous_resolventSymbol g hg N).comp
          (Complex.continuous_re.comp continuous_subtype_val)⟩) (𝓕 ψ)
  have htendsto_iff :
      Tendsto (fun N => (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm (f N)) atTop (𝓝 u) ↔
        Tendsto f atTop (𝓝 (𝓕 u)) := by
    constructor
    · intro h
      have h1 := ((Lp.fourierTransformₗᵢ (Rn n) ℂ).continuous.tendsto u).comp h
      refine h1.congr' (Eventually.of_forall fun N => ?_)
      simp
    · intro h
      have h1 := ((Lp.fourierTransformₗᵢ (Rn n) ℂ).symm.continuous.tendsto (𝓕 u)).comp h
      change Tendsto (fun N => (Lp.fourierTransformₗᵢ (Rn n) ℂ).symm (f N)) atTop
        (𝓝 ((Lp.fourierTransformₗᵢ (Rn n) ℂ).symm ((Lp.fourierTransformₗᵢ (Rn n) ℂ) u))) at h1
      simpa using h1
  rw [htendsto_iff]
  constructor
  · intro h
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
    have hmul_ae : ∀ᵐ ξ ∂volume, ∀ N : ℕ,
        (f N : Rn n → ℂ) ξ = g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
          (cutoff N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ :=
      ae_all_iff.mpr fun N => mulOp_cutoff_ae n g hg N ψ
    filter_upwards [hφ_ae, hmul_ae] with ξ hξ_lim hξ_eq
    have hcut : Tendsto (fun k => cutoff (φ k) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) atTop (𝓝 1) :=
      (tendsto_const_nhds.congr' ((cutoff_eventually_one _).mono fun _ h => h.symm)).comp
        hφ_mono.tendsto_atTop
    have hlim2 : Tendsto (fun k => (f (φ k) : Rn n → ℂ) ξ) atTop
        (𝓝 (g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ)) := by
      have hc : Tendsto (fun k => g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
          (cutoff (φ k) (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ)
          atTop (𝓝 (g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * (1 : ℂ) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ)) :=
        ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hcut)).mul
          tendsto_const_nhds)
      rw [mul_one] at hc
      exact hc.congr fun k => (hξ_eq (φ k)).symm
    exact tendsto_nhds_unique hξ_lim hlim2
  · intro h_ae
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun N => ‖f N - 𝓕 u‖ ^ 2) atTop (𝓝 0) := by
      have h_int : ∀ N, ‖f N - 𝓕 u‖ ^ 2 = ∫ ξ : Rn n, ‖((f N - 𝓕 u : L2 n) : Rn n → ℂ) ξ‖ ^ 2 ∂volume :=
        fun N => l2_norm_sq_eq_integral n (f N - 𝓕 u)
      simp_rw [h_int]
      have h_zero : (0 : ℝ) = ∫ _ : Rn n, (0 : ℝ) ∂volume := by simp
      rw [h_zero]
      refine tendsto_integral_of_dominated_convergence (fun ξ => ‖((𝓕 u : L2 n) : Rn n → ℂ) ξ‖ ^ 2)
        ?_ (integrable_l2_norm_sq n (𝓕 u)) ?_ ?_
      · intro N
        exact ((Lp.aestronglyMeasurable (f N - 𝓕 u)).norm.aemeasurable.pow_const 2).aestronglyMeasurable
      · intro N
        filter_upwards [Lp.coeFn_sub (f N) (𝓕 u), mulOp_cutoff_ae n g hg N ψ, h_ae] with ξ hsub hfN hu
        rw [hsub, Pi.sub_apply, hfN, hu, Real.norm_of_nonneg (sq_nonneg _)]
        have hdiff : g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * (cutoff N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ) *
            ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ -
            g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ =
            ((cutoff N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) *
              (g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ) := by
          push_cast; ring
        rw [hdiff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hcb := cutoff_nonneg_le_one N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)
        have hsq1 : (cutoff N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) - 1) ^ 2 ≤ 1 := by
          nlinarith [hcb.1, hcb.2]
        calc
          (cutoff N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) - 1) ^ 2 *
              ‖g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ‖ ^ 2
            ≤ 1 * ‖g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
          _ = ‖g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ‖ ^ 2 := by rw [one_mul]
      · have hsub_ae : ∀ᵐ ξ ∂volume, ∀ N : ℕ,
            ((f N - 𝓕 u : L2 n) : Rn n → ℂ) ξ = (f N : Rn n → ℂ) ξ - ((𝓕 u : L2 n) : Rn n → ℂ) ξ :=
          ae_all_iff.mpr fun N => Lp.coeFn_sub (f N) (𝓕 u)
        have hmul_ae : ∀ᵐ ξ ∂volume, ∀ N : ℕ,
            (f N : Rn n → ℂ) ξ = g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) *
              (cutoff N (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ) * ((𝓕 ψ : L2 n) : Rn n → ℂ) ξ :=
          ae_all_iff.mpr fun N => mulOp_cutoff_ae n g hg N ψ
        filter_upwards [hsub_ae, hmul_ae, h_ae] with ξ hsub hfN hu
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [cutoff_eventually_one (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)] with N hcut
        rw [hsub N, hfN N, hcut, Complex.ofReal_one, mul_one, ← hu, sub_self, norm_zero,
          zero_pow (by norm_num)]
    have hsqrt : Tendsto (fun N => √(‖f N - 𝓕 u‖ ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

end OMA.P_mo_364941

theorem OMA.solution : type_of% @OMA.S_mo_364941.main := by
  intro n
  refine ⟨⟨OMA.P_mo_364941.R₀ n, OMA.P_mo_364941.isResolvent_R₀ n⟩, ?_⟩
  intro R hR g hg
  rw [OMA.P_mo_364941.eq_R₀_of_isResolvent n R hR]
  exact OMA.P_mo_364941.funcCalcGraph_R₀_eq n g hg
