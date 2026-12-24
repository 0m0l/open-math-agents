import OMAStatements.S_arxiv_2008_04827

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

open OMA.S_arxiv_2008_04827

namespace OMA.GaussianMaximum
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev R4 := EuclideanSpace ℝ (Fin 4)

private def support (v : Fin 4 → E) (x : E) : ℝ := ⨆ i, ⟪x, v i⟫

private theorem support_le (v : Fin 4 → E) (x : E) {c : ℝ}
    (h : ∀ i, ⟪x, v i⟫ ≤ c) : support v x ≤ c := ciSup_le h

private theorem le_support (v : Fin 4 → E) (x : E) (i : Fin 4) :
    ⟪x, v i⟫ ≤ support v x := le_ciSup (Finite.bddAbove_range (fun j ↦ ⟪x, v j⟫)) i

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- The finite-supremum integrability argument is adapted from `integrable_support` in
-- Erdos20.erdos_20.R1.H2.R1.H1.R1.H3.lean.
private theorem integrable_support (v : Fin 4 → E) : Integrable (support v) (stdGaussian E) := by
  classical
  have := FiniteDimensional.complete ℝ E
  have : SecondCountableTopology E := inferInstance
  have h : support v = Finset.univ.sup' Finset.univ_nonempty (fun i (x : E) ↦ ⟪x, v i⟫) := by
    funext x
    rw [Finset.sup'_apply]
    exact (Finset.sup'_univ_eq_ciSup _).symm
  rw [h]
  refine Finset.sup'_induction Finset.univ_nonempty _ (p := fun f : E → ℝ ↦
    Integrable f (stdGaussian E)) (fun a ha b hb ↦ ha.sup hb) ?_
  exact fun i _ ↦ (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (v i)

private def width (v : Fin 4 → E) : ℝ := ∫ x, support v x ∂(stdGaussian E)

private def corr (v : Fin 4 → E) (hv : ∀ i, ‖v i‖ = 1) : CorrelationMatrix :=
  ⟨gram ℝ v, posSemidef_gram ℝ v, fun i ↦ by
    simp [gram_apply, hv i]⟩

-- A Gaussian covariance represented by a Gram matrix gives the Gaussian mean width
-- of its Gram vectors, as in Guillaume Aubrun's simplex reformulation.
private theorem integralGaussian_gram (v : Fin 4 → E) :
    (∫ x : R4, (⨆ i, x i) ∂(multivariateGaussian 0 (gram ℝ v))) = width v := by
  have := FiniteDimensional.complete ℝ E
  have : SecondCountableTopology E := inferInstance
  let L : E →L[ℝ] R4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (v i))
  have hL (x : E) (i : Fin 4) : L x i = ⟪x, v i⟫ := by
    exact real_inner_comm _ _
  have hadj (i : Fin 4) : L.adjoint (EuclideanSpace.single i 1) = v i := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]
    simpa using hL x i
  have hmap : (stdGaussian E).map L = multivariateGaussian 0 (gram ℝ v) := by
    apply IsGaussian.ext
    · rw [integral_id_multivariateGaussian', integral_map L.continuous.measurable.aemeasurable
          (by fun_prop : AEStronglyMeasurable id ((stdGaussian E).map L))]
      change (∫ x, L x ∂(stdGaussian E)) = 0
      rw [L.integral_comp_comm IsGaussian.integrable_fun_id]
      simp
    · let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro i
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro j
      change covarianceBilin ((stdGaussian E).map L) (b i) (b j) =
        covarianceBilin (multivariateGaussian 0 (gram ℝ v)) (b i) (b j)
      rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
        covarianceBilin_multivariateGaussian (posSemidef_gram ℝ v)]
      simp only [show ∀ i, b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (Fin 4) ℝ]
      change ⟪L.adjoint (EuclideanSpace.single i 1), L.adjoint (EuclideanSpace.single j 1)⟫ =
        (EuclideanSpace.single i 1).ofLp ⬝ᵥ (gram ℝ v) *ᵥ (EuclideanSpace.single j 1).ofLp
      simp [hadj, gram_apply]
  have hcont : Continuous (fun x : R4 ↦ ⨆ i, x i) := by
    have h (x : R4) : (⨆ i, x i) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) :=
      (Finset.sup'_univ_eq_ciSup _).symm
    simp only [show (fun x : R4 ↦ ⨆ i, x i) = _ from funext h]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty
      (fun i _ ↦ (EuclideanSpace.proj i).continuous)
  unfold width
  rw [← hmap, integral_map L.continuous.measurable.aemeasurable
    hcont.aestronglyMeasurable]
  congr 1
  funext x
  simp only [support, hL]

private theorem meanMaximum_corr (v : Fin 4 → E) (hv : ∀ i, ‖v i‖ = 1) :
    meanMaximum (corr v hv) = width v := integralGaussian_gram v

private theorem width_eq_of_gram {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (v : Fin 4 → E) (w : Fin 4 → F) (h : gram ℝ v = gram ℝ w) : width v = width w := by
  rw [← integralGaussian_gram v, ← integralGaussian_gram w, h]

set_option maxHeartbeats 1000000 in
private theorem exists_gram (A : CorrelationMatrix) :
    ∃ v : Fin 4 → R4, (∀ i, ‖v i‖ = 1) ∧ gram ℝ v = A.val := by
  have hA : 0 ≤ A.val := A.property.1.nonneg
  let L : R4 →L[ℝ] R4 := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A.val)
  have hself : IsSelfAdjoint L := (CFC.sqrt_nonneg A.val).isSelfAdjoint.map _
  let v : Fin 4 → R4 := fun i ↦ L (EuclideanSpace.single i 1)
  have hgram : gram ℝ v = A.val := by
    ext i j
    rw [gram_apply]
    change ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, IsSelfAdjoint.adjoint_eq hself,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def]
    change ⟪EuclideanSpace.single i 1,
      (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A.val) *
        toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A.val)) (EuclideanSpace.single j 1)⟫ = _
    rw [← map_mul, CFC.sqrt_mul_sqrt_self _ hA, inner_toEuclideanCLM]
    simp
  refine ⟨v, fun i ↦ ?_, hgram⟩
  have hd : ‖v i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ← gram_apply, hgram, A.property.2]
  nlinarith [norm_nonneg (v i)]

private def regularSites : Fin 4 → R4 :=
  fun i ↦ Real.sqrt (4 / 3) • (EuclideanSpace.single i 1 -
    (1 / 4 : ℝ) • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))

private theorem regularSites_gram (i j : Fin 4) :
    ⟪regularSites i, regularSites j⟫ = if i = j then 1 else -(1 / 3 : ℝ) := by
  have hv : ⟪(WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ)) : R4),
      WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))⟫ = 4 := by
    rw [PiLp.inner_apply]
    norm_num [Fin.sum_univ_succ]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 4 / 3 by norm_num)
  unfold regularSites
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, ← pow_two, hs]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul, hv]
  by_cases h : i = j
  · subst j
    norm_num
  · norm_num [Pi.single_apply, h, Ne.symm h]

private theorem regularSites_unit (i : Fin 4) : ‖regularSites i‖ = 1 := by
  have h := regularSites_gram i i
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (regularSites i)]

open Real Set Filter
open scoped Topology Interval

/- On a hemisphere, the angular area and first moment up to a wall with height parameter
   q contribute 1 - q and (1 - q²) / 2, respectively. Subtracting the same multiple of area
   from every region gives a quadratic score whose positive part can be bounded wall by wall. -/

private def radialCos (s : ℝ) : ℝ := s / √(1 + s ^ 2)

private theorem radialCos_sq (s : ℝ) : radialCos s ^ 2 = s ^ 2 / (1 + s ^ 2) := by
  rw [radialCos, div_pow, Real.sq_sqrt (by positivity)]

private theorem radialCos_continuous : Continuous radialCos := by
  unfold radialCos
  exact continuous_id.div (by fun_prop) (by intro s; exact (Real.sqrt_pos.2 (by positivity)).ne')

private theorem radialCos_deriv (s : ℝ) :
    HasDerivAt radialCos (1 / (√(1 + s ^ 2)) ^ 3) s := by
  have hp : 0 < 1 + s ^ 2 := by positivity
  have hd := (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).pow 2)
  have hs := hd.sqrt hp.ne'
  have h := (hasDerivAt_id s).div hs (Real.sqrt_pos.2 hp).ne'
  convert h using 1 <;> try rfl
  simp only [Pi.add_apply, Pi.pow_apply, id, zero_add, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  set y := √(1 + s ^ 2)
  have hy : y ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hp.le
  have hy0 : y ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp [hy0]
  nlinarith [hy, congrArg (fun t : ℝ ↦ y ^ 3 * t) hy]

private theorem radialCos_strictMono : StrictMono radialCos := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(radialCos_deriv s).deriv]
  positivity

private theorem radialCos_abs_le (s : ℝ) : |radialCos s| ≤ 1 := by
  have h : radialCos s ^ 2 ≤ 1 := by
    rw [radialCos_sq, div_le_one (by positivity)]
    linarith
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

private theorem radialCos_lipschitz : LipschitzWith 1 radialCos := by
  rw [← lipschitzOnWith_univ]
  apply convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s _ ↦ (radialCos_deriv s).hasDerivWithinAt)
  intro s _
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith)

private def edgeLow : ℝ := 1 / 3

private def regularRatio : ℝ := 1 / √(2 : ℝ)

private def edgeMid : ℝ := radialCos regularRatio

private def edgeProfile (p u : ℝ) : ℝ :=
  √(p ^ 2 * (1 - u ^ 2) + edgeLow ^ 2 * u ^ 2)

private def areaMultiplier : ℝ := ∫ u in (0 : ℝ)..1, edgeProfile edgeMid u

private def edgeHigh : ℝ := 2 * areaMultiplier - edgeLow

private def circumferenceMultiplier : ℝ :=
  1 / 2 - areaMultiplier + edgeLow * edgeHigh / 2

private def edgeScore (q : ℝ) : ℝ := (q - edgeLow) * (edgeHigh - q) / 2

private theorem edgeScore_eq (q : ℝ) :
    edgeScore q = (1 - q ^ 2) / 2 - areaMultiplier * (1 - q) - circumferenceMultiplier := by
  unfold edgeScore circumferenceMultiplier edgeHigh
  ring

private theorem edgeMid_sq : edgeMid ^ 2 = 1 / 3 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  unfold edgeMid
  rw [radialCos_sq]
  unfold regularRatio
  rw [div_pow, hs]
  norm_num

private theorem edgeMid_bounds : edgeLow < edgeMid ∧ edgeMid < 2 / 3 := by
  have h0 : 0 ≤ edgeMid := by unfold edgeMid radialCos regularRatio; positivity
  unfold edgeLow
  constructor <;> nlinarith [edgeMid_sq]

private theorem continuous_edgeProfile (p : ℝ) : Continuous (edgeProfile p) := by
  unfold edgeProfile
  fun_prop

private theorem edgeProfile_ge_linear {p u : ℝ} (hp : 0 ≤ p) (hu : u ∈ Icc (0 : ℝ) 1) :
    p * (1 - u ^ 2) + edgeLow * u ^ 2 ≤ edgeProfile p u := by
  have hl : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hA : 0 ≤ edgeLow := by norm_num [edgeLow]
  have hlin : 0 ≤ p * (1 - u ^ 2) + edgeLow * u ^ 2 := by positivity
  unfold edgeProfile
  rw [Real.le_sqrt hlin (by positivity)]
  nlinarith [mul_nonneg hl (mul_nonneg (sq_nonneg u) (sq_nonneg (p - edgeLow)))]

private theorem areaMultiplier_bounds :
    (edgeMid + edgeLow) / 2 < areaMultiplier ∧ areaMultiplier ≤ edgeMid := by
  have ha : 0 ≤ edgeLow := by norm_num [edgeLow]
  have hp : 0 ≤ edgeMid := ha.trans edgeMid_bounds.1.le
  have he := (continuous_edgeProfile edgeMid).intervalIntegrable (μ := volume) 0 1
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun u ↦ edgeMid * (1 - u ^ 2) + edgeLow * u ^ 2)
      (g := edgeProfile edgeMid) zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1) he
      (fun u hu ↦ edgeProfile_ge_linear hp hu)
    have hh : (∫ u in (0 : ℝ)..1, edgeMid * (1 - u ^ 2) + edgeLow * u ^ 2) =
        (2 * edgeMid + edgeLow) / 3 := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1), integral_pow]
      norm_num
      ring
    rw [hh] at h
    change _ < ∫ u in (0 : ℝ)..1, edgeProfile edgeMid u
    linarith [edgeMid_bounds.1]
  · unfold areaMultiplier
    calc
      (∫ u in (0 : ℝ)..1, edgeProfile edgeMid u) ≤
          ∫ _u in (0 : ℝ)..1, edgeMid := by
        apply intervalIntegral.integral_mono_on zero_le_one he
          (intervalIntegrable_const)
        intro u hu
        unfold edgeProfile
        rw [Real.sqrt_le_left hp]
        nlinarith [mul_nonneg (sq_nonneg u)
          (mul_nonneg (sub_nonneg.2 edgeMid_bounds.1.le) (add_nonneg hp ha))]
      _ = edgeMid := by simp

private theorem edgeLow_pos : 0 < edgeLow := by norm_num [edgeLow]

private theorem edgeHigh_bounds : edgeMid < edgeHigh ∧ edgeHigh < 1 := by
  have h := areaMultiplier_bounds
  have h' := edgeMid_bounds.2
  unfold edgeHigh
  constructor
  · linarith [h.1]
  · unfold edgeLow at *
    linarith [h.2]

private theorem circumferenceMultiplier_pos : 0 < circumferenceMultiplier := by
  have h := areaMultiplier_bounds.2.trans_lt edgeMid_bounds.2
  unfold circumferenceMultiplier edgeHigh edgeLow
  linarith

private theorem edgeScore_pos_iff (q : ℝ) : 0 < edgeScore q ↔ edgeLow < q ∧ q < edgeHigh := by
  have h := edgeMid_bounds.1.trans edgeHigh_bounds.1
  unfold edgeScore
  rw [div_pos_iff_of_pos_right (by norm_num), mul_pos_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  · intro ⟨h₁, h₂⟩
    exact Or.inl ⟨by linarith, by linarith⟩

private theorem continuous_edgeScore : Continuous edgeScore := by
  unfold edgeScore
  fun_prop

private def positiveEdgeScore (k θ : ℝ) : ℝ := max 0 (edgeScore (radialCos (k * cos θ)))

private theorem continuous_positiveEdgeScore (k : ℝ) : Continuous (positiveEdgeScore k) := by
  unfold positiveEdgeScore
  exact continuous_const.max (continuous_edgeScore.comp
    (radialCos_continuous.comp (continuous_const.mul continuous_cos)))

private def edgeIntegral (k : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(π / 2), positiveEdgeScore k θ

private theorem edgeIntegral_regular_pos : 0 < edgeIntegral regularRatio := by
  apply intervalIntegral.integral_pos (by positivity) (continuous_positiveEdgeScore _).continuousOn
    (fun _ _ ↦ le_max_left _ _)
  refine ⟨0, ⟨le_rfl, by positivity⟩, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
  simp only [cos_zero, mul_one]
  exact (edgeScore_pos_iff _).2 ⟨edgeMid_bounds.1, edgeHigh_bounds.1⟩

private def arcCoordinate (k θ : ℝ) : ℝ := sin θ / √(1 + (k * cos θ) ^ 2)

private def arcDerivative (k θ : ℝ) : ℝ :=
  (1 + k ^ 2) * cos θ / (√(1 + (k * cos θ) ^ 2)) ^ 3

private theorem arcCoordinate_deriv (k θ : ℝ) :
    HasDerivAt (arcCoordinate k) (arcDerivative k θ) θ := by
  have hc := (hasDerivAt_cos θ).const_mul k
  have hs := (hasDerivAt_const θ (1 : ℝ)).add (hc.pow 2)
  have hp : 0 < 1 + (k * cos θ) ^ 2 := by positivity
  have hd := (hasDerivAt_sin θ).div (hs.sqrt hp.ne') (Real.sqrt_pos.2 hp).ne'
  convert hd using 1 <;> try rfl
  unfold arcDerivative
  simp only [Pi.add_apply, Pi.pow_apply, zero_add, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  set y := √(1 + (k * cos θ) ^ 2) with hy
  have hy0 : y ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hy2 : y ^ 2 = 1 + (k * cos θ) ^ 2 := Real.sq_sqrt hp.le
  field_simp [hy0]
  nlinarith [congrArg (fun z : ℝ ↦ z * cos θ) hy2,
    congrArg (fun z : ℝ ↦ k^2 * cos θ * z) (cos_sq_add_sin_sq θ)]

private theorem arcCoordinate_sq_id (k θ : ℝ) :
    radialCos (k * cos θ) ^ 2 = radialCos k ^ 2 * (1 - arcCoordinate k θ ^ 2) := by
  rw [radialCos_sq, radialCos_sq, arcCoordinate, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  linear_combination k ^ 2 * (cos_sq_add_sin_sq θ)

private theorem arcCoordinate_radial {k θ : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ cos θ) :
    radialCos (k * cos θ) = √(radialCos k ^ 2 * (1 - arcCoordinate k θ ^ 2)) := by
  rw [← arcCoordinate_sq_id, Real.sqrt_sq]
  unfold radialCos
  positivity

set_option maxHeartbeats 1000000 in
private theorem edgeIntegral_deriv {k : ℝ} (hk : 0 < k) :
    HasDerivAt edgeIntegral
      (∫ θ in (0 : ℝ)..(π / 2),
        if edgeLow < radialCos (k * cos θ) ∧ radialCos (k * cos θ) < edgeHigh then
          (areaMultiplier - radialCos (k * cos θ)) * cos θ /
            (√(1 + (k * cos θ) ^ 2)) ^ 3
        else 0) k := by
  let f : ℝ → ℝ := fun θ ↦ radialCos (k * cos θ)
  let s := Ioc (0 : ℝ) (π / 2)
  have hs : MeasurableSet s := measurableSet_Ioc
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have hc (t : ℝ) : Continuous (positiveEdgeScore t) := continuous_positiveEdgeScore t
  have ht : StrictAntiOn f (Icc (0 : ℝ) (π / 2)) := by
    intro x hx y hy hxy
    apply radialCos_strictMono
    apply mul_lt_mul_of_pos_left _ hk
    exact strictAntiOn_cos ⟨hx.1, by linarith [hx.2, pi_pos]⟩
      ⟨hy.1, by linarith [hy.2, pi_pos]⟩ hxy
  have hae (c : ℝ) : ∀ᵐ θ ∂volume.restrict s, f θ ≠ c := by
    have hsub : {θ ∈ s | f θ = c}.Subsingleton := by
      intro x hx y hy
      exact ht.injOn (Ioc_subset_Icc_self hx.1) (Ioc_subset_Icc_self hy.1) (hx.2.trans hy.2.symm)
    rw [ae_restrict_iff' hs, ae_iff]
    rw [show {θ | ¬ (θ ∈ s → f θ ≠ c)} = {θ ∈ s | f θ = c} by
      ext θ; simp]
    exact hsub.measure_zero volume
  have hβ : |areaMultiplier| ≤ 1 := by
    have h := areaMultiplier_bounds
    exact abs_le.2 ⟨by linarith [edgeMid_bounds.1, edgeLow_pos], by linarith [edgeMid_bounds.2]⟩
  have hlip (θ : ℝ) : LipschitzWith 2 (fun x ↦ positiveEdgeScore x θ) := by
    have hL : LipschitzWith 2 (fun x : ℝ ↦ edgeScore (radialCos (x * cos θ))) := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro x y
      let p := radialCos (x * cos θ)
      let q := radialCos (y * cos θ)
      have e : edgeScore p - edgeScore q = (p - q) * (areaMultiplier - (p + q) / 2) := by
        unfold edgeScore edgeHigh
        ring
      change ‖edgeScore p - edgeScore q‖ ≤ _
      rw [e, Real.norm_eq_abs, abs_mul]
      have hpq : |p - q| ≤ |x - y| := by
        have h := radialCos_lipschitz.norm_sub_le (x * cos θ) (y * cos θ)
        simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul, ← sub_mul, abs_mul] using
          h.trans (by
            simp only [Real.norm_eq_abs, NNReal.coe_one, one_mul, ← sub_mul, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ))
      have hb : |areaMultiplier - (p + q) / 2| ≤ 2 := by
        calc
          _ ≤ |areaMultiplier| + |(p + q) / 2| := abs_sub _ _
          _ ≤ 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le p q, radialCos_abs_le (x * cos θ), radialCos_abs_le (y * cos θ)]
      simpa [Real.norm_eq_abs, mul_comm (2 : ℝ)] using
        mul_le_mul hpq hb (abs_nonneg _) (abs_nonneg _)
    exact hL.const_max 0
  unfold edgeIntegral
  simp only [intervalIntegral.integral_of_le hπ]
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (s := univ) (bound := fun _ ↦ (2 : ℝ))
    (F := positiveEdgeScore) (μ := volume.restrict s) univ_mem
    (Eventually.of_forall fun x ↦ (hc x).aestronglyMeasurable)
    ((hc k).integrableOn_Ioc)
    (Measurable.aestronglyMeasurable ?_)
    (Eventually.of_forall fun θ ↦ by simpa using hlip θ)
    (integrable_const _)
    ?_).2
  · have hf : Measurable f :=
      (radialCos_continuous.comp (continuous_const.mul continuous_cos)).measurable
    have hX : MeasurableSet {θ | edgeLow < f θ ∧ f θ < edgeHigh} :=
      (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
    exact Measurable.ite hX (by unfold radialCos; fun_prop) measurable_const
  · filter_upwards [hae edgeLow, hae edgeHigh] with θ hlo hhi
    let φ : ℝ → ℝ := fun x ↦ edgeScore (radialCos (x * cos θ))
    have hφ : Continuous φ := continuous_edgeScore.comp
      (radialCos_continuous.comp (continuous_id.mul continuous_const))
    have hr := (radialCos_deriv (k * cos θ)).comp k ((hasDerivAt_id k).mul_const (cos θ))
    have hpos : 0 < φ k ↔ edgeLow < f θ ∧ f θ < edgeHigh := edgeScore_pos_iff _
    by_cases h : edgeLow < f θ ∧ f θ < edgeHigh
    · rw [if_pos h]
      have hd := ((hr.sub_const edgeLow).mul (hr.const_sub edgeHigh)).div_const 2
      have he : HasDerivAt φ ((areaMultiplier - f θ) * cos θ /
          (√(1 + (k * cos θ) ^ 2)) ^ 3) k := by
        convert hd using 1 <;> try rfl
        unfold f edgeHigh
        simp only [Function.comp_apply, id, one_mul]
        ring
      apply he.congr_of_eventuallyEq
      filter_upwards [(show ContinuousAt φ k from hφ.continuousAt) (lt_mem_nhds (hpos.2 h))] with x hx
      exact max_eq_right hx.le
    · rw [if_neg h]
      have hzero : φ k ≠ 0 := by
        change (f θ - edgeLow) * (edgeHigh - f θ) / 2 ≠ 0
        exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 hlo) (sub_ne_zero.2 hhi.symm)) (by norm_num)
      have hneg : φ k < 0 := lt_of_le_of_ne (le_of_not_gt (mt hpos.1 h)) hzero
      apply (hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [(show ContinuousAt φ k from hφ.continuousAt) (gt_mem_nhds hneg)] with x hx
      exact max_eq_left hx.le

private theorem angle_radial_anti {k : ℝ} (hk : 0 < k) :
    StrictAntiOn (fun θ ↦ radialCos (k * cos θ)) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  apply radialCos_strictMono
  apply mul_lt_mul_of_pos_left _ hk
  exact strictAntiOn_cos ⟨hx.1, by linarith [hx.2, pi_pos]⟩
    ⟨hy.1, by linarith [hy.2, pi_pos]⟩ hxy

private theorem exists_cutAngle {k q : ℝ} (hq : 0 < q) (hp : q < radialCos k) :
    ∃ θ ∈ Ioo 0 (π / 2), radialCos (k * cos θ) = q := by
  have hk : 0 < k := by
    by_contra! hn
    unfold radialCos at hp
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (by positivity))) (hq.trans hp)
  let f : ℝ → ℝ := fun θ ↦ radialCos (k * cos θ)
  have hcont : Continuous f := radialCos_continuous.comp (continuous_const.mul continuous_cos)
  have hleft : f 0 = radialCos k := by simp [f]
  have hright : f (π / 2) = 0 := by simp [f, radialCos]
  have hmem : q ∈ Icc (f (π / 2)) (f 0) := by rw [hleft, hright]; exact ⟨hq.le, hp.le⟩
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ π / 2)
    hcont.continuousOn hmem
  have hl : θ ≠ 0 := by rintro rfl; rw [hleft] at heq; exact hp.ne heq.symm
  have hr : θ ≠ π / 2 := by rintro rfl; rw [hright] at heq; exact hq.ne' heq.symm
  exact ⟨θ, ⟨lt_of_le_of_ne hθ.1 hl.symm, lt_of_le_of_ne hθ.2 hr⟩, heq⟩

private theorem edge_deriv_substitution {k l r : ℝ} (hk : 0 < k)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ π / 2)
    (hcut : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      (edgeLow < radialCos (k * cos θ) ∧ radialCos (k * cos θ) < edgeHigh) ↔ θ ∈ Ioo l r) :
    (1 + k ^ 2) * deriv edgeIntegral k =
      ∫ u in arcCoordinate k l..arcCoordinate k r,
        areaMultiplier - √(radialCos k ^ 2 * (1 - u ^ 2)) := by
  let C := fun θ ↦ (areaMultiplier - radialCos (k * cos θ)) * cos θ /
    (√(1 + (k * cos θ) ^ 2)) ^ 3
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  rw [(edgeIntegral_deriv hk).deriv, intervalIntegral.integral_of_le hπ]
  have heq : (∫ θ in Ioc (0 : ℝ) (π / 2), if
      edgeLow < radialCos (k * cos θ) ∧ radialCos (k * cos θ) < edgeHigh then
      C θ else 0) = ∫ θ in l..r, C θ := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
    have he : (fun θ ↦ if
        edgeLow < radialCos (k * cos θ) ∧ radialCos (k * cos θ) < edgeHigh then
        C θ else 0) =ᵐ[volume.restrict (Ioo (0 : ℝ) (π / 2))] (Ioo l r).indicator C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      by_cases h : θ ∈ Ioo l r <;> simp [h, hcut θ hθ]
    rw [integral_congr_ae he, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlr.le]
    exact fun x hx ↦ ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩
  rw [heq, ← intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun u ↦ areaMultiplier - √(radialCos k ^ 2 * (1 - u ^ 2))
  have hg : Continuous G := by unfold G; fun_prop
  have hdc : Continuous (arcDerivative k) := by
    unfold arcDerivative
    exact (continuous_const.mul continuous_cos).div (by fun_prop) (by
      intro θ; exact pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne')
  rw [← intervalIntegral.integral_comp_mul_deriv (f := arcCoordinate k)
    (f' := arcDerivative k) (g := G) (fun θ _ ↦ arcCoordinate_deriv k θ)
    hdc.continuousOn hg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr.le]
  intro θ hθ
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.trans hr⟩
  change (1 + k ^ 2) * C θ = G (arcCoordinate k θ) * arcDerivative k θ
  unfold C G arcDerivative
  rw [← arcCoordinate_radial hk.le hc]
  ring

private theorem arcCoordinate_mono {k : ℝ} :
    StrictMonoOn (arcCoordinate k) (Icc 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact (continuousOn_of_forall_continuousAt (fun θ _ ↦ (arcCoordinate_deriv k θ).continuousAt))
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [(arcCoordinate_deriv k θ).deriv]
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    unfold arcDerivative
    positivity

private theorem arcCoordinate_zero (k : ℝ) : arcCoordinate k 0 = 0 := by simp [arcCoordinate]

-- In the angular coordinate of the derivative, the average is a strictly increasing
-- function of the maximum height as long as the positive interval starts at the center.
private theorem edge_deriv_centered {k : ℝ} (hk : 0 < k)
    (ha : edgeLow < radialCos k) (hb : radialCos k ≤ edgeHigh) :
    ∃ R : ℝ, 0 < R ∧ (1 + k ^ 2) * deriv edgeIntegral k =
      R * (areaMultiplier - ∫ u in (0 : ℝ)..1, edgeProfile (radialCos k) u) := by
  obtain ⟨r, hr, hre⟩ := exists_cutAngle edgeLow_pos ha
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have hanti := angle_radial_anti hk
  have H := edge_deriv_substitution hk (le_refl (0 : ℝ)) hr.1 hr.2.le
    (by
      intro θ hθ
      have ht := hanti ⟨le_rfl, hπ.le⟩ (Ioo_subset_Icc_self hθ) hθ.1
      simp only [cos_zero, mul_one] at ht
      rw [show (edgeLow < radialCos (k * cos θ)) ↔ θ < r from by
        rw [← hre]; exact hanti.lt_iff_gt (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hθ)]
      simp [ht.trans_le hb, hθ.1])
  rw [arcCoordinate_zero] at H
  let R := arcCoordinate k r
  have hR : 0 < R := by
    simpa [R, arcCoordinate_zero] using
      (arcCoordinate_mono (k := k)) ⟨le_rfl, hπ.le⟩ (Ioo_subset_Icc_self hr) hr.1
  refine ⟨R, hR, ?_⟩
  rw [H]
  let G : ℝ → ℝ := fun u ↦ areaMultiplier - √(radialCos k ^ 2 * (1 - u ^ 2))
  change (∫ u in (0 : ℝ)..R, G u) = _
  have hR2 := arcCoordinate_sq_id k r
  rw [hre] at hR2
  change edgeLow ^ 2 = radialCos k ^ 2 * (1 - R ^ 2) at hR2
  have hh (u : ℝ) : G (R * u) = areaMultiplier - edgeProfile (radialCos k) u := by
    unfold G edgeProfile
    congr 2
    linear_combination -u ^ 2 * hR2
  have hchange := intervalIntegral.smul_integral_comp_mul_left (f := G)
    (a := (0 : ℝ)) (b := 1) R
  simp only [mul_zero, mul_one, smul_eq_mul, hh] at hchange
  rw [← hchange]
  congr 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_edgeProfile _).intervalIntegrable _ _)]
  simp

private theorem integral_edgeProfile_strictMono :
    StrictMonoOn (fun p ↦ ∫ u in (0 : ℝ)..1, edgeProfile p u) (Ici (0 : ℝ)) := by
  intro p hp q hq hpq
  have hle (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : edgeProfile p u ≤ edgeProfile q u := by
    have h : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    unfold edgeProfile
    apply Real.sqrt_le_sqrt
    gcongr
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuous_edgeProfile p).continuousOn (continuous_edgeProfile q).continuousOn
    (fun u hu ↦ hle u (Ioc_subset_Icc_self hu)) ?_
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  simpa [edgeProfile, Real.sqrt_sq hp, Real.sqrt_sq hq] using hpq

-- When both ends of the positive interval are away from the center, the height profile
-- lies above the chord joining the two roots of the score.
set_option maxHeartbeats 1000000 in
private theorem edge_deriv_large {k : ℝ} (hk : 0 < k) (hb : edgeHigh < radialCos k) :
    deriv edgeIntegral k < 0 := by
  have hab : edgeLow < edgeHigh := edgeMid_bounds.1.trans edgeHigh_bounds.1
  obtain ⟨l, hl, hle⟩ := exists_cutAngle (edgeLow_pos.trans hab) hb
  obtain ⟨r, hr, hre⟩ := exists_cutAngle edgeLow_pos (hab.trans hb)
  have hant := angle_radial_anti hk
  have hlr : l < r := by
    apply (hant.lt_iff_gt (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hl)).1
    rwa [hre, hle]
  have H := edge_deriv_substitution hk hl.1.le hlr hr.2.le (by
    intro θ hθ
    rw [show (edgeLow < radialCos (k * cos θ)) ↔ θ < r from by
      rw [← hre]; exact hant.lt_iff_gt (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hθ)]
    rw [show (radialCos (k * cos θ) < edgeHigh) ↔ l < θ from by
      rw [← hle]; exact hant.lt_iff_gt (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hl)]
    exact and_comm)
  let L := arcCoordinate k l
  let R := arcCoordinate k r
  let Q := fun u : ℝ ↦ √(radialCos k ^ 2 * (1 - u ^ 2))
  let M := fun u : ℝ ↦ edgeLow + (edgeHigh - edgeLow) * (R - u) / (R - L)
  have hLR : L < R := arcCoordinate_mono (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hr) hlr
  have hC : Continuous Q := by unfold Q; fun_prop
  have hM : Continuous M := by unfold M; fun_prop
  have hgap (u : ℝ) : radialCos k ^ 2 * (1 - u ^ 2) - M u ^ 2 =
        ((u - L) / (R - L)) * ((R - u) / (R - L)) *
          ((radialCos k * (R - L)) ^ 2 + (edgeHigh - edgeLow) ^ 2) := by
    have hLs := arcCoordinate_sq_id k l
    have hRs := arcCoordinate_sq_id k r
    rw [hle] at hLs
    rw [hre] at hRs
    change edgeHigh ^ 2 = radialCos k ^ 2 * (1 - L ^ 2) at hLs
    change edgeLow ^ 2 = radialCos k ^ 2 * (1 - R ^ 2) at hRs
    have hpos : 0 < R - L := sub_pos.2 hLR
    unfold M
    field_simp
    linear_combination -(R - L) * ((u - L) * hRs + (R - u) * hLs)
  have hMnn (u : ℝ) (hu : u ∈ Icc L R) : 0 ≤ M u := by
    unfold M
    exact add_nonneg edgeLow_pos.le (div_nonneg
      (mul_nonneg (sub_nonneg.2 hab.le) (sub_nonneg.2 hu.2)) (sub_pos.2 hLR).le)
  have hleQ (u : ℝ) (hu : u ∈ Icc L R) : M u ≤ Q u := by
    have hprod : 0 ≤ ((u - L) / (R - L)) * ((R - u) / (R - L)) *
        ((radialCos k * (R - L)) ^ 2 + (edgeHigh - edgeLow) ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.2 hu.1) (sub_pos.2 hLR).le)
        (div_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hLR).le)) (by positivity)
    have hsq := sub_nonneg.1 ((hgap u).symm ▸ hprod)
    exact (Real.le_sqrt (hMnn u hu) ((sq_nonneg _).trans hsq)).2 hsq
  have hstrict : M ((L + R) / 2) < Q ((L + R) / 2) := by
    let u := (L + R) / 2
    have hul : L < u := by dsimp [u]; linarith
    have hur : u < R := by dsimp [u]; linarith
    have hprod : 0 < ((u - L) / (R - L)) * ((R - u) / (R - L)) *
        ((radialCos k * (R - L)) ^ 2 + (edgeHigh - edgeLow) ^ 2) :=
      mul_pos (mul_pos (div_pos (sub_pos.2 hul) (sub_pos.2 hLR))
        (div_pos (sub_pos.2 hur) (sub_pos.2 hLR)))
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (sub_pos.2 hab) _))
    have hsq := sub_pos.1 ((hgap u).symm ▸ hprod)
    have h := Real.sqrt_lt_sqrt (sq_nonneg (M u)) hsq
    simpa only [Real.sqrt_sq (hMnn u ⟨hul.le, hur.le⟩)] using h
  have hcomp : (∫ u in L..R, areaMultiplier - Q u) <
      ∫ u in L..R, areaMultiplier - M u := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hLR
      (continuous_const.sub hC).continuousOn (continuous_const.sub hM).continuousOn ?_ ?_
    · intro u hu
      apply sub_le_sub_left
      exact hleQ u (Ioc_subset_Icc_self hu)
    · exact ⟨_, ⟨by linarith, by linarith⟩, sub_lt_sub_left hstrict _⟩
  have hzero : (∫ u in L..R, areaMultiplier - M u) = 0 := by
    let P := fun u : ℝ ↦ (areaMultiplier - edgeLow) * u -
      (edgeHigh - edgeLow) / (R - L) * (R * u - u ^ 2 / 2)
    have hd (u : ℝ) : HasDerivAt P (areaMultiplier - M u) u := by
      have hu := hasDerivAt_id u
      have h := (hu.const_mul (areaMultiplier - edgeLow)).sub
        (((hu.const_mul R).sub ((hu.pow 2).div_const 2)).const_mul
          ((edgeHigh - edgeLow) / (R - L)))
      convert h using 1 <;> try rfl
      unfold M
      simp only [id, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      ((continuous_const.sub hM).intervalIntegrable _ _)]
    unfold P edgeHigh
    field_simp [sub_ne_zero.2 hLR.ne']
    ring
  rw [hzero, ← H] at hcomp
  exact neg_of_mul_neg_right hcomp (by positivity : 0 ≤ 1 + k ^ 2)

private theorem edgeIntegral_lt_regular {k : ℝ} (hk : 0 ≤ k) (hne : k ≠ regularRatio) :
    edgeIntegral k < edgeIntegral regularRatio := by
  have hr : 0 < regularRatio := by unfold regularRatio; positivity
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  by_cases ha : edgeLow < radialCos k
  swap
  · have hzero : edgeIntegral k = 0 := by
      unfold edgeIntegral
      calc
        _ = ∫ θ in (0 : ℝ)..(π / 2), (0 : ℝ) := ?_
        _ = 0 := intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hπ]
      intro θ _
      exact max_eq_left (le_of_not_gt fun h ↦
        ha ((edgeScore_pos_iff _).1 h |>.1.trans_le
          (radialCos_strictMono.monotone (by nlinarith [cos_le_one θ]))))
    simpa [hzero] using edgeIntegral_regular_pos
  have hk' : 0 < k := by
    by_contra! h
    have : k = 0 := le_antisymm h hk
    rw [this, radialCos] at ha
    simp [not_lt_of_ge edgeLow_pos.le] at ha
  have hcont (x : ℝ) (hx : 0 < x) : ContinuousAt edgeIntegral x :=
    (edgeIntegral_deriv hx).continuousAt
  rcases lt_or_gt_of_ne hne with h | h
  · apply (strictMonoOn_of_deriv_pos (D := Icc k regularRatio) (convex_Icc _ _) ?_ ?_)
      ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
    · exact continuousOn_of_forall_continuousAt (fun x hx ↦ hcont x (hk'.trans_le hx.1))
    · intro x hx
      rw [interior_Icc] at hx
      have hxr : radialCos x < edgeMid := radialCos_strictMono hx.2
      obtain ⟨R, hR, HE⟩ := edge_deriv_centered (hk'.trans hx.1)
        (ha.trans (radialCos_strictMono hx.1)) (hxr.le.trans edgeHigh_bounds.1.le)
      have hi := integral_edgeProfile_strictMono
        (show radialCos x ∈ Ici 0 from (edgeLow_pos.trans (ha.trans (radialCos_strictMono hx.1))).le)
        (show edgeMid ∈ Ici 0 from (edgeLow_pos.trans edgeMid_bounds.1).le) hxr
      have hdiff : 0 < areaMultiplier - ∫ u in (0 : ℝ)..1, edgeProfile (radialCos x) u :=
        sub_pos.2 hi
      have hpos : 0 < (1 + x ^ 2) * deriv edgeIntegral x := HE ▸ mul_pos hR hdiff
      exact pos_of_mul_pos_right hpos (by positivity)
  · apply (strictAntiOn_of_deriv_neg (D := Icc regularRatio k) (convex_Icc _ _) ?_ ?_)
      ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
    · exact continuousOn_of_forall_continuousAt (fun x hx ↦ hcont x (hr.trans_le hx.1))
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : 0 < x := hr.trans hx.1
      have hxr : edgeMid < radialCos x := radialCos_strictMono hx.1
      by_cases hb : radialCos x ≤ edgeHigh
      · obtain ⟨R, hR, HE⟩ := edge_deriv_centered hx' (edgeMid_bounds.1.trans hxr) hb
        have hi := integral_edgeProfile_strictMono
          (show edgeMid ∈ Ici 0 from (edgeLow_pos.trans edgeMid_bounds.1).le)
          (show radialCos x ∈ Ici 0 from (edgeLow_pos.trans (edgeMid_bounds.1.trans hxr)).le) hxr
        have hdiff : areaMultiplier - (∫ u in (0 : ℝ)..1, edgeProfile (radialCos x) u) < 0 :=
          sub_neg.2 hi
        have hneg : (1 + x ^ 2) * deriv edgeIntegral x < 0 := HE ▸ mul_neg_of_pos_of_neg hR hdiff
        exact neg_of_mul_neg_right hneg (by positivity)
      · exact edge_deriv_large hx' (lt_of_not_ge hb)

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem support_translate (v : Fin 4 → E) (a x : E) :
    support (fun i ↦ v i + a) x = support v x + ⟪x, a⟫ := by
  apply le_antisymm
  · apply support_le
    intro i
    rw [inner_add_right]
    exact add_le_add_left (le_support v x i) _
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ ⟪x, v i⟫)
    change ⟪x, v i⟫ = support v x at hi
    rw [← hi, ← inner_add_right]
    exact le_support (fun i ↦ v i + a) x i

-- Translation invariance follows from the vanishing Gaussian first moment, adapted from
-- `meanWidth_translate` in Erdos20.erdos_20.R1.H2.R1.H1.R1.H3.lean.
private theorem width_translate (v : Fin 4 → E) (a : E) :
    width (fun i ↦ v i + a) = width v := by
  have := FiniteDimensional.complete ℝ E
  have : SecondCountableTopology E := inferInstance
  unfold width
  simp_rw [support_translate]
  have h : (∫ x : E, ⟪x, a⟫ ∂stdGaussian E) = 0 := by
    rw [show (fun x : E ↦ ⟪x, a⟫) = fun x ↦ ⟪a, x⟫ from funext fun x ↦ real_inner_comm _ _]
    exact integral_strongDual_stdGaussian (innerSL ℝ a)
  rw [integral_add (integrable_support v)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const a), h, add_zero]

omit [BorelSpace E] in
private theorem width_smul (v : Fin 4 → E) {r : ℝ} (hr : 0 ≤ r) :
    width (fun i ↦ r • v i) = r * width v := by
  have h x : support (fun i ↦ r • v i) x = r * support v x := by
    apply le_antisymm
    · exact support_le _ _ fun i ↦ by
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (le_support v x i) hr
    · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ ⟪x, v i⟫)
      change ⟪x, v i⟫ = support v x at hi
      rw [← hi, ← real_inner_smul_right]
      exact le_support (fun i ↦ r • v i) x i
  unfold width
  simp_rw [h, integral_const_mul]

private def tetrahedron : Fin 4 → R3 :=
  fun i ↦ (Real.sqrt 3)⁻¹ • WithLp.toLp 2
    ((![(![1, 1, 1]), (![1, -1, -1]), (![-1, 1, -1]), (![-1, -1, 1])] :
      Fin 4 → Fin 3 → ℝ) i)

set_option maxHeartbeats 1000000 in
private theorem tetrahedron_gram (i j : Fin 4) :
    ⟪tetrahedron i, tetrahedron j⟫ = if i = j then 1 else -(1 / 3 : ℝ) := by
  have hs : (√(3 : ℝ)) ^ 2 = 3 := by norm_num
  have hcoef : (√(3 : ℝ))⁻¹ * (√(3 : ℝ))⁻¹ = 1 / 3 := by
    rw [← pow_two, inv_pow, hs]
    norm_num
  unfold tetrahedron
  simp only [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, hcoef]

private theorem tetrahedron_unit (i : Fin 4) : ‖tetrahedron i‖ = 1 := by
  have h := tetrahedron_gram i i
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (tetrahedron i)]

private theorem tetrahedron_width_eq : width tetrahedron = width regularSites := by
  apply width_eq_of_gram
  ext i j
  simp only [gram_apply, tetrahedron_gram, regularSites_gram]

open scoped ENNReal

private def standard : Measure ℝ := gaussianReal 0 1

private instance : IsProbabilityMeasure standard := by unfold standard; infer_instance

private def gaussianKernel (t : ℝ) : ℝ := exp (-(1 / 2) * t ^ 2)

private def radialKernel (r : ℝ) : ℝ := r * gaussianKernel r

private def radialMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (radialKernel r))

private def angleMeasure : Measure ℝ := ENNReal.ofReal (1 / (2 * π)) • volume.restrict (Ioo (-π) π)

private def polar (rθ : ℝ × ℝ) : ℝ × ℝ :=
  (rθ.1 * cos rθ.2, rθ.1 * sin rθ.2)

-- The first radial moment is evaluated by the Gaussian antiderivative, adapted from
-- `integral_mul_exp_half` in Erdos1088.erdos_1088.lean.
private theorem gaussian_radial_tail (a : ℝ) :
    (∫ r in Ioi a, radialKernel r) = gaussianKernel a := by
  let F := fun t : ℝ ↦ -gaussianKernel t
  have hderiv (x : ℝ) : HasDerivAt F (radialKernel x) x := by
    have h := ((((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) : ℝ)).exp).neg
    convert h using 1 <;> try rfl
    unfold radialKernel gaussianKernel
    simp only [id, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ -(1 / 2) * x ^ 2) atTop atBot := by
      exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg (by norm_num)
    simpa [F, gaussianKernel] using (tendsto_exp_atBot.comp h).neg
  have hi : Integrable radialKernel := by
    unfold radialKernel gaussianKernel
    exact integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hi.integrableOn hlim

private theorem radialKernel_integrable : Integrable radialKernel := by
  unfold radialKernel gaussianKernel
  exact integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private instance : IsProbabilityMeasure radialMeasure where
  measure_univ := by
    rw [radialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal radialKernel_integrable.integrableOn]
    · rw [gaussian_radial_tail]
      simp [gaussianKernel]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg hr.le (exp_pos _).le

private instance : IsFiniteMeasure angleMeasure where
  measure_univ_lt_top := by
    unfold angleMeasure
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

set_option maxHeartbeats 1000000 in
private theorem polar_map :
    (radialMeasure.prod angleMeasure).map polar = standard.prod standard := by
  -- The Gaussian density in polar coordinates is r exp(-r²/2)/(2π).
  have hp : Measurable polar := by unfold polar; fun_prop
  have hdr : Measurable (fun r ↦ ENNReal.ofReal (radialKernel r)) := by
    unfold radialKernel gaussianKernel
    fun_prop
  let D : ℝ × ℝ → ℝ≥0∞ := fun z ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2
  have hD : standard.prod standard = volume.withDensity D := by
    unfold standard D
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
      ← Measure.volume_eq_prod]
  have ha : angleMeasure = (volume.restrict (Ioo (-π) π)).withDensity
      (fun _ ↦ ENNReal.ofReal (1 / (2 * π))) := by
    rw [withDensity_const]
    rfl
  ext S hS
  rw [Measure.map_apply hp hS, radialMeasure, ha,
    prod_withDensity hdr measurable_const, Measure.prod_restrict,
    ← Measure.volume_eq_prod, withDensity_apply _ (hp hS), Measure.restrict_restrict (hp hS),
    ← polarCoord_target, hD, withDensity_apply _ hS, ← lintegral_indicator hS,
    ← lintegral_comp_polarCoord_symm]
  rw [← Measure.restrict_restrict (hp hS), ← lintegral_indicator (hp hS)]
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  rintro ⟨r, θ⟩ hrθ
  have hr : 0 < r := hrθ.1
  dsimp only
  have hpolar : polar (r, θ) = polarCoord.symm (r, θ) := rfl
  by_cases hz : polar (r, θ) ∈ S
  · rw [indicator_of_mem (show (r, θ) ∈ polar ⁻¹' S from hz),
      indicator_of_mem (show polarCoord.symm (r, θ) ∈ S from hpolar ▸ hz)]
    simp only [D, polarCoord_symm_apply, smul_eq_mul, gaussianPDF]
    have hp' : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have he : gaussianPDFReal 0 1 (r * cos θ) * gaussianPDFReal 0 1 (r * sin θ) =
        gaussianKernel r * (1 / (2 * π)) := by
      unfold gaussianPDFReal gaussianKernel
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp : exp (-(r * cos θ) ^ 2 / 2) * exp (-(r * sin θ) ^ 2 / 2) =
          exp (-(1 / 2) * r ^ 2) := by
        rw [← exp_add]
        congr 1
        linear_combination -r ^ 2 / 2 * cos_sq_add_sin_sq θ
      have hs : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
      calc
        _ = (exp (-(r * cos θ) ^ 2 / 2) * exp (-(r * sin θ) ^ 2 / 2)) /
            √(2 * π) ^ 2 := by ring
        _ = _ := by rw [hs, hexp]; ring
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), he,
      ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul
        (show 0 ≤ radialKernel r from mul_nonneg hr.le (exp_pos _).le)]
    congr 1
    unfold radialKernel
    ring
  · rw [indicator_of_notMem (show (r, θ) ∉ polar ⁻¹' S from hz),
      indicator_of_notMem (show polarCoord.symm (r, θ) ∉ S from hpolar ▸ hz)]
    simp

private theorem gaussianPDF_eq_kernel (z : ℝ) :
    gaussianPDFReal 0 1 z = (√(2 * π))⁻¹ * gaussianKernel z := by
  unfold gaussianPDFReal gaussianKernel
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private theorem integral_kernel_Ioi (d : ℝ) :
    (∫ z in Ioi (0 : ℝ), exp (-(1 / 2) * (1 + d ^ 2) * z ^ 2)) =
      √(2 * π) / (2 * √(1 + d ^ 2)) := by
  have h := integral_gaussian_Ioi ((1 / 2 : ℝ) * (1 + d ^ 2))
  simp only [neg_mul] at *
  rw [h]
  rw [show π / (1 / 2 * (1 + d ^ 2)) = 2 * π / (1 + d ^ 2) by field_simp,
    Real.sqrt_div (by positivity)]
  ring

set_option maxHeartbeats 1000000 in
private theorem radialMass (s : ℝ) (hs : 0 ≤ s) :
    (∫ r, ∫ _z in Ioi (s * r), (1 : ℝ) ∂standard ∂radialMeasure) =
      (1 - radialCos s) / 2 := by
  let K := fun z : ℝ ↦ gaussianKernel z
  have hsimp : (∫ z in Ioi (0 : ℝ), K z) = √(2 * π) / 2 := by
    simpa [K, gaussianKernel] using integral_kernel_Ioi 0
  have hnorm : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hzHalf : (∫ _z in Ioi (0 : ℝ), (1 : ℝ) ∂standard) = 1 / 2 := by
    rw [← integral_indicator measurableSet_Ioi, standard,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [gaussianPDF_eq_kernel, smul_eq_mul]
    have h (z : ℝ) : (√(2 * π))⁻¹ * K z * (Ioi 0).indicator (fun _ : ℝ ↦ (1 : ℝ)) z =
        (√(2 * π))⁻¹ * (Ioi 0).indicator K z := by
      by_cases h : z ∈ Ioi (0 : ℝ) <;> simp [h]
    rw [show (fun z ↦ ((√(2 * π))⁻¹ * gaussianKernel z) *
      (Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) z) = _ from funext h]
    rw [integral_const_mul, integral_indicator measurableSet_Ioi, hsimp]
    field_simp
  rcases eq_or_lt_of_le hs with hs0 | hs'
  · have hz : s = 0 := hs0.symm
    subst s
    simp [radialCos, hzHalf]
  have hInt : Integrable (fun p : ℝ × ℝ ↦
      ({p : ℝ × ℝ | s * p.1 < p.2}).indicator (fun _ ↦ (1 : ℝ)) p)
      (radialMeasure.prod standard) := (integrable_const _).indicator
    (measurableSet_lt (by fun_prop) measurable_snd)
  let f : ℝ → ℝ → ℝ := fun r z ↦ (Ioi (s * r)).indicator (fun _ : ℝ ↦ (1 : ℝ)) z
  suffices h : (∫ z, ∫ r, f r z ∂radialMeasure ∂standard) = (1 - radialCos s) / 2 by
    simp_rw [← integral_indicator measurableSet_Ioi]
    rw [integral_integral_swap (f := f) (by exact hInt)]
    exact h
  have hinner (z : ℝ) : (∫ r, f r z ∂radialMeasure) =
      (Ioi (0 : ℝ)).indicator (fun z ↦ 1 - K (z / s)) z := by
    have hcut : (fun r ↦ f r z) = (Iio (z / s)).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
      funext r
      have he : z ∈ Ioi (s * r) ↔ r ∈ Iio (z / s) := by
        simp only [mem_Ioi, mem_Iio, lt_div_iff₀ hs', mul_comm r s]
      by_cases hz : z ∈ Ioi (s * r)
      · simp [f, hz, he.1 hz]
      · simp [f, hz, mt he.2 hz]
    rw [hcut, radialMeasure, integral_withDensity_eq_integral_toReal_smul
      (by unfold radialKernel gaussianKernel; fun_prop : Measurable
        (fun r ↦ ENNReal.ofReal (radialKernel r)))
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hEq : (∫ r in Ioi (0 : ℝ), (ENNReal.ofReal (radialKernel r)).toReal •
        (Iio (z / s)).indicator (fun _ : ℝ ↦ (1 : ℝ)) r) =
        ∫ r in Iio (z / s) ∩ Ioi (0 : ℝ), radialKernel r := by
      rw [← Measure.restrict_restrict measurableSet_Iio, ← integral_indicator measurableSet_Iio]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [ENNReal.toReal_ofReal (show 0 ≤ radialKernel r from mul_nonneg hr.le (exp_pos _).le)]
      by_cases hh : r ∈ Iio (z / s) <;> simp [hh]
    rw [hEq]
    by_cases hz : 0 < z
    · rw [indicator_of_mem (mem_Ioi.2 hz)]
      have ht : 0 < z / s := div_pos hz hs'
      have hsum := integral_add_compl (μ := volume.restrict (Ioi (0 : ℝ)))
        (s := Iio (z / s)) measurableSet_Iio radialKernel_integrable.integrableOn
      rw [Measure.restrict_restrict measurableSet_Iio, compl_Iio,
        Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.2 (show Ici (z / s) ⊆ Ioi (0 : ℝ) from fun y hy ↦ ht.trans_le hy),
        integral_Ici_eq_integral_Ioi, gaussian_radial_tail, gaussian_radial_tail] at hsum
      have h0 : gaussianKernel 0 = 1 := by simp [gaussianKernel]
      change _ = 1 - gaussianKernel (z / s)
      linarith
    · rw [indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz),
        show Iio (z / s) ∩ Ioi (0 : ℝ) = ∅ by
          apply Set.eq_empty_iff_forall_notMem.2
          rintro x ⟨hx, hx'⟩
          exact hz (lt_of_lt_of_le hx' (le_of_lt hx) |> fun hh ↦
            (div_pos_iff_of_pos_right hs').1 hh)]
      exact setIntegral_empty
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioi, integral_sub (integrable_const _)
    (by
      apply (integrable_const (1 : ℝ)).mono'
      · unfold K gaussianKernel; fun_prop
      · exact Eventually.of_forall fun z ↦ by
          change ‖exp (-(1 / 2) * (z / s) ^ 2)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))]
  rw [hzHalf]
  have hK : (∫ z in Ioi (0 : ℝ), K (z / s) ∂standard) = radialCos s / 2 := by
    rw [← integral_indicator measurableSet_Ioi, standard,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [gaussianPDF_eq_kernel, smul_eq_mul]
    have hc (z : ℝ) : (√(2 * π))⁻¹ * K z * (Ioi 0).indicator (fun z ↦ K (z / s)) z =
        (√(2 * π))⁻¹ * (Ioi 0).indicator
          (fun z ↦ exp (-(1 / 2) * (1 + (s⁻¹) ^ 2) * z ^ 2)) z := by
      by_cases hz : z ∈ Ioi (0 : ℝ)
      · simp only [hz, indicator_of_mem, K, gaussianKernel]
        rw [mul_assoc, ← exp_add]
        congr 2
        ring
      · simp [hz]
    rw [show (fun z ↦ ((√(2 * π))⁻¹ * gaussianKernel z) *
      (Ioi 0).indicator (fun z ↦ K (z / s)) z) = _ from funext hc]
    rw [integral_const_mul, integral_indicator measurableSet_Ioi, integral_kernel_Ioi]
    have hS : √(1 + (s⁻¹) ^ 2) = √(1 + s ^ 2) / s := by
      have h : 1 + (s⁻¹) ^ 2 = (1 + s ^ 2) / s ^ 2 := by
        field_simp
        ring
      rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq hs]
    rw [hS, radialCos]
    field_simp
  rw [hK]
  ring

set_option maxHeartbeats 1000000 in
private theorem radialMoment (s : ℝ) :
    (∫ r, ∫ z in Ioi (s * r), z ∂standard ∂radialMeasure) =
      (1 - radialCos s ^ 2) / √(2 * π) := by
  have hz (r : ℝ) : (∫ z in Ioi (s * r), z ∂standard) =
      (√(2 * π))⁻¹ * gaussianKernel (s * r) := by
    rw [← integral_indicator measurableSet_Ioi, standard,
      integral_gaussianReal_eq_integral_smul (by norm_num)]
    simp_rw [gaussianPDF_eq_kernel, smul_eq_mul]
    have heq (z : ℝ) : (√(2 * π))⁻¹ * gaussianKernel z *
        (Ioi (s * r)).indicator (fun y : ℝ ↦ y) z =
        (√(2 * π))⁻¹ * (Ioi (s * r)).indicator radialKernel z := by
      by_cases hz : z ∈ Ioi (s * r)
      · simp [hz, radialKernel]; ring
      · simp [hz]
    simp_rw [heq, integral_const_mul, integral_indicator measurableSet_Ioi, gaussian_radial_tail]
  simp_rw [hz, integral_const_mul]
  unfold radialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold radialKernel gaussianKernel; fun_prop :
    Measurable fun r ↦ ENNReal.ofReal (radialKernel r))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hq : (∫ r in Ioi (0 : ℝ), (ENNReal.ofReal (radialKernel r)).toReal •
      gaussianKernel (s * r)) = (1 + s ^ 2)⁻¹ := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), r * exp (-((1 / 2) * (1 + s ^ 2)) * r ^ 2) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hr' : 0 ≤ radialKernel r := mul_nonneg hr.le (exp_pos _).le
        dsimp only
        rw [ENNReal.toReal_ofReal hr', smul_eq_mul]
        unfold radialKernel gaussianKernel
        rw [mul_assoc, ← exp_add]
        congr 2
        ring
      _ = (1 + s ^ 2)⁻¹ := by
        have h := integral_mul_cexp_neg_mul_sq
          (b := ((1 / 2 : ℝ) * (1 + s ^ 2) : ℝ)) (by rw [Complex.ofReal_re]; positivity)
        have hC : (fun r : ℝ ↦ (r : ℂ) * Complex.exp
            (-(((1 / 2 : ℝ) * (1 + s ^ 2) : ℝ) : ℂ) * (r : ℂ) ^ 2)) =
            fun r ↦ ((r * exp (-((1 / 2) * (1 + s ^ 2)) * r ^ 2) : ℝ) : ℂ) := by
          funext r
          push_cast [Complex.ofReal_exp]
          ring
        rw [hC, integral_complex_ofReal] at h
        exact_mod_cast (show _ = (((1 + s ^ 2)⁻¹ : ℝ) : ℂ) from h.trans (by push_cast; ring))
  rw [hq, radialCos_sq]
  have hp : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hp]
  ring

private theorem integral_stdGaussian_basis (b : OrthonormalBasis (Fin 3) ℝ R3)
    (f : R3 → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂stdGaussian R3) =
      ∫ y : ℝ × (ℝ × ℝ),
        f (y.1 • b 0 + y.2.1 • b 1 + y.2.2 • b 2) ∂(standard.prod (standard.prod standard)) := by
  have hm : Measurable (fun x : Fin 3 → ℝ ↦ ∑ i, x i • b i) := by fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  let μ := fun _ : Fin 3 ↦ standard
  have h := measurePreserving_piFinSuccAbove μ 0
  have h' := measurePreserving_finTwoArrow standard
  have hcomp := (MeasurePreserving.id standard).prod h'
  have he := hcomp.comp h
  let e : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ) := fun y ↦ (y 0, y 1, y 2)
  have hp : MeasurePreserving e (Measure.pi μ) (standard.prod (standard.prod standard)) := by
    convert he using 1
    funext y
    rfl
  have hF : Measurable (fun y : ℝ × (ℝ × ℝ) ↦
      f (y.1 • b 0 + y.2.1 • b 1 + y.2.2 • b 2)) := hf.comp (by fun_prop)
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by simp [Fin.sum_univ_succ, e, add_assoc]

private theorem exists_basisWith (u : R3) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 0 = u := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 ↦ u)) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ ↦ hu
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ R3 = Fintype.card (Fin 3) by simp)
  exact ⟨b, hb 0 (by simp)⟩

private def basisWith (u : R3) (hu : ‖u‖ = 1) : OrthonormalBasis (Fin 3) ℝ R3 :=
  Classical.choose (exists_basisWith u hu)

private theorem basisWith_zero (u : R3) (hu : ‖u‖ = 1) : basisWith u hu 0 = u :=
  Classical.choose_spec (exists_basisWith u hu)

private def cell (v : Fin 4 → R3) (i : Fin 4) : Set R3 :=
  {x | 0 < ⟪x, v i⟫ ∧ (∀ j, ⟪x, v j⟫ ≤ ⟪x, v i⟫) ∧
    ∀ j : Fin 4, j < i → ⟪x, v j⟫ < ⟪x, v i⟫}

private theorem measurableSet_cell (v : Fin 4 → R3) (i : Fin 4) : MeasurableSet (cell v i) := by
  have h (j : Fin 4) : Measurable (fun x : R3 ↦ ⟪x, v j⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hEq : cell v i = {x | 0 < ⟪x, v i⟫} ∩
      ((⋂ j : Fin 4, {x | ⟪x, v j⟫ ≤ ⟪x, v i⟫}) ∩
        ⋂ j : Fin 4, {x | j < i → ⟪x, v j⟫ < ⟪x, v i⟫}) := by
    ext x
    simp [cell]
  rw [hEq]
  refine (measurableSet_lt measurable_const (h i)).inter
    ((MeasurableSet.iInter fun j ↦ measurableSet_le (h j) (h i)).inter ?_)
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases hj : j < i
  · simpa only [hj, true_implies] using measurableSet_lt (h j) (h i)
  · convert (MeasurableSet.univ : MeasurableSet (univ : Set R3)) using 1
    ext x
    simp [hj]

private def closedCell (v : Fin 4 → R3) (i : Fin 4) : Set R3 :=
  {x | 0 < ⟪x, v i⟫ ∧ ∀ j, ⟪x, v j⟫ ≤ ⟪x, v i⟫}

private theorem measurableSet_closedCell (v : Fin 4 → R3) (i : Fin 4) :
    MeasurableSet (closedCell v i) := by
  have hEq : closedCell v i = {x | 0 < ⟪x, v i⟫} ∩
      ⋂ j : Fin 4, {x | ⟪x, v j⟫ ≤ ⟪x, v i⟫} := by
    ext x
    simp [closedCell]
  rw [hEq]
  have h (j : Fin 4) : Measurable (fun x : R3 ↦ ⟪x, v j⟫) :=
    (continuous_id.inner continuous_const).measurable
  exact (measurableSet_lt measurable_const (h i)).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (h j) (h i))

private theorem gaussian_inner_ne_zero {a : R3} (ha : a ≠ 0) :
    ∀ᵐ x ∂stdGaussian R3, ⟪x, a⟫ ≠ 0 := by
  let L : StrongDual ℝ R3 := innerSL ℝ a
  have hL (x : R3) : L x = ⟪x, a⟫ := by
    change ⟪a, x⟫ = ⟪x, a⟫
    exact real_inner_comm _ _
  rw [ae_iff]
  simp only [not_ne_iff]
  have hzero : (stdGaussian R3).map L {0} = 0 := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian]
    have hnorm : ‖L‖ = ‖a‖ := innerSL_apply_norm _ _
    rw [hnorm]
    have hvar : (‖a‖ ^ 2).toNNReal ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]
      exact pow_pos (norm_pos_iff.2 ha) _
    have := nullSingletonClass_gaussianReal (μ := (stdGaussian R3)[L]) hvar
    exact measure_singleton 0
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  have hset : {x : R3 | ⟪x, a⟫ = 0} = L ⁻¹' {0} := by
    ext x
    simp [hL]
  exact hset.symm ▸ hzero

private theorem cell_ae_closed (v : Fin 4 → R3) (i : Fin 4)
    (hi : ∀ j : Fin 4, j < i → v j ≠ v i) :
    cell v i =ᵐ[stdGaussian R3] closedCell v i := by
  have ht (j : Fin 4) : ∀ᵐ x ∂stdGaussian R3, j < i → ⟪x, v j⟫ ≠ ⟪x, v i⟫ := by
    by_cases hj : j < i
    · filter_upwards [gaussian_inner_ne_zero (sub_ne_zero.2 (hi j hj))] with x hx
      simpa [hj, inner_sub_right, sub_ne_zero] using hx
    · exact Eventually.of_forall fun _ h ↦ (hj h).elim
  have hT := ae_all_iff.2 ht
  filter_upwards [hT] with x hx
  apply propext
  change (0 < ⟪x, v i⟫ ∧ (∀ j, ⟪x, v j⟫ ≤ ⟪x, v i⟫) ∧
    ∀ j : Fin 4, j < i → ⟪x, v j⟫ < ⟪x, v i⟫) ↔ _
  constructor
  · exact fun h ↦ ⟨h.1, h.2.1⟩
  · exact fun h ↦ ⟨h.1, h.2, fun j hj ↦ lt_of_le_of_ne (h.2 j) (hx j hj)⟩

private theorem cell_empty (v : Fin 4 → R3) (i : Fin 4)
    (hi : ¬ ∀ j : Fin 4, j < i → v j ≠ v i) : cell v i = ∅ := by
  push Not at hi
  obtain ⟨j, hj, he⟩ := hi
  ext x
  exact ⟨fun hx ↦ (lt_irrefl _ (he ▸ hx.2.2 j hj)).elim, False.elim⟩

private theorem cell_exists (v : Fin 4 → R3) (x : R3) (hx : 0 < support v x) :
    ∃ i, x ∈ cell v i := by
  classical
  let S := Finset.univ.filter fun i : Fin 4 ↦ ⟪x, v i⟫ = support v x
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ ⟪x, v i⟫)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' hS
  have hi : ⟪x, v i⟫ = support v x := (Finset.mem_filter.1 (S.min'_mem hS)).2
  refine ⟨i, hi ▸ hx, fun j ↦ hi ▸ le_support v x j, fun j hj ↦ lt_of_le_of_ne ?_ ?_⟩
  · exact hi ▸ le_support v x j
  · intro he
    have hj' : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, he.trans hi⟩
    exact (not_lt_of_ge (S.min'_le _ hj')) hj

private theorem cell_disjoint (v : Fin 4 → R3) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (cell v i) (cell v j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hi.2.1 j)) (hj.2.2 i h)
  · exact (not_lt_of_ge (hj.2.1 i)) (hi.2.2 j h)

private def cellMass (v : Fin 4 → R3) (i : Fin 4) : ℝ :=
  ∫ _x in cell v i, (1 : ℝ) ∂stdGaussian R3

private def cellMoment (v : Fin 4 → R3) (i : Fin 4) : ℝ :=
  ∫ x in cell v i, ⟪x, v i⟫ ∂stdGaussian R3

private theorem sum_cellMass_le (v : Fin 4 → R3) : ∑ i, cellMass v i ≤ 1 := by
  let f (i : Fin 4) := (cell v i).indicator (fun _ : R3 ↦ (1 : ℝ))
  have hf (i : Fin 4) : Integrable (f i) (stdGaussian R3) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_cell v i)
  have hF : Integrable (fun x ↦ ∑ i, f i x) (stdGaussian R3) :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hf i)
  have h (x : R3) : (∑ i, f i x) ≤ 1 := by
    by_cases hx : ∃ i, x ∈ cell v i
    · obtain ⟨i, hi⟩ := hx
      rw [Finset.sum_eq_single i]
      · simp [f, hi]
      · intro j _ hji
        exact indicator_of_notMem (fun hj ↦ (Set.disjoint_left.1 (cell_disjoint v hji)) hj hi) _
      · simp
    · push Not at hx
      simp [f, indicator_of_notMem (hx _)]
  have H := integral_mono (μ := stdGaussian R3) hF (integrable_const (1 : ℝ)) h
  rw [integral_finsetSum _ (fun i _ ↦ hf i)] at H
  simpa [f, integral_indicator, measurableSet_cell, cellMass] using H

private theorem sum_cellMoment_eq (v : Fin 4 → R3) :
    ∑ i, cellMoment v i = ∫ x, max 0 (support v x) ∂stdGaussian R3 := by
  simp only [cellMoment, ← integral_indicator (measurableSet_cell v _)]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    by_cases hx : 0 < support v x
    · obtain ⟨i, hi⟩ := cell_exists v x hx
      rw [Finset.sum_eq_single i, max_eq_right hx.le]
      · rw [indicator_of_mem hi]
        exact le_antisymm (le_support _ _ _) (support_le _ _ hi.2.1)
      · intro j _ hji
        exact indicator_of_notMem (fun hj ↦ (Set.disjoint_left.1 (cell_disjoint v hji)) hj hi) _
      · simp
    · have hx' (i : Fin 4) : x ∉ cell v i := fun hi ↦ hx (hi.1.trans_le (le_support _ _ _))
      simp [indicator_of_notMem (hx' _), max_eq_left (le_of_not_gt hx)]
  · intro i _
    exact (IsGaussian.integrable_fun_id (μ := stdGaussian R3)).inner_const (v i) |>.indicator
      (measurableSet_cell v i)

private theorem width_le_sum_cellMoment (v : Fin 4 → R3) : width v ≤ ∑ i, cellMoment v i := by
  rw [sum_cellMoment_eq]
  exact integral_mono (integrable_support v) ((integrable_const _).sup (integrable_support v))
    (fun _ ↦ le_max_right _ _)

set_option maxHeartbeats 1000000 in
private theorem integral_polarCell (v : Fin 4 → R3) (hv : ∀ i, ‖v i‖ = 1) (i : Fin 4)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hb : b 0 = v i)
    (f : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable f standard) :
    (∫ x in closedCell v i, f ⟪x, v i⟫ ∂stdGaussian R3) =
      ∫ θ, ∫ r, ∫ z in Ioi
        ((⨆ j : Fin 4, (cos θ * ⟪b 1, v j⟫ + sin θ * ⟪b 2, v j⟫) /
          (1 - ⟪v i, v j⟫)) * r), f z ∂standard ∂radialMeasure ∂angleMeasure := by
  rw [← integral_indicator (measurableSet_closedCell v i)]
  let g : R3 → ℝ := (closedCell v i).indicator (fun x ↦ f ⟪x, v i⟫)
  have hg : Measurable g := (hf.comp (by fun_prop)).indicator (measurableSet_closedCell v i)
  change (∫ x, g x ∂stdGaussian R3) = _
  rw [integral_stdGaussian_basis b g hg]
  let P : ℝ × (ℝ × ℝ) → R3 := fun y ↦
    y.1 • b 0 + y.2.1 • b 1 + y.2.2 • b 2
  have hP : Measurable P := by unfold P; fun_prop
  have hpolar : MeasurePreserving polar (radialMeasure.prod angleMeasure) (standard.prod standard) :=
    ⟨by unfold polar; fun_prop, polar_map⟩
  have hmp := (MeasurePreserving.id standard).prod hpolar
  change (∫ y, g (P y) ∂(standard.prod (standard.prod standard))) = _
  have hGP : Measurable (fun y ↦ g (P y)) := hg.comp hP
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hGP.aestronglyMeasurable]
  let F : ℝ × (ℝ × ℝ) → ℝ := fun y ↦ g (P (Prod.map id polar y))
  change (∫ y, F y ∂(standard.prod (radialMeasure.prod angleMeasure))) = _
  have hon := orthonormal_iff_ite.1 b.orthonormal
  have hfirst (y : ℝ × (ℝ × ℝ)) : ⟪P y, v i⟫ = y.1 := by
    rw [← hb]
    simp [P, inner_add_left, real_inner_smul_left, hon]
  have hFi : Integrable F (standard.prod (radialMeasure.prod angleMeasure)) := by
    let A := (P ∘ Prod.map (id : ℝ → ℝ) polar) ⁻¹' closedCell v i
    have hA : MeasurableSet A := (measurableSet_closedCell v i).preimage (hP.comp hmp.measurable)
    have hIf : Integrable (fun y : ℝ × (ℝ × ℝ) ↦ f y.1)
        (standard.prod (radialMeasure.prod angleMeasure)) := hfi.comp_fst _
    apply (hIf.indicator hA).congr
    apply Eventually.of_forall
    intro y
    by_cases hy : P (Prod.map id polar y) ∈ closedCell v i
    · have hy' : y ∈ A := hy
      simp only [F, g, indicator_of_mem hy, indicator_of_mem hy', hfirst, Prod.map_fst, id_eq]
    · have hy' : y ∉ A := hy
      simp [F, g, hy, hy']
  rw [integral_prod_symm _ hFi, integral_prod_symm _ hFi.integral_prod_right]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  apply integral_congr_ae
  have hae : ∀ᵐ r ∂radialMeasure, 0 < r := by
    unfold radialMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hae] with r hr
  let s : Fin 4 → ℝ := fun j ↦ (cos θ * ⟪b 1, v j⟫ + sin θ * ⟪b 2, v j⟫) / (1 - ⟪v i, v j⟫)
  let t := (⨆ j, s j) * r
  have hsi : s i = 0 := by
    have hu : ‖v i‖ = 1 := hv i
    simp [s, hu]
  have ht : 0 ≤ t := by
    apply mul_nonneg _ hr.le
    exact hsi ▸ le_ciSup (Finite.bddAbove_range s) i
  change (∫ z, F (z, r, θ) ∂standard) = ∫ z in Ioi t, f z ∂standard
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  have : NullSingletonClass standard := nullSingletonClass_gaussianReal one_ne_zero
  filter_upwards [standard.ae_ne t] with z hz
  have hset : P (Prod.map id polar (z, r, θ)) ∈ closedCell v i ↔ t < z := by
    change (0 < ⟪P (Prod.map id polar (z, r, θ)), v i⟫ ∧
      ∀ j, ⟪P (Prod.map id polar (z, r, θ)), v j⟫ ≤
        ⟪P (Prod.map id polar (z, r, θ)), v i⟫) ↔ _
    rw [hfirst]
    change (0 < z ∧ ∀ j, ⟪P (Prod.map id polar (z, r, θ)), v j⟫ ≤ z) ↔ _
    have hV (j : Fin 4) :
        ⟪P (Prod.map id polar (z, r, θ)), v j⟫ =
          z * ⟪v i, v j⟫ + r * (cos θ * ⟪b 1, v j⟫ + sin θ * ⟪b 2, v j⟫) := by
      simp [P, polar, hb, inner_add_left, real_inner_smul_left]
      ring
    have hc (j : Fin 4) (h : v i ≠ v j) : 0 < 1 - ⟪v i, v j⟫ := by
      have hp := norm_pos_iff.2 (sub_ne_zero.2 h)
      have hh := norm_sub_sq_real (v i) (v j)
      rw [hv, hv] at hh
      nlinarith
    constructor
    · rintro ⟨hzpos, h⟩
      suffices hh : (⨆ j, s j) ≤ z / r by
        have : t ≤ z := (le_div_iff₀ hr).1 hh
        exact lt_of_le_of_ne this (Ne.symm hz)
      apply ciSup_le
      intro j
      by_cases hEq : v i = v j
      · have hj : s j = 0 := by simp [s, ← hEq, hv]
        rw [hj]
        positivity
      · have hh := h j
        rw [hV] at hh
        change (_ / (1 - ⟪v i, v j⟫)) ≤ z / r
        rw [div_le_div_iff₀ (hc j hEq) hr]
        linarith
    · intro hzpos
      refine ⟨ht.trans_lt hzpos, fun j ↦ ?_⟩
      by_cases hEq : v i = v j
      · rw [← hEq, hfirst]
        rfl
      · have hj := le_ciSup (Finite.bddAbove_range s) j
        have hh : s j ≤ z / r := hj.trans ((le_div_iff₀ hr).2 hzpos.le)
        change (_ / (1 - ⟪v i, v j⟫)) ≤ z / r at hh
        rw [div_le_div_iff₀ (hc j hEq) hr] at hh
        rw [hV]
        linarith
  by_cases hz' : t < z
  · simp only [F, g, indicator_of_mem (hset.2 hz'), hfirst, Prod.map_fst, id_eq,
      indicator_of_mem (mem_Ioi.2 hz')]
  · simp only [F, g, indicator_of_notMem (mt hset.1 hz'),
      indicator_of_notMem (show z ∉ Ioi t from hz')]

private def slope (v : Fin 4 → R3) (i : Fin 4) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (j : Fin 4) (θ : ℝ) : ℝ :=
  (cos θ * ⟪b 1, v j⟫ + sin θ * ⟪b 2, v j⟫) / (1 - ⟪v i, v j⟫)

private def slopeNorm (v : Fin 4 → R3) (i : Fin 4) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (j : Fin 4) : ℝ :=
  √((⟪b 1, v j⟫ / (1 - ⟪v i, v j⟫)) ^ 2 + (⟪b 2, v j⟫ / (1 - ⟪v i, v j⟫)) ^ 2)

private theorem slope_self (v : Fin 4 → R3) (i : Fin 4) (hi : ‖v i‖ = 1)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (θ : ℝ) : slope v i b i θ = 0 := by
  simp [slope, hi]

private theorem continuous_slope (v : Fin 4 → R3) (i j : Fin 4)
    (b : OrthonormalBasis (Fin 3) ℝ R3) : Continuous (slope v i b j) := by
  unfold slope
  fun_prop

private def cellProfile (v : Fin 4 → R3) (i : Fin 4)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (θ : ℝ) : ℝ :=
  radialCos (⨆ j, slope v i b j θ)

private theorem continuous_cellProfile (v : Fin 4 → R3) (i : Fin 4)
    (b : OrthonormalBasis (Fin 3) ℝ R3) : Continuous (cellProfile v i b) := by
  unfold cellProfile
  apply radialCos_continuous.comp
  have h (θ : ℝ) : (⨆ j, slope v i b j θ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ slope v i b j θ) :=
    (Finset.sup'_univ_eq_ciSup _).symm
  rw [show (fun θ ↦ ⨆ j, slope v i b j θ) = _ from funext h]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty
    (fun j _ ↦ continuous_slope v i j b)

private theorem slopeNorm_sq {v : Fin 4 → R3} (hv : ∀ i, ‖v i‖ = 1)
    {i j : Fin 4} (b : OrthonormalBasis (Fin 3) ℝ R3) (hb : b 0 = v i)
    (h : v i ≠ v j) :
    slopeNorm v i b j ^ 2 = (1 + ⟪v i, v j⟫) / (1 - ⟪v i, v j⟫) := by
  let c := ⟪v i, v j⟫
  have hC : 0 < 1 - c := by
    have hnorm : 0 < ‖v i - v j‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    have hd := norm_sub_sq_real (v i) (v j)
    rw [hv, hv] at hd
    change _ = 1 ^ 2 - 2 * c + 1 ^ 2 at hd
    nlinarith
  let A := ⟪b 1, v j⟫
  let B := ⟪b 2, v j⟫
  have hsum : c ^ 2 + A ^ 2 + B ^ 2 = 1 := by
    have ht := b.sum_sq_inner_right (v j)
    rw [hv, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at ht
    simpa [c, A, B, hb, Fin.sum_univ_zero, add_assoc] using ht
  unfold slopeNorm
  change √((A / (1 - c)) ^ 2 + (B / (1 - c)) ^ 2) ^ 2 = _
  rw [Real.sq_sqrt (by positivity)]
  change _ = (1 + c) / (1 - c)
  field_simp [hC.ne']
  linear_combination hsum

private theorem slopeNorm_eq_regular {v : Fin 4 → R3} (hv : ∀ i, ‖v i‖ = 1)
    {i j : Fin 4} (b : OrthonormalBasis (Fin 3) ℝ R3) (hb : b 0 = v i) :
    slopeNorm v i b j = regularRatio ↔ ⟪v i, v j⟫ = -(1 / 3 : ℝ) := by
  have hr : 0 < regularRatio := by unfold regularRatio; positivity
  have hrs : regularRatio ^ 2 = 1 / 2 := by
    unfold regularRatio
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  by_cases h : v i = v j
  · have he : ⟪v i, v j⟫ = 1 := by rw [← h, real_inner_self_eq_norm_sq, hv]; norm_num
    norm_num [slopeNorm, he, hr.ne]
  have hsq := slopeNorm_sq hv b hb h
  have hC : 1 - ⟪v i, v j⟫ ≠ 0 := by
    intro hz
    have hd := norm_sub_sq_real (v i) (v j)
    rw [hv, hv] at hd
    have ht : v i - v j = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (v i - v j)])
    exact h (sub_eq_zero.1 ht)
  constructor
  · intro hk
    rw [hk, hrs, eq_div_iff hC] at hsq
    linarith
  · intro hc
    rw [hc] at hsq
    norm_num at hsq
    have hnn : 0 ≤ slopeNorm v i b j := Real.sqrt_nonneg _
    nlinarith

private theorem angular_edgeIntegral (v : Fin 4 → R3) (i j : Fin 4)
    (b : OrthonormalBasis (Fin 3) ℝ R3) :
    (∫ θ in (-π)..π, max 0 (edgeScore (radialCos (slope v i b j θ)))) =
      2 * edgeIntegral (slopeNorm v i b j) := by
  let a := ⟪b 1, v j⟫ / (1 - ⟪v i, v j⟫)
  let d := ⟪b 2, v j⟫ / (1 - ⟪v i, v j⟫)
  let z : ℂ := ⟨a, d⟩
  let k := slopeNorm v i b j
  have hk : k = ‖z‖ := by
    simp [k, slopeNorm, z, Complex.norm_def, Complex.normSq_apply, pow_two, a, d]
  have hθ (θ : ℝ) : slope v i b j θ = k * cos (θ - z.arg) := by
    rw [hk, cos_sub]
    have hc := Complex.norm_mul_cos_arg z
    have hs := Complex.norm_mul_sin_arg z
    calc
      slope v i b j θ = cos θ * a + sin θ * d := by
        simp [slope, a, d, add_div, mul_div_assoc]
      _ = ‖z‖ * (cos θ * cos z.arg + sin θ * sin z.arg) := by
        change ‖z‖ * cos z.arg = a at hc
        change ‖z‖ * sin z.arg = d at hs
        rw [← hc, ← hs]
        ring
  have hp : Function.Periodic (positiveEdgeScore k) (2 * π) := by
    intro x
    simp [positiveEdgeScore, cos_add_two_pi]
  simp_rw [hθ]
  change (∫ θ in (-π)..π, positiveEdgeScore k (θ - z.arg)) = 2 * edgeIntegral k
  rw [intervalIntegral.integral_comp_sub_right]
  rw [show π - z.arg = (-π - z.arg) + 2 * π by ring,
    hp.intervalIntegral_add_eq (-π - z.arg) (-π), show -π + 2 * π = π by ring]
  have hint := (continuous_positiveEdgeScore k).intervalIntegrable (μ := volume)
  have heven : (∫ θ in (-π)..(0 : ℝ), positiveEdgeScore k θ) = ∫ θ in (0 : ℝ)..π, positiveEdgeScore k θ := by
    have h := intervalIntegral.integral_comp_neg (f := positiveEdgeScore k) (a := (0 : ℝ)) (b := π)
    simpa [positiveEdgeScore, cos_neg] using h.symm
  have hzero : (∫ θ in π / 2..π, positiveEdgeScore k θ) = 0 := by
    calc
      _ = ∫ θ in π / 2..π, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by linarith [pi_pos] : π / 2 ≤ π)]
        intro θ hθ
        have hc : cos θ ≤ 0 := by
          have h := antitoneOn_cos (show π / 2 ∈ Icc (0 : ℝ) π by constructor <;> linarith [pi_pos])
            ⟨by linarith [hθ.1, pi_pos], hθ.2⟩ hθ.1
          simpa using h
        have hk' : 0 ≤ k := Real.sqrt_nonneg _
        apply max_eq_left
        apply le_of_not_gt
        intro hh
        have hq : radialCos (k * cos θ) ≤ 0 := by
          unfold radialCos
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk' hc) (by positivity)
        exact (not_lt_of_ge (hq.trans edgeLow_pos.le)) ((edgeScore_pos_iff _).1 hh).1
      _ = 0 := intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-π) 0) (hint 0 π), heven,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (π / 2)) (hint (π / 2) π),
    hzero, add_zero]
  unfold edgeIntegral
  ring

private def momentScale : ℝ := π * √(2 * π)

private def massScale : ℝ := 4 * π

private theorem momentScale_pos : 0 < momentScale := by unfold momentScale; positivity

private theorem massScale_pos : 0 < massScale := by unfold massScale; positivity

private theorem areaMultiplier_pos : 0 < areaMultiplier := by
  have := areaMultiplier_bounds.1
  linarith [edgeMid_bounds.1, edgeLow_pos]

set_option maxHeartbeats 1000000 in
private theorem cellScore_formula {v : Fin 4 → R3} (hv : ∀ i, ‖v i‖ = 1) (i : Fin 4)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (hb : b 0 = v i)
    (hi : ∀ j : Fin 4, j < i → v j ≠ v i) :
    momentScale * cellMoment v i - areaMultiplier * massScale * cellMass v i =
      2 * π * circumferenceMultiplier + ∫ θ in (-π)..π, edgeScore (cellProfile v i b θ) := by
  let s := fun θ : ℝ ↦ ⨆ j, slope v i b j θ
  have hs (θ : ℝ) : 0 ≤ s θ := by
    have hh := le_ciSup (Finite.bddAbove_range (fun j ↦ slope v i b j θ)) i
    rwa [slope_self v i (hv i)] at hh
  have hm : cellMass v i = (1 / (2 * π)) *
      ∫ θ in (-π)..π, (1 - cellProfile v i b θ) / 2 := by
    unfold cellMass
    rw [Measure.restrict_congr_set (cell_ae_closed v i hi),
      integral_polarCell v hv i b hb (fun _ ↦ 1) measurable_const (integrable_const _)]
    change (∫ θ, ∫ r, ∫ z in Ioi (s θ * r), (1 : ℝ) ∂standard ∂radialMeasure ∂angleMeasure) = _
    simp_rw [radialMass _ (hs _)]
    unfold angleMeasure cellProfile
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      intervalIntegral.integral_of_le (by linarith [pi_pos]),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rfl
  have hw : cellMoment v i = (1 / (2 * π)) *
      ∫ θ in (-π)..π, (1 - cellProfile v i b θ ^ 2) / √(2 * π) := by
    unfold cellMoment
    rw [Measure.restrict_congr_set (cell_ae_closed v i hi),
      integral_polarCell v hv i b hb (fun z ↦ z) measurable_id (by
        unfold standard
        exact IsGaussian.integrable_fun_id)]
    change (∫ θ, ∫ r, ∫ z in Ioi (s θ * r), z ∂standard ∂radialMeasure ∂angleMeasure) = _
    simp_rw [radialMoment]
    unfold angleMeasure cellProfile
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      intervalIntegral.integral_of_le (by linarith [pi_pos]),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rfl
  let F₁ := fun θ ↦ 1 - cellProfile v i b θ ^ 2
  let F₂ := fun θ ↦ 1 - cellProfile v i b θ
  let c := circumferenceMultiplier
  let β := areaMultiplier
  let p := (-π : ℝ)
  let Q := π
  have hcont := continuous_cellProfile v i b
  have h1 : Continuous F₁ := continuous_const.sub (hcont.pow 2)
  have h2 : Continuous F₂ := continuous_const.sub hcont
  have hf1 := (h1.div_const (2 : ℝ)).intervalIntegrable (μ := volume) p Q
  have hf2 := (h2.const_mul β).intervalIntegrable (μ := volume) p Q
  have he (θ : ℝ) : edgeScore (cellProfile v i b θ) = F₁ θ / 2 - β * F₂ θ - c :=
    edgeScore_eq _
  simp_rw [he]
  change _ = 2 * π * c + ∫ θ in p..Q, F₁ θ / 2 - β * F₂ θ - c
  rw [intervalIntegral.integral_sub (hf1.sub hf2) intervalIntegrable_const,
    intervalIntegral.integral_sub hf1 hf2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_const]
  change cellMass v i = (1 / (2 * π)) * (∫ θ in p..Q, F₂ θ / 2) at hm
  change cellMoment v i = (1 / (2 * π)) * (∫ θ in p..Q, F₁ θ / √(2 * π)) at hw
  rw [hm, hw, intervalIntegral.integral_div, intervalIntegral.integral_div]
  simp only [p, Q, smul_eq_mul, momentScale, massScale, β]
  field_simp [pi_ne_zero, (Real.sqrt_pos.2 (show 0 < 2 * π by positivity)).ne']
  ring

-- A winning region is cut off at the largest of its wall slopes. The positive score
-- of each wall can be integrated over the entire circle to bound the region's score.
private theorem cellProfile_score_le {v : Fin 4 → R3} (hv : ∀ i, ‖v i‖ = 1)
    (i : Fin 4) (b : OrthonormalBasis (Fin 3) ℝ R3) (θ : ℝ) :
    edgeScore (cellProfile v i b θ) ≤
      ∑ j ∈ Finset.univ.erase i, max 0 (edgeScore (radialCos (slope v i b j θ))) := by
  classical
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ slope v i b j θ)
  unfold cellProfile
  rw [← hj]
  by_cases h : j = i
  · subst j
    rw [slope_self v i (hv i)]
    simp only [radialCos, zero_div]
    have he : edgeScore 0 ≤ 0 := le_of_not_gt (fun h ↦ (not_lt_of_ge edgeLow_pos.le)
      ((edgeScore_pos_iff _).1 h).1)
    exact he.trans (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  · let F j := max 0 (edgeScore (radialCos (slope v i b j θ)))
    have hjmem := Finset.mem_erase_of_ne_of_mem h (Finset.mem_univ j)
    have h := Finset.single_le_sum (f := F) (fun _ _ ↦ le_max_left _ _) hjmem
    exact (le_max_right 0 _).trans h

private theorem cellProfile_integral_le {v : Fin 4 → R3} (hv : ∀ i, ‖v i‖ = 1)
    (i : Fin 4) (b : OrthonormalBasis (Fin 3) ℝ R3) :
    (∫ θ in (-π)..π, edgeScore (cellProfile v i b θ)) ≤
      ∑ j ∈ Finset.univ.erase i, 2 * edgeIntegral (slopeNorm v i b j) := by
  let F := fun j θ ↦ max 0 (edgeScore (radialCos (slope v i b j θ)))
  have hF (j : Fin 4) : Continuous (F j) := continuous_const.max
    (continuous_edgeScore.comp (radialCos_continuous.comp (continuous_slope v i j b)))
  calc
    _ ≤ ∫ θ in (-π)..π, ∑ j ∈ Finset.univ.erase i, F j θ := by
      apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
        ((continuous_edgeScore.comp (continuous_cellProfile v i b)).intervalIntegrable _ _)
        ((continuous_finsetSum _ fun j _ ↦ hF j).intervalIntegrable _ _)
      exact fun θ _ ↦ cellProfile_score_le hv i b θ
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hF j).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      exact fun j _ ↦ angular_edgeIntegral v i j b

private theorem cellScore_le_and_strict {v : Fin 4 → R3} (hv : ∀ i, ‖v i‖ = 1) (i : Fin 4) :
    let lhs := momentScale * cellMoment v i - areaMultiplier * massScale * cellMass v i
    let rhs := 2 * π * circumferenceMultiplier + 6 * edgeIntegral regularRatio
    lhs ≤ rhs ∧ (∀ j : Fin 4, i ≠ j → ⟪v i, v j⟫ ≠ -(1 / 3 : ℝ) → lhs < rhs) := by
  dsimp only
  classical
  by_cases hactive : ∀ j : Fin 4, j < i → v j ≠ v i
  · let b := basisWith (v i) (hv i)
    have hb : b 0 = v i := basisWith_zero _ _
    rw [cellScore_formula hv i b hb hactive]
    have hle := cellProfile_integral_le hv i b
    have hterm (j : Fin 4) : 2 * edgeIntegral (slopeNorm v i b j) ≤
        2 * edgeIntegral regularRatio := by
      by_cases he : slopeNorm v i b j = regularRatio
      · rw [he]
      · exact mul_le_mul_of_nonneg_left (edgeIntegral_lt_regular (Real.sqrt_nonneg _) he).le (by norm_num)
    have htermStrict (j : Fin 4) (hbad : ⟪v i, v j⟫ ≠ -(1 / 3 : ℝ)) :
        2 * edgeIntegral (slopeNorm v i b j) < 2 * edgeIntegral regularRatio :=
      mul_lt_mul_of_pos_left
        (edgeIntegral_lt_regular (Real.sqrt_nonneg _) (mt (slopeNorm_eq_regular hv b hb).1 hbad))
        (by norm_num)
    have hsum : (∑ _j ∈ Finset.univ.erase i, 2 * edgeIntegral regularRatio) =
        6 * edgeIntegral regularRatio := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
      ring
    refine ⟨?_, fun j hj hbad ↦ ?_⟩
    · have hh := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ ↦ hterm j)
      rw [hsum] at hh
      linarith
    · have hh := Finset.sum_lt_sum (s := Finset.univ.erase i) (fun j _ ↦ hterm j)
        ⟨j, Finset.mem_erase_of_ne_of_mem hj.symm (Finset.mem_univ _), htermStrict j hbad⟩
      rw [hsum] at hh
      linarith
  · have hzero : 0 < 2 * π * circumferenceMultiplier + 6 * edgeIntegral regularRatio := by
      positivity [circumferenceMultiplier_pos, edgeIntegral_regular_pos]
    have hcell := cell_empty v i hactive
    simp only [cellMass, cellMoment, hcell, setIntegral_empty, mul_zero, sub_zero]
    exact ⟨hzero.le, fun _ _ _ ↦ hzero⟩

private theorem cellScore_le {v : Fin 4 → R3} (hv : ∀ i, ‖v i‖ = 1) (i : Fin 4) :
    momentScale * cellMoment v i - areaMultiplier * massScale * cellMass v i ≤
      2 * π * circumferenceMultiplier + 6 * edgeIntegral regularRatio :=
  (cellScore_le_and_strict hv i).1

private theorem cellScore_strict {v : Fin 4 → R3} (hv : ∀ i, ‖v i‖ = 1)
    {i j : Fin 4} (hij : i ≠ j) (hbad : ⟪v i, v j⟫ ≠ -(1 / 3 : ℝ)) :
    momentScale * cellMoment v i - areaMultiplier * massScale * cellMass v i <
      2 * π * circumferenceMultiplier + 6 * edgeIntegral regularRatio :=
  (cellScore_le_and_strict hv i).2 j hij hbad

private theorem tetrahedron_sum : ∑ i, tetrahedron i = 0 := by
  apply WithLp.ofLp_injective
  funext j
  fin_cases j <;> simp [tetrahedron, Fin.sum_univ_succ, smul_eq_mul]

set_option maxHeartbeats 1000000 in
private theorem tetrahedron_sum_sq (x : R3) : ∑ i, ⟪x, tetrahedron i⟫ ^ 2 = (4 / 3) * ‖x‖ ^ 2 := by
  have hs : ((√(3 : ℝ))⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [tetrahedron, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]
  ring_nf
  rw [hs]
  ring

private theorem regularRatio_sq : regularRatio ^ 2 = 1 / 2 := by
  unfold regularRatio
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem half_regular_radial : radialCos (regularRatio / 2) = edgeLow := by
  have h : (radialCos (regularRatio / 2)) ^ 2 = edgeLow ^ 2 := by
    rw [radialCos_sq, div_pow, regularRatio_sq]
    norm_num [edgeLow]
  have hp : 0 ≤ radialCos (regularRatio / 2) := by
    unfold radialCos regularRatio; positivity
  nlinarith [edgeLow_pos]

-- At a regular tetrahedron the three wall slopes have sum zero and a fixed sum of
-- squares. Their maximum reaches the lower root and at most one exceeds it.
set_option maxHeartbeats 1000000 in
private theorem tetrahedron_cellProfile_eq (i : Fin 4) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hb : b 0 = tetrahedron i) (θ : ℝ) :
    edgeScore (cellProfile tetrahedron i b θ) =
      ∑ j ∈ Finset.univ.erase i, max 0 (edgeScore (radialCos (slope tetrahedron i b j θ))) := by
  classical
  let x := cos θ • b 1 + sin θ • b 2
  let s := fun j ↦ slope tetrahedron i b j θ
  let k := regularRatio
  have hkp : 0 < k := by unfold k regularRatio; positivity
  have hk2 : k ^ 2 = 1 / 2 := regularRatio_sq
  have hon := orthonormal_iff_ite.1 b.orthonormal
  have hx0 : ⟪x, tetrahedron i⟫ = 0 := by
    rw [← hb]
    simp [x, inner_add_left, real_inner_smul_left, hon]
  have hxn : ‖x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hon]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [h12, Ne.symm h12, if_false, if_true, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [cos_sq_add_sin_sq θ]
  have hs (j : Fin 4) : s j = (3 / 4 : ℝ) * ⟪x, tetrahedron j⟫ := by
    by_cases hj : j = i
    · subst j
      rw [show s i = 0 from slope_self _ _ (tetrahedron_unit i) _ _, hx0, mul_zero]
    · simp only [s, slope, tetrahedron_gram, if_neg (Ne.symm hj), x, inner_add_left, real_inner_smul_left]
      ring
  have hsi : s i = 0 := by rw [hs, hx0, mul_zero]
  have hsum : ∑ j ∈ Finset.univ.erase i, s j = 0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hsi, sub_zero]
    simp_rw [hs, ← Finset.mul_sum, ← inner_sum, tetrahedron_sum, inner_zero_right, mul_zero]
  have hsq : ∑ j ∈ Finset.univ.erase i, (s j) ^ 2 = (3 / 2) * k ^ 2 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp only [hsi, zero_pow (by decide : 2 ≠ 0), sub_zero]
    simp_rw [hs, mul_pow, ← Finset.mul_sum, tetrahedron_sum_sq, hxn, hk2]
    norm_num
  have habs (j : Fin 4) : |s j| ≤ k := by
    by_cases hj : j = i
    · subst j
      rw [hsi, abs_zero]
      exact hkp.le
    · have hnorm : slopeNorm tetrahedron i b j = k :=
        (slopeNorm_eq_regular tetrahedron_unit b hb).2 (by simp [tetrahedron_gram, Ne.symm hj])
      let A := ⟪b 1, tetrahedron j⟫ / (1 - ⟪tetrahedron i, tetrahedron j⟫)
      let B := ⟪b 2, tetrahedron j⟫ / (1 - ⟪tetrahedron i, tetrahedron j⟫)
      have he : s j = cos θ * A + sin θ * B := by simp [s, slope, A, B, add_div, mul_div_assoc]
      have hh : A ^ 2 + B ^ 2 = k ^ 2 := by
        rw [← hnorm, slopeNorm, Real.sq_sqrt (by positivity)]
      have hC := cos_sq_add_sin_sq θ
      have hbound : (s j) ^ 2 ≤ k ^ 2 := by
        rw [he]
        nlinarith [sq_nonneg (sin θ * A - cos θ * B),
          congrArg (fun z : ℝ ↦ z * (A ^ 2 + B ^ 2)) hC]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  let m := ⨆ j, s j
  have hle (j : Fin 4) : s j ≤ m := le_ciSup (Finite.bddAbove_range s) j
  have hm0 : 0 ≤ m := hsi ▸ hle i
  have hm1 : m ≤ k := ciSup_le (fun j ↦ (abs_le.1 (habs j)).2)
  have hhalf : k / 2 ≤ m := by
    have hsum' : ∑ j ∈ Finset.univ.erase i, (m - s j) = 3 * m := by
      rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    have hsq' : ∑ j ∈ Finset.univ.erase i, (m - s j) ^ 2 = 3 * m ^ 2 + (3 / 2) * k ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
        hsq, mul_zero, sub_zero, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    have hsQ : (∑ j ∈ Finset.univ.erase i, (m - s j) ^ 2) ≤
        (∑ j ∈ Finset.univ.erase i, (m - s j)) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [pow_two]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 (hle j))
      exact Finset.single_le_sum (fun j _ ↦ sub_nonneg.2 (hle j)) hj
    rw [hsum', hsq'] at hsQ
    nlinarith
  have hone {j l : Fin 4} (hji : j ≠ i) (hli : l ≠ i) (hjl : j ≠ l) (hj : k / 2 < s j) :
      s l ≤ k / 2 := by
    by_contra! hl
    let T := (Finset.univ.erase i).erase j
    have hjT : j ∈ Finset.univ.erase i := Finset.mem_erase_of_ne_of_mem hji (Finset.mem_univ _)
    have hlT : l ∈ T := Finset.mem_erase_of_ne_of_mem hjl.symm
      (Finset.mem_erase_of_ne_of_mem hli (Finset.mem_univ _))
    have hsumT : ∑ a ∈ T.erase l, s a = -s j - s l := by
      rw [Finset.sum_erase_eq_sub hlT, Finset.sum_erase_eq_sub hjT, hsum, zero_sub]
    have hcard : (T.erase l).card = 1 := by
      rw [Finset.card_erase_of_mem hlT, Finset.card_erase_of_mem hjT,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide
    have hge := Finset.sum_le_sum (s := T.erase l) (fun a _ ↦ (abs_le.1 (habs a)).1)
    rw [Finset.sum_const, hcard, one_nsmul, hsumT] at hge
    linarith
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := s)
  change s j = m at hj
  have hji : j ≠ i := by
    rintro rfl
    rw [hsi] at hj
    linarith
  have hjq : edgeLow ≤ radialCos (s j) ∧ radialCos (s j) ≤ edgeMid := by
    rw [hj, ← half_regular_radial]
    exact ⟨radialCos_strictMono.monotone hhalf, radialCos_strictMono.monotone hm1⟩
  have hjScore : 0 ≤ edgeScore (radialCos (s j)) := by
    unfold edgeScore
    exact div_nonneg (mul_nonneg (sub_nonneg.2 hjq.1)
      (sub_nonneg.2 (hjq.2.trans edgeHigh_bounds.1.le))) (by norm_num)
  change edgeScore (radialCos m) =
    ∑ l ∈ Finset.univ.erase i, max 0 (edgeScore (radialCos (s l)))
  rw [← hj, Finset.sum_eq_single j]
  · rw [max_eq_right hjScore]
  · intro l hl hlj
    have hli := Finset.ne_of_mem_erase hl
    have hL : s l ≤ k / 2 := by
      by_cases h : k / 2 < s j
      · exact hone hji hli hlj.symm h
      · exact (hle l).trans (hj ▸ le_of_not_gt h)
    apply max_eq_left
    apply le_of_not_gt
    intro hh
    have hq := (edgeScore_pos_iff _).1 hh |>.1
    have hp := radialCos_strictMono.monotone hL
    rw [half_regular_radial] at hp
    exact (not_lt_of_ge hp) hq
  · simp [hji]

private theorem tetrahedron_score_eq (i : Fin 4) :
    momentScale * cellMoment tetrahedron i - areaMultiplier * massScale * cellMass tetrahedron i =
      2 * π * circumferenceMultiplier + 6 * edgeIntegral regularRatio := by
  let b := basisWith (tetrahedron i) (tetrahedron_unit i)
  have hb : b 0 = tetrahedron i := basisWith_zero _ _
  have hactive (j : Fin 4) (hj : j < i) : tetrahedron j ≠ tetrahedron i := by
    intro he
    have h := tetrahedron_gram j i
    rw [if_neg hj.ne, he, real_inner_self_eq_norm_sq, tetrahedron_unit] at h
    norm_num at h
  rw [cellScore_formula tetrahedron_unit i b hb hactive]
  simp_rw [tetrahedron_cellProfile_eq i b hb]
  let F (j : Fin 4) (θ : ℝ) :=
    max 0 (edgeScore (radialCos (slope tetrahedron i b j θ)))
  change _ + (∫ θ in (-π)..π, ∑ j ∈ Finset.univ.erase i, F j θ) = _
  have hF (j : Fin 4) : Continuous (F j) :=
    continuous_const.max (continuous_edgeScore.comp
      (radialCos_continuous.comp (continuous_slope tetrahedron i j b)))
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hF j).intervalIntegrable _ _)]
  unfold F
  simp_rw [angular_edgeIntegral]
  have h (j : Fin 4) (hj : j ∈ Finset.univ.erase i) :
      slopeNorm tetrahedron i b j = regularRatio :=
    (slopeNorm_eq_regular tetrahedron_unit b hb).2
      (by simp [tetrahedron_gram, (Finset.ne_of_mem_erase hj).symm])
  rw [Finset.sum_congr rfl (fun j hj ↦ by rw [h j hj])]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
  ring

private theorem tetrahedron_support_nonneg (x : R3) : 0 ≤ support tetrahedron x := by
  have hs := tetrahedron_sum
  have hh : (∑ i, ⟪x, tetrahedron i⟫) = 0 := by rw [← inner_sum, hs, inner_zero_right]
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ le_support tetrahedron x i)
  rw [hh] at h
  simpa using h

private theorem tetrahedron_mass_eq : ∑ i, cellMass tetrahedron i = 1 := by
  have hpos : ∀ᵐ x ∂stdGaussian R3, 0 < support tetrahedron x := by
    have hn : tetrahedron 0 ≠ 0 := by
      intro h
      have hu := tetrahedron_unit 0
      rw [h, norm_zero] at hu
      norm_num at hu
    filter_upwards [gaussian_inner_ne_zero hn] with x hx
    by_contra! hh
    have hall (i : Fin 4) : ⟪x, tetrahedron i⟫ ≤ 0 := (le_support _ _ _).trans hh
    have hstrict : ⟪x, tetrahedron 0⟫ < 0 := lt_of_le_of_ne (hall 0) hx
    have hsum := Finset.sum_lt_sum (s := Finset.univ) (fun i _ ↦ hall i)
      ⟨(0 : Fin 4), Finset.mem_univ _, hstrict⟩
    rw [← inner_sum, tetrahedron_sum, inner_zero_right, Finset.sum_const_zero] at hsum
    exact (lt_irrefl 0) hsum
  simp only [cellMass, ← integral_indicator (measurableSet_cell tetrahedron _)]
  rw [← integral_finsetSum]
  · calc
      _ = ∫ _x : R3, (1 : ℝ) ∂stdGaussian R3 := ?_
      _ = 1 := by simp
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    obtain ⟨i, hi⟩ := cell_exists tetrahedron x hx
    change (∑ i, (cell tetrahedron i).indicator (fun _ : R3 ↦ (1 : ℝ)) x) = 1
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      exact indicator_of_notMem (fun hj ↦ (Set.disjoint_left.1 (cell_disjoint tetrahedron hji)) hj hi) _
    · simp
  · intro i _
    exact (integrable_const _).indicator (measurableSet_cell tetrahedron i)

private theorem tetrahedron_width_formula :
    momentScale * width tetrahedron =
      areaMultiplier * massScale + 4 * (2 * π * circumferenceMultiplier + 6 * edgeIntegral regularRatio) := by
  have hsum : ∑ i, cellMoment tetrahedron i = width tetrahedron := by
    rw [sum_cellMoment_eq]
    unfold width
    simp only [max_eq_right (tetrahedron_support_nonneg _)]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ tetrahedron_score_eq i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, tetrahedron_mass_eq,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith

private theorem width_tetrahedron_positive : 0 < width tetrahedron := by
  apply pos_of_mul_pos_right _ momentScale_pos.le
  rw [tetrahedron_width_formula]
  positivity [areaMultiplier_pos, massScale_pos, circumferenceMultiplier_pos, edgeIntegral_regular_pos]

private theorem width_tetrahedron_extremal (v : Fin 4 → R3) (hv : ∀ i, ‖v i‖ = 1) :
    width v ≤ width tetrahedron ∧
      (width v = width tetrahedron → gram ℝ v = gram ℝ tetrahedron) := by
  let M := 2 * π * circumferenceMultiplier + 6 * edgeIntegral regularRatio
  have hbound : momentScale * width v - areaMultiplier * massScale * (∑ i, cellMass v i) ≤
      ∑ i, (momentScale * cellMoment v i - areaMultiplier * massScale * cellMass v i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (width_le_sum_cellMoment v) momentScale_pos.le) _
  have hmass := mul_le_mul_of_nonneg_left (sum_cellMass_le v)
    (mul_nonneg areaMultiplier_pos.le massScale_pos.le)
  have hreg := tetrahedron_width_formula
  have he : (∑ _i : Fin 4, M) = 4 * M := by simp
  have hM (i : Fin 4) : momentScale * cellMoment v i -
      areaMultiplier * massScale * cellMass v i ≤ M := cellScore_le hv i
  refine ⟨?_, ?_⟩
  · have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hM i)
    rw [he] at hsum
    apply le_of_mul_le_mul_left _ momentScale_pos
    change _ = areaMultiplier * massScale + 4 * M at hreg
    rw [hreg]
    linarith
  · intro hW
    ext i j
    rw [gram_apply, gram_apply, tetrahedron_gram]
    by_cases hij : i = j
    · subst j
      simp [hv]
    · rw [if_neg hij]
      by_contra hbad
      have hsum : (∑ i, (momentScale * cellMoment v i - areaMultiplier * massScale * cellMass v i)) <
          ∑ _i : Fin 4, M :=
        Finset.sum_lt_sum (fun i _ ↦ hM i) ⟨i, Finset.mem_univ _, cellScore_strict hv hij hbad⟩
      rw [he] at hsum
      change _ = areaMultiplier * massScale + 4 * M at hreg
      rw [hW, hreg] at hbound
      linarith

-- Four sites have a common component normal to a three-dimensional subspace.
-- Translation removes this component and leaves a family of equal-norm sites.
set_option maxHeartbeats 1000000 in
private theorem width_regular_extremal (v : Fin 4 → R4) (hv : ∀ i, ‖v i‖ = 1) :
    width v ≤ width regularSites ∧
      (width v = width regularSites → gram ℝ v = gram ℝ regularSites) := by
  classical
  let S : Finset R4 := Finset.univ.image (fun j : Fin 3 ↦ v j.succ - v 0)
  let K : Submodule ℝ R4 := Submodule.span ℝ (S : Set R4)
  have hKdim : Module.finrank ℝ K ≤ 3 :=
    (finrank_span_finset_le_card S).trans (Finset.card_image_le.trans (by simp))
  have hKproper : K ≠ ⊤ := by
    intro h
    rw [h, finrank_top, finrank_euclideanSpace_fin] at hKdim
    omega
  obtain ⟨n, hn, hn0⟩ : ∃ n ∈ Kᗮ, n ≠ (0 : R4) := by
    by_contra! hh
    exact hKproper (Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 hh))
  let H : Submodule ℝ R4 := (ℝ ∙ n)ᗮ
  have hH (i : Fin 4) : v i - v 0 ∈ H := by
    have hi : v i - v 0 ∈ K := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · exact Submodule.subset_span (by simp [S])
    change v i - v 0 ∈ (ℝ ∙ n)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact (real_inner_comm _ _).trans (Submodule.inner_right_of_mem_orthogonal hi hn)
  let P := H.starProjection
  let a := v 0 - P (v 0)
  let w := fun i ↦ P (v i)
  have hdecomp (i : Fin 4) : w i + a = v i := by
    have h := H.starProjection_eq_self_iff.2 (hH i)
    change P (v i - v 0) = _ at h
    rw [map_sub] at h
    dsimp [w, a]
    exact eq_of_sub_eq_zero (by
      calc
        P (v i) + (v 0 - P (v 0)) - v i =
          (P (v i) - P (v 0)) - (v i - v 0) := by abel
        _ = 0 := sub_eq_zero.2 h)
  have ha : a ∈ Hᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hwmem (i : Fin 4) : w i ∈ H := H.starProjection_apply_mem _
  have hwa (i : Fin 4) : ‖w i‖ ^ 2 + ‖a‖ ^ 2 = 1 := by
    simp only [pow_two]
    rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _
      _ (Submodule.inner_right_of_mem_orthogonal (hwmem i) ha), hdecomp, hv]
    norm_num
  let r := ‖w 0‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := by have := hwa 0; dsimp [r]; nlinarith [sq_nonneg ‖a‖]
  have hwr (i : Fin 4) : ‖w i‖ = r := by
    have h := hwa i
    have h0 := hwa 0
    dsimp [r]
    nlinarith [norm_nonneg (w i), norm_nonneg (w 0)]
  have hwv : width v = width w := by
    rw [← width_translate w a]
    exact congrArg width (funext fun i ↦ (hdecomp i).symm)
  let : Fact (Module.finrank ℝ R4 = 3 + 1) := ⟨by simp⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 hn0
  let u : Fin 4 → R3 := fun i ↦ b.repr ⟨w i, hwmem i⟩
  have hgram : gram ℝ u = gram ℝ w := by
    ext i j
    simp only [gram_apply, u, LinearIsometryEquiv.inner_map_map]
    rfl
  have huw := width_eq_of_gram u w hgram
  have hur (i : Fin 4) : ‖u i‖ = r := by
    rw [show ‖u i‖ = ‖w i‖ from b.repr.norm_map _]
    exact hwr i
  have hpos : 0 < width regularSites := tetrahedron_width_eq ▸ width_tetrahedron_positive
  by_cases hzero : r = 0
  · have hu0 : u = 0 := funext fun i ↦ norm_eq_zero.1 ((hur i).trans hzero)
    have h0 : width u = 0 := by simp [hu0, width, support]
    rw [hwv, ← huw, h0]
    exact ⟨hpos.le, fun h ↦ (hpos.ne h).elim⟩
  · let p : Fin 4 → R3 := fun i ↦ r⁻¹ • u i
    have hp (i : Fin 4) : ‖p i‖ = 1 := by
      dsimp only [p]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hr), hur,
        inv_mul_cancel₀ hzero]
    have hpu : (fun i ↦ r • p i) = u := by
      funext i
      simp [p, smul_smul, mul_inv_cancel₀ hzero]
    have hvp : width v = r * width p := by
      rw [hwv, ← huw, ← hpu]
      exact width_smul p hr
    have h := width_tetrahedron_extremal p hp
    rw [tetrahedron_width_eq] at h
    refine ⟨?_, ?_⟩
    · rw [hvp]
      exact (mul_le_mul_of_nonneg_left h.1 hr).trans (by nlinarith)
    · intro he
      have h1 : r = 1 := by
        by_contra hne
        have hrlt : r < 1 := lt_of_le_of_ne hr1 hne
        have hh := mul_le_mul_of_nonneg_left h.1 hr
        rw [hvp] at he
        nlinarith [mul_pos (sub_pos.2 hrlt) hpos]
      have ha0 : a = 0 := by
        apply norm_eq_zero.1
        have h := hwa 0
        change r ^ 2 + ‖a‖ ^ 2 = 1 at h
        rw [h1] at h
        nlinarith
      have hvw : v = w := funext fun i ↦ by simpa [ha0] using (hdecomp i).symm
      have hpu' : p = u := funext fun i ↦ by simp [p, h1]
      have heq : width p = width regularSites := by rw [hvp, h1, one_mul] at he; exact he
      rw [hvw, ← hgram, ← hpu', h.2 heq]
      ext i j
      simp only [gram_apply, tetrahedron_gram, regularSites_gram]


end
end OMA.GaussianMaximum

open OMA.GaussianMaximum in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_04827.main := by
  intro A
  obtain ⟨v, hv, hgram⟩ := exists_gram A
  have hA : corr v hv = A := Subtype.ext hgram
  have hreg := meanMaximum_corr regularSites regularSites_unit
  have hwidth := meanMaximum_corr v hv
  rw [hA] at hwidth
  constructor
  · intro hmax
    have heq := le_antisymm (width_regular_extremal v hv).1
      (by simpa only [hwidth, hreg] using hmax (corr regularSites regularSites_unit))
    have he := (width_regular_extremal v hv).2 heq
    intro i j hij
    rw [← hgram, he, gram_apply, regularSites_gram, if_neg hij]
  · intro hAoff B
    have hEq : A = corr regularSites regularSites_unit := by
      apply Subtype.ext
      ext i j
      change A.val i j = ⟪regularSites i, regularSites j⟫
      rw [regularSites_gram]
      by_cases h : i = j
      · subst j
        simpa using A.property.2 i
      · rw [if_neg h, hAoff i j h]
    obtain ⟨w, hw, hB⟩ := exists_gram B
    have hBw := meanMaximum_corr w hw
    rw [show corr w hw = B from Subtype.ext hB] at hBw
    rw [hEq, hreg, hBw]
    exact (width_regular_extremal w hw).1

