import OMAStatements.S_mo_307223

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace OMA.S_mo_307223

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local instance : IsProbabilityMeasure haar := inferInstanceAs
  (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1)))
local instance : haar.IsAddHaarMeasure := inferInstanceAs
  (Measure.IsAddHaarMeasure (AddCircle.haarAddCircle (T := 1)))

private abbrev T := AddCircle (1 : ℝ)
private abbrev M := ComplexMeasure T
private abbrev L := Lp ℂ 1 haar
private abbrev mulB := ContinuousLinearMap.mul ℝ ℂ

private instance finiteComplex {X : Type*} [MeasurableSpace X] (μ : ComplexMeasure X) :
    IsFiniteMeasure μ.variation := by
  apply isFiniteMeasure_of_le (μ.re.totalVariation + μ.im.totalVariation)
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s hs
  rw [Measure.add_apply, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im (μ s))).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  have hr : ‖(μ s).re‖ₑ ≤ μ.re.totalVariation s := μ.re.enorm_le_totalVariation s
  have hi : ‖(μ s).im‖ₑ ≤ μ.im.totalVariation s := μ.im.enorm_le_totalVariation s
  simpa only [← ofReal_norm, Real.norm_eq_abs] using add_le_add hr hi

private theorem density_rn (μ : M) :
    μ.variation.withDensityᵥ (μ.rnDeriv μ.variation) = μ := by
  have ac : μ ≪ᵥ μ.variation.toENNRealVectorMeasure := μ.absolutelyContinuous
  have parts := (μ.absolutelyContinuous_ennreal_iff _).mp ac
  have hr := (μ.re.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq μ.variation).mp parts.1
  have hi := (μ.im.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq μ.variation).mp parts.2
  ext s hs : 1
  rw [withDensityᵥ_apply (μ.integrable_rnDeriv _) hs]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re,
      ← integral_re (μ.integrable_rnDeriv _).integrableOn]
    have h := congrArg (fun m : SignedMeasure T => m s) hr
    rwa [withDensityᵥ_apply (μ.re.integrable_rnDeriv _) hs] at h
  · rw [← RCLike.im_eq_complex_im,
      ← integral_im (μ.integrable_rnDeriv _).integrableOn]
    have h := congrArg (fun m : SignedMeasure T => m s) hi
    rwa [withDensityᵥ_apply (μ.im.integrable_rnDeriv _) hs] at h

private theorem conv_comm (μ ν : M) : measureConv μ ν = measureConv ν μ := by
  have h : ν.prod μ mulB = (μ.prod ν mulB).map Prod.swap := by
    apply VectorMeasure.prod_eq_of_forall_apply_prod
    intro s t hs ht
    rw [VectorMeasure.map_apply _ (by fun_prop) (hs.prod ht)]
    rw [Set.preimage_swap_prod]
    rw [VectorMeasure.prod_apply]
    exact mul_comm _ _
  unfold measureConv
  rw [h]
  ext s hs : 1
  rw [VectorMeasure.map_apply _ (by fun_prop) hs,
    VectorMeasure.map_apply _ (by fun_prop) hs,
    VectorMeasure.map_apply _ (by fun_prop) (by exact measurable_add hs)]
  congr 1
  ext p
  simp [add_comm]

private theorem conv_add_left (μ ν ξ : M) :
    measureConv (μ + ν) ξ = measureConv μ ξ + measureConv ν ξ := by
  unfold measureConv
  rw [← VectorMeasure.map_add]
  congr 1
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro s t hs ht
  simp only [_root_.add_apply, VectorMeasure.prod_apply]
  exact (add_mul _ _ _).symm

private theorem conv_smul_left (a : ℂ) (μ ν : M) :
    measureConv (a • μ) ν = a • (measureConv μ ν) := by
  unfold measureConv
  rw [← VectorMeasure.map_smul]
  congr 1
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro s t hs ht
  simp only [_root_.smul_apply, VectorMeasure.prod_apply]
  exact (mul_assoc _ _ _).symm

private def convL (ν : M) : M →ₗ[ℂ] M where
  toFun μ := measureConv μ ν
  map_add' μ ξ := conv_add_left μ ξ ν
  map_smul' a μ := conv_smul_left a μ ν

private theorem conv_sub_left (μ ν ξ : M) :
    measureConv (μ - ν) ξ = measureConv μ ξ - measureConv ν ξ :=
  (convL ξ).map_sub μ ν

private theorem conv_add_right (μ ν ξ : M) :
    measureConv μ (ν + ξ) = measureConv μ ν + measureConv μ ξ := by
  rw [conv_comm μ, conv_add_left, conv_comm ν, conv_comm ξ]

private theorem conv_smul_right (a : ℂ) (μ ν : M) :
    measureConv μ (a • ν) = a • (measureConv μ ν) := by
  rw [conv_comm μ, conv_smul_left, conv_comm ν]

private theorem conv_sub_right (μ ν ξ : M) :
    measureConv μ (ν - ξ) = measureConv μ ν - measureConv μ ξ := by
  rw [conv_comm μ, conv_sub_left, conv_comm ν, conv_comm ξ]

private theorem conv_sum_left {ι : Type*} (s : Finset ι) (f : ι → M) (μ : M) :
    measureConv (∑ i ∈ s, f i) μ = ∑ i ∈ s, measureConv (f i) μ :=
  map_sum (convL μ) f s

private theorem conv_sum_right {ι : Type*} (s : Finset ι) (f : ι → M) (μ : M) :
    measureConv μ (∑ i ∈ s, f i) = ∑ i ∈ s, measureConv μ (f i) := by
  rw [conv_comm μ, conv_sum_left]
  simp_rw [conv_comm μ]

private theorem conv_unit (μ : M) : measureConv diracZero μ = μ := by
  have h : diracZero.prod μ mulB = μ.map (fun x => ((0 : T), x)) := by
    apply VectorMeasure.prod_eq_of_forall_apply_prod
    intro s t hs ht
    rw [VectorMeasure.map_apply _ (by fun_prop) (hs.prod ht)]
    by_cases h0 : (0 : T) ∈ s
    · have hh : (fun x : T => ((0 : T), x)) ⁻¹' (s ×ˢ t) = t := by
        ext x
        simp [h0]
      simp [hh, diracZero, hs, h0]
    · have hh : (fun x : T => ((0 : T), x)) ⁻¹' (s ×ˢ t) = ∅ := by
        ext x
        simp [h0]
      simp [hh, diracZero, hs, h0]
  rw [measureConv, h]
  ext s hs : 1
  rw [VectorMeasure.map_apply _ (by fun_prop) hs,
    VectorMeasure.map_apply _ (by fun_prop) (measurable_add hs)]
  congr 1
  ext x
  simp

private abbrev mass (μ : M) := μ.variation univ

private theorem mass_add_le (μ ν : M) : mass (μ + ν) ≤ mass μ + mass ν := by
  exact (VectorMeasure.variation_add_le univ).trans_eq (Measure.add_apply _ _ _)

private theorem mass_sub_le (μ ν : M) : mass (μ - ν) ≤ mass μ + mass ν := by
  have h := mass_add_le μ (-ν)
  change mass (μ + -ν) ≤ mass μ + (-ν).variation univ at h
  rwa [VectorMeasure.variation_neg, ← sub_eq_add_neg] at h

private theorem mass_conv_le (μ ν : M) : mass (measureConv μ ν) ≤ mass μ * mass ν := by
  calc
    _ ≤ (μ.prod ν mulB).variation.map (fun p => p.1 + p.2) univ :=
      VectorMeasure.variation_map_le univ
    _ = (μ.prod ν mulB).variation univ := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
      simp
    _ ≤ (‖mulB‖ₑ • μ.variation.prod ν.variation) univ := VectorMeasure.variation_prod_le univ
    _ = _ := by
      simp [enorm_eq_nnnorm, ContinuousLinearMap.opNNNorm_mul, Measure.prod_prod,
        ← Set.univ_prod_univ]

private def D : L →ₗ[ℂ] M where
  toFun f := haar.withDensityᵥ f
  map_add' f g :=
    (WithDensityᵥEq.congr_ae (Lp.coeFn_add f g)).trans
      (withDensityᵥ_add (L1.integrable_coeFn f) (L1.integrable_coeFn g))
  map_smul' a f :=
    (WithDensityᵥEq.congr_ae (Lp.coeFn_smul a f)).trans (withDensityᵥ_smul _ a)

private abbrev χ (n : ℤ) : C(T, ℂ) := fourier n
private abbrev χL (n : ℤ) : L := fourierLp 1 n
private def P (n : ℤ) : M := D (χL n)

private theorem P_eq (n : ℤ) : P n = haar.withDensityᵥ (χ n) :=
  WithDensityᵥEq.congr_ae (coeFn_fourierLp 1 n)

private theorem char_add (n : ℤ) (x y : T) : χ n (x + y) = χ n x * χ n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem char_neg_arg (n : ℤ) (x : T) : χ n (-x) = χ (-n) x := by
  simp only [fourier_apply, zsmul_neg, neg_smul]

private def coeff (n : ℤ) : L →ₗ[ℂ] ℂ where
  toFun f := fourierCoeff (⇑f) n
  map_add' f g := by
    change fourierCoeff (⇑(f + g)) n = _
    rw [fourierCoeff_congr_ae (Lp.coeFn_add f g),
      fourierCoeff.add (L1.integrable_coeFn f) (L1.integrable_coeFn g)]
    rfl
  map_smul' a f := by
    change fourierCoeff (⇑(a • f)) n = _
    rw [fourierCoeff_congr_ae (Lp.coeFn_smul a f), fourierCoeff.const_smul]
    rfl

-- adapted from `integral_fourier` in oeis-a332937.lean
private theorem integral_char (j : ℤ) :
    (∫ x : T, χ j x ∂haar) = if j = 0 then 1 else 0 := by
  split_ifs with hj
  · simp [hj]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := haar)
      (fourier_add_half_inv_index (T := (1 : ℝ)) hj one_pos)

private theorem coeff_char (n j : ℤ) : coeff n (χL j) = if j = n then 1 else 0 := by
  classical
  change fourierCoeff (⇑(χL j)) n = _
  have h : (χL j : T → ℂ) =ᵐ[haar] χ j := coeFn_fourierLp 1 j
  rw [fourierCoeff_congr_ae h]
  change (∫ x : T, χ (-n) x * χ j x ∂haar) = _
  simp_rw [← fourier_add]
  rw [integral_char]
  have he : -n + j = 0 ↔ j = n := by omega
  simp only [he]

private theorem norm_coeff_le (n : ℤ) (f : L) : ‖coeff n f‖ ≤ ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  change ‖∫ x : T, χ (-n) x * f x ∂haar‖ ≤ _
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [Circle.norm_coe])

private theorem norm_charL (n : ℤ) : ‖χL n‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x, ‖χ n x‖ ∂haar := integral_congr_ae ((coeFn_fourierLp 1 n).fun_comp norm)
    _ = 1 := by simp [Circle.norm_coe]

private theorem prod_density {ρ σ : Measure T} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    {g h : T → ℂ} (hg : Integrable g ρ) (hh : Integrable h σ) :
    (ρ.withDensityᵥ g).prod (σ.withDensityᵥ h) mulB =
      (ρ.prod σ).withDensityᵥ (fun p => g p.1 * h p.2) := by
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro s t hs ht
  rw [withDensityᵥ_apply (hg.mul_prod hh) (hs.prod ht), setIntegral_prod_mul,
    withDensityᵥ_apply hg hs, withDensityᵥ_apply hh ht]
  rfl

private theorem conv_density_char (ρ : Measure T) [IsFiniteMeasure ρ]
    {g : T → ℂ} (hg : Integrable g ρ) (n : ℤ) :
    measureConv (ρ.withDensityᵥ g) (P n) = (∫ x, g x * χ (-n) x ∂ρ) • P n := by
  have hc : Integrable (χ n) haar := (χ n).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  ext s hs : 1
  rw [P_eq, measureConv, VectorMeasure.map_apply _ (by fun_prop) hs, prod_density hg hc,
    withDensityᵥ_apply (hg.mul_prod hc) (measurable_add hs), _root_.smul_apply,
    withDensityᵥ_apply hc hs]
  rw [← integral_indicator (measurable_add hs),
    integral_prod _ ((hg.mul_prod hc).indicator (measurable_add hs))]
  have fiber (x : T) :
      (∫ y : T, ((fun p : T × T => p.1 + p.2) ⁻¹' s).indicator
        (fun p => g p.1 * χ n p.2) (x, y) ∂haar) =
        (g x * χ (-n) x) * (∫ y in s, χ n y ∂haar) := by
    rw [← integral_indicator hs, ← integral_const_mul]
    rw [← integral_add_left_eq_self
      (fun y : T => g x * χ (-n) x * s.indicator (⇑(χ n)) y) x]
    congr 1
    funext y
    by_cases hy : x + y ∈ s
    · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (show (x, y) ∈
        ((fun p : T × T => p.1 + p.2) ⁻¹' s) from hy)]
      rw [mul_assoc, ← char_neg_arg, ← char_add, neg_add_cancel_left]
    · simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show (x, y) ∉
        ((fun p : T × T => p.1 + p.2) ⁻¹' s) from hy), mul_zero]
  simp_rw [fiber]
  rw [integral_mul_const]
  rfl

private def mcoeff (μ : M) (n : ℤ) : ℂ :=
  ∫ x, μ.rnDeriv μ.variation x * χ (-n) x ∂μ.variation

private theorem conv_char (μ : M) (n : ℤ) : measureConv μ (P n) = mcoeff μ n • P n := by
  conv_lhs => rw [← density_rn μ]
  exact conv_density_char _ (μ.integrable_rnDeriv _) n

private theorem conv_D_char (f : L) (n : ℤ) : measureConv (D f) (P n) = coeff n f • P n := by
  change measureConv (haar.withDensityᵥ f) (P n) = _
  rw [conv_density_char _ (L1.integrable_coeFn f)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

private theorem conv_char_char (i j : ℤ) : measureConv (P i) (P j) = if i = j then P j else 0 := by
  classical
  change measureConv (D (χL i)) (P j) = _
  rw [conv_D_char, coeff_char]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    exact one_smul ℂ (P j)
  · rw [if_neg h, if_neg h]
    exact zero_smul ℂ (P j)

private abbrev tv (μ : M) : ℝ := (mass μ).toReal

private theorem tv_nonneg (μ : M) : 0 ≤ tv μ := ENNReal.toReal_nonneg

private theorem ofReal_tv (μ : M) : ENNReal.ofReal (tv μ) = mass μ :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

private theorem tv_add_le (μ ν : M) : tv (μ + ν) ≤ tv μ + tv ν := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (mass_add_le μ ν)

private theorem tv_sub_le (μ ν : M) : tv (μ - ν) ≤ tv μ + tv ν := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (mass_sub_le μ ν)

private theorem tv_conv_le (μ ν : M) : tv (measureConv μ ν) ≤ tv μ * tv ν := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (mass_conv_le μ ν)

private theorem tv_D (f : L) : tv (D f) = ‖f‖ := by
  change ((haar.withDensityᵥ f).variation univ).toReal = _
  rw [Measure.variation_withDensityᵥ (L1.integrable_coeFn f), withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]

private theorem tv_smul_unit (a : ℂ) : tv (a • diracZero) = ‖a‖ := by
  change ((a • diracZero : M).variation univ).toReal = _
  simp [VectorMeasure.variation_smul, diracZero]

private theorem smul_zero_measure (a : ℂ) : a • (0 : M) = 0 := by
  ext s hs : 1
  exact mul_zero a

private theorem conv_poly_char (S : Finset ℤ) (c : ℤ → ℂ) (j : ℤ) :
    measureConv (∑ i ∈ S, c i • P i) (P j) = if j ∈ S then c j • P j else 0 := by
  classical
  rw [conv_sum_left]
  have h (i : ℤ) : measureConv (c i • P i) (P j) = if i = j then c i • P j else 0 := by
    rw [conv_smul_left, conv_char_char]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
    · rw [if_neg hij, if_neg hij]
      exact smul_zero_measure (c i)
  simp_rw [h, Finset.sum_ite_eq']

private theorem coeff_poly (S : Finset ℤ) (c : ℤ → ℂ) (j : ℤ) :
    coeff j (∑ i ∈ S, c i • χL i) = if j ∈ S then c j else 0 := by
  classical
  rw [map_sum]
  simp only [map_smul, coeff_char, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

private theorem conv_mu_poly (μ : M) (S : Finset ℤ) (c : ℤ → ℂ) :
    measureConv μ (D (∑ i ∈ S, c i • χL i)) = ∑ i ∈ S, (c i * mcoeff μ i) • P i := by
  rw [map_sum, conv_sum_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, conv_smul_right]
  change c i • (measureConv μ (P i)) = _
  rw [conv_char, smul_smul]

/-- Invert the coefficients on the selected characters and on their complementary projection. -/
private theorem invertible_poly (S : Finset ℤ) (c : ℤ → ℂ) (a : ℂ)
    (ha : a ≠ 0) (hc : ∀ i ∈ S, a + c i ≠ 0) :
    IsInvertible (a • diracZero + ∑ i ∈ S, c i • P i) := by
  let ν := a • diracZero + ∑ i ∈ S, c i • P i
  let Q := diracZero - ∑ i ∈ S, P i
  have hchar (i : ℤ) (hi : i ∈ S) : measureConv ν (P i) = (a + c i) • P i := by
    dsimp [ν]
    rw [conv_add_left, conv_smul_left, conv_unit, conv_poly_char, if_pos hi]
    exact (add_smul a (c i) (P i)).symm
  have hQ : measureConv ν Q = a • Q := by
    dsimp [Q]
    rw [conv_sub_right, conv_comm ν diracZero, conv_unit, conv_sum_right]
    rw [Finset.sum_congr rfl hchar, smul_sub, Finset.smul_sum]
    dsimp [ν]
    have hsum : (∑ i ∈ S, (a + c i) • P i) =
        (∑ i ∈ S, a • P i) + ∑ i ∈ S, c i • P i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => add_smul a (c i) (P i)
    rw [hsum]
    abel
  let ξ := a⁻¹ • Q + ∑ i ∈ S, (a + c i)⁻¹ • P i
  have hv : measureConv ν ξ = diracZero := by
    dsimp [ξ]
    rw [conv_add_right, conv_smul_right, hQ, smul_smul, inv_mul_cancel₀ ha, one_smul,
      conv_sum_right]
    have hterm : ∀ i ∈ S, measureConv ν ((a + c i)⁻¹ • P i) = P i := by
      intro i hi
      rw [conv_smul_right, hchar i hi, smul_smul, inv_mul_cancel₀ (hc i hi), one_smul]
    rw [Finset.sum_congr rfl hterm]
    exact sub_add_cancel _ _
  exact ⟨ξ, hv, (conv_comm ξ ν).trans hv⟩

private theorem small_scalar (S : Finset ℤ) (c : ℤ → ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ a : ℂ, ‖a‖ < r ∧ a ≠ 0 ∧ ∀ i ∈ S, a + c i ≠ 0 := by
  classical
  let bad : Finset ℂ := insert 0 (S.image fun i => -c i)
  have hd := (bad.finite_toSet.countable).dense_compl ℂ
  obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp (hd (0 : ℂ)) r hr
  refine ⟨a, ?_, ?_, ?_⟩
  · simpa [dist_comm, dist_zero_right] using hdist
  · intro h
    exact ha (by simp [h, bad])
  · intro i hi h
    have h' : a = -c i := eq_neg_of_add_eq_zero_left h
    exact ha (Finset.mem_insert_of_mem (h'.symm ▸ Finset.mem_image_of_mem (fun j => -c j) hi))

private def polySpace : Submodule ℂ L := Submodule.span ℂ (range χL)

private theorem poly_mem (S : Finset ℤ) (c : ℤ → ℂ) :
    (∑ i ∈ S, c i • χL i) ∈ polySpace :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

private theorem poly_near (f : L) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℤ →₀ ℂ, ‖f - ∑ i ∈ c.support, c i • χL i‖ < r := by
  have hd : polySpace.topologicalClosure = ⊤ :=
    span_fourierLp_closure_eq_top (by simp)
  have hf : f ∈ closure (polySpace : Set L) := by
    change f ∈ polySpace.topologicalClosure
    rw [hd]
    trivial
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hf r hr
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  exact ⟨c, by simpa [Finsupp.sum, dist_eq_norm, dist_comm f] using hd⟩

private theorem local_kernel (S : Finset ℤ) {d : ℝ} (hd : 0 < d) :
    ∃ k : L, ‖k‖ = 1 ∧ ∀ n ∈ S, ‖coeff n k - 1‖ ≤ d := by
  have hnear : ∀ᶠ x : T in 𝓝 0, ∀ n ∈ S, ‖χ (-n) x - 1‖ < d := by
    apply (eventually_all_finset S).2
    intro n hn
    have h : Continuous (fun x : T => ‖χ (-n) x - 1‖) :=
      ((χ (-n)).continuous.sub continuous_const).norm
    apply h.continuousAt.eventually_lt continuousAt_const
    simpa only [fourier_eval_zero, sub_self, norm_zero] using hd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let A := Metric.ball (0 : T) r
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hm : haar A < ⊤ := measure_lt_top _ _
  let b := haar.real A
  have hb : 0 < b := ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos haar ⟨0, Metric.mem_ball_self hr⟩).ne') hm.ne
  let z : ℂ := (b : ℂ)⁻¹
  have hz : ‖z‖ = b⁻¹ := by simp [z, abs_of_pos hb]
  let k : L := indicatorConstLp 1 hA hm.ne z
  refine ⟨k, ?_, ?_⟩
  · change ‖indicatorConstLp 1 hA hm.ne z‖ = _
    rw [norm_indicatorConstLp (by simp) (by simp), hz]
    simpa only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
      inv_mul_cancel₀ hb.ne'
  · intro n hn
    have ck : coeff n k = z * (∫ x in A, χ (-n) x ∂haar) := by
      change (∫ x : T, χ (-n) x * k x ∂haar) = _
      rw [← integral_const_mul, ← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 1) (c := z) (hμs := hm.ne) (hs := hA)] with x hx
      change k x = A.indicator (fun _ => z) x at hx
      by_cases h : x ∈ A <;> simp [hx, h, mul_comm]
    have h1 : z * (∫ _ in A, (1 : ℂ) ∂haar) = 1 := by
      rw [setIntegral_const, Complex.real_smul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast hb.ne')
    have hdiff : ‖coeff n k - 1‖ = ‖z‖ * ‖∫ x in A, (χ (-n) x - 1) ∂haar‖ := by
      have hc : Integrable (χ (-n)) haar := (χ (-n)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      calc
        _ = ‖z * (∫ x in A, χ (-n) x ∂haar) - z * (∫ _ in A, (1 : ℂ) ∂haar)‖ := by
          rw [← ck, h1]
        _ = _ := by
          rw [← mul_sub, ← integral_sub hc.integrableOn (integrable_const _), norm_mul]
    rw [hdiff, hz]
    calc
      _ ≤ b⁻¹ * (b * d) := mul_le_mul_of_nonneg_left
        ((norm_setIntegral_le_of_norm_le_const hm
          (fun x hx => (hball hx n hn).le)).trans_eq (mul_comm d b))
        (by positivity)
      _ = d := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

/-- The kernel interpolates finitely many Fourier coefficients with bounded total variation. -/
private theorem polynomial_kernel (S : Finset ℤ) :
    ∃ q ∈ polySpace, ‖q‖ ≤ 3 ∧ ∀ n ∈ S, coeff n q = 1 := by
  classical
  let d : ℝ := 1 / ((S.card : ℝ) + 1)
  have hd : 0 < d := by positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) S.card]) (by positivity)
  have hdcard : (S.card : ℝ) * d ≤ 1 := by
    dsimp [d]
    rw [mul_one_div]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  obtain ⟨k, hk, hcoef⟩ := local_kernel S (half_pos hd)
  obtain ⟨c, hc⟩ := poly_near k (half_pos hd)
  let p : L := ∑ i ∈ c.support, c i • χL i
  have hp : ‖p‖ ≤ 2 := by
    have ht' : ‖p‖ ≤ ‖k - p‖ + ‖k‖ := by
      calc
        ‖p‖ = ‖(p - k) + k‖ := by rw [sub_add_cancel]
        _ ≤ ‖p - k‖ + ‖k‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev p k]
    change ‖k - p‖ < d / 2 at hc
    linarith
  have he (i : ℤ) (hi : i ∈ S) : ‖1 - coeff i p‖ ≤ d := by
    have ht : ‖coeff i k - coeff i p‖ ≤ ‖k - p‖ := by
      rw [← map_sub]
      exact norm_coeff_le _ _
    have h : ‖1 - coeff i p‖ ≤ ‖coeff i k - 1‖ + ‖coeff i k - coeff i p‖ := by
      simpa only [dist_eq_norm, norm_sub_rev (1 : ℂ) (coeff i k)] using
        dist_triangle (1 : ℂ) (coeff i k) (coeff i p)
    exact h.trans (by linarith [hcoef i hi])
  let e : ℤ → ℂ := fun i => 1 - coeff i p
  let q : L := p + ∑ i ∈ S, e i • χL i
  refine ⟨q, Submodule.add_mem _ (poly_mem _ _) (poly_mem _ _), ?_, ?_⟩
  · have ht : ‖∑ i ∈ S, e i • χL i‖ ≤ 1 := calc
      _ ≤ ∑ i ∈ S, ‖e i • χL i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, d := Finset.sum_le_sum (fun i hi => by
        rw [norm_smul, norm_charL, mul_one]
        exact he i hi)
      _ ≤ 1 := by simpa using hdcard
    exact (norm_add_le _ _).trans (by linarith)
  · intro n hn
    change coeff n (p + ∑ i ∈ S, e i • χL i) = 1
    rw [map_add, coeff_poly S e n, if_pos hn]
    change coeff n p + (1 - coeff n p) = 1
    ring

/-- Convolution with the kernel preserves the action on its interpolated characters. -/
private theorem kernel_preserves (μ : M) {q : L} (hq : q ∈ polySpace) (j : ℤ) :
    measureConv (measureConv μ (D q)) (P j) = coeff j q • (measureConv μ (P j)) := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  simp only [Finsupp.sum]
  rw [conv_mu_poly, conv_poly_char, coeff_poly, conv_char]
  by_cases hj : j ∈ c.support
  · rw [if_pos hj, if_pos hj, smul_smul]
  · rw [if_neg hj, if_neg hj]
    exact (zero_smul ℂ (mcoeff μ j • P j)).symm

private theorem strict_density : type_of% @main := by
  classical
  intro μ F ε hε
  let B : ℝ := 4 * tv μ + 1
  have hB : 0 < B := by
    dsimp [B]
    linarith [tv_nonneg μ]
  let r : ℝ := ε / (2 * B)
  have hr : 0 < r := by positivity
  choose c hc using fun f : L => poly_near f hr
  let g (f : L) : L := ∑ i ∈ (c f).support, c f i • χL i
  let S := F.biUnion fun f => (c f).support
  obtain ⟨q, hq, hqnorm, hqcoeff⟩ := polynomial_kernel S
  let w := measureConv μ (D q)
  have hw : tv w ≤ tv μ * 3 := calc
    _ ≤ tv μ * tv (D q) := tv_conv_le _ _
    _ ≤ tv μ * 3 := by rw [tv_D]; gcongr
  have hwμ : tv (w - μ) ≤ B := by
    have h := tv_sub_le w μ
    dsimp [B]
    linarith
  have hchar (i : ℤ) (hi : i ∈ S) : measureConv (w - μ) (P i) = 0 := by
    rw [conv_sub_left]
    change measureConv (measureConv μ (D q)) (P i) - measureConv μ (P i) = 0
    rw [kernel_preserves μ hq i, hqcoeff i hi, one_smul, sub_self]
  have hfzero (f : L) (hf : f ∈ F) : measureConv (w - μ) (D (g f)) = 0 := by
    dsimp [g]
    rw [map_sum, conv_sum_right]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul, conv_smul_right]
    change c f i • (measureConv (w - μ) (P i)) = 0
    rw [hchar i (Finset.mem_biUnion.mpr ⟨f, hf, hi⟩)]
    exact smul_zero_measure (c f i)
  have hstrict (f : L) (hf : f ∈ F) : tv (measureConv (w - μ) (D f)) < ε / 2 := by
    have he : tv (measureConv (w - μ) (D f)) = tv (measureConv (w - μ) (D (f - g f))) := by
      rw [map_sub, conv_sub_right, hfzero f hf, sub_zero]
    rw [he]
    calc
      _ ≤ tv (w - μ) * tv (D (f - g f)) := tv_conv_le _ _
      _ ≤ B * ‖f - g f‖ := by rw [tv_D]; gcongr
      _ < B * r := mul_lt_mul_of_pos_left (hc f) hB
      _ = ε / 2 := by dsimp [r]; field_simp
  let C : ℝ := (∑ f ∈ F, ‖f‖) + 1
  have hC : 0 < C := by
    dsimp [C]
    have h : 0 ≤ ∑ f ∈ F, ‖f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let t : ℝ := ε / (2 * C)
  have ht : 0 < t := by positivity
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  let d : ℤ → ℂ := fun i => b i * mcoeff μ i
  have hpoly : w = ∑ i ∈ b.support, d i • P i := by
    dsimp [w]
    rw [← hb]
    exact conv_mu_poly μ b.support b
  obtain ⟨a, hat, ha, had⟩ := small_scalar b.support d ht
  let ν := a • diracZero + w
  have hinv : IsInvertible ν := by
    dsimp [ν]
    rw [hpoly]
    exact invertible_poly _ _ _ ha had
  refine ⟨ν, hinv, ?_⟩
  intro f hf
  have hfC : ‖f‖ ≤ C := by
    have h : ‖f‖ ≤ ∑ u ∈ F, ‖u‖ :=
      Finset.single_le_sum (fun u _ => norm_nonneg u) hf
    dsimp [C]
    linarith
  have hpert : tv (measureConv (a • diracZero) (D f)) < ε / 2 := calc
    _ ≤ tv (a • diracZero) * tv (D f) := tv_conv_le _ _
    _ ≤ ‖a‖ * C := by rw [tv_smul_unit, tv_D]; gcongr
    _ < t * C := mul_lt_mul_of_pos_right hat hC
    _ = ε / 2 := by dsimp [t]; field_simp
  have htv : tv (measureConv (ν - μ) (D f)) < ε := by
    change tv (measureConv (a • diracZero + w - μ) (D f)) < ε
    rw [add_sub_assoc, conv_add_left]
    exact (tv_add_le _ _).trans_lt (by linarith [hpert, hstrict f hf])
  have hmass : mass (measureConv (ν - μ) (D f)) < ENNReal.ofReal ε := by
    rw [← ofReal_tv]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 htv
  refine ⟨hmass, ?_⟩
  change mass (measureConv (D f) (ν - μ)) < ENNReal.ofReal ε
  rwa [conv_comm (D f) (ν - μ)]

end

end OMA.S_mo_307223

theorem OMA.solution : type_of% @OMA.S_mo_307223.main :=
  OMA.S_mo_307223.strict_density
