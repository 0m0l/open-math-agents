import OMAStatements.S_mo_443944

/-!
# Disproof of `OMA.S_mo_443944.main`

We construct an explicit closed-form counterexample in dimension `n = 2` on the smooth
annular domain `Ω = {x ∈ ℝ² : 1 < ‖x‖ < 2}`:
  `u(z) = η(|z|) * Re((2 - z) * log(2 - z))`,
where `η` is a smooth radial cutoff with `η(r) = 0` for `r ≤ 4/3` and `η(r) = 1` for
`r ≥ 5/3`.

Key properties established below:
1. `u ∈ H¹_{Γ₀}(Ω)` is approximated in `H¹(Ω) × L²(Γ₁)` by the globally smooth functions
   `u_δ(z) = ζ_δ(|z|) * η(|z|) * Re((2 + δ - z) * log(2 + δ - z))` vanishing near `Γ₀`,
   with uniform `L²` domination by `C * (|2 - z|^{-1/4} + 1)` on `Ω` and `Γ₁`.
2. Since `z ↦ Re((2 - z) * log(2 - z))` is harmonic on `Ω`, the weak Laplacian `Δu` is
   supported on the compact sub-annulus `{4/3 ≤ |z| ≤ 5/3}`, hence `Δu ∈ L²(Ω)` and
   `f := -Δu + u ∈ L²(Ω)`.
3. On `Γ₁ = {|z| = 2}`, `g := (u + ∂_r u)|_{Γ₁} ∈ L²(Γ₁)`. Passing `δ → 0⁺` in Green's
   first identity yields that `u` is a weak solution of the mixed Dirichlet–Robin problem.
4. However, `u ∉ H²(Ω)`: on disjoint dyadic rectangles near `(2, 0)` inside
   `{5/3 < |z| < 2}`, `∂_{00} u(x, y) = (2 - x) / ((2 - x)² + y²)` is positive and forces
   the pairing against smooth compactly supported sums `φ_N` to grow linearly in `N` while
   `‖φ_N‖_{L²(Ω)} = O(√N)`, contradicting `L²` integrability of the weak derivative `∂_{00} u`.
-/

open MeasureTheory Set Filter Topology
open scoped Real ENNReal NNReal Pointwise

namespace OMA.P_mo_443944

open OMA.S_mo_443944

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev Ω : Set E2 := annulus 2 1 2

/-! ### Section 1: Elementary `L²` Cauchy–Schwarz, Coordinates, and Sphere/Polar Measures -/

private lemma cauchy_schwarz_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ}
    (ha : Integrable (fun x => (a x) ^ 2) μ)
    (hb : Integrable (fun x => (b x) ^ 2) μ)
    (hab : Integrable (fun x => a x * b x) μ) :
    |∫ x, a x * b x ∂μ| ≤ Real.sqrt (∫ x, (a x) ^ 2 ∂μ) * Real.sqrt (∫ x, (b x) ^ 2 ∂μ) := by
  set A := ∫ x, (a x) ^ 2 ∂μ
  set B := ∫ x, (b x) ^ 2 ∂μ
  set C := ∫ x, a x * b x ∂μ
  have hA : 0 ≤ A := integral_nonneg (fun x => sq_nonneg (a x))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnonneg : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have hexp : (fun x => (t * a x - b x) ^ 2) =
        fun x => (t ^ 2 * (a x) ^ 2 - (2 * t) * (a x * b x)) + (b x) ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x => t ^ 2 * (a x) ^ 2 - (2 * t) * (a x * b x)) μ :=
      (ha.const_mul (t ^ 2)).sub (hab.const_mul (2 * t))
    rw [hexp, integral_add hsub_int hb,
      integral_sub (ha.const_mul (t ^ 2)) (hab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    linarith
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt
      push Not at hgt
      rw [hA0, zero_mul] at hgt
      have hCne : C ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hgt; exact lt_irrefl 0 hgt
      have h := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at h
      have hcalc : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h := hquad (C / A)
      have hcalc : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp; ring
      rw [hcalc] at h
      have hmul : 0 ≤ (B - C ^ 2 / A) * A := mul_nonneg h hA
      have hmul2 : (B - C ^ 2 / A) * A = A * B - C ^ 2 := by field_simp
      linarith
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hC2

private lemma integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ}
    (ha_m : AEStronglyMeasurable a μ) (hb_m : AEStronglyMeasurable b μ)
    (ha : Integrable (fun x => (a x) ^ 2) μ) (hb : Integrable (fun x => (b x) ^ 2) μ) :
    Integrable (fun x => a x * b x) μ := by
  have hdom : Integrable (fun x => ((a x) ^ 2 + (b x) ^ 2) / 2) μ := (ha.add hb).div_const 2
  refine Integrable.mono' hdom (ha_m.mul hb_m) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ (|a x| - |b x|) ^ 2 := sq_nonneg _
  have h2 : |a x * b x| = |a x| * |b x| := abs_mul _ _
  have h3 : |a x| ^ 2 = (a x) ^ 2 := sq_abs _
  have h4 : |b x| ^ 2 = (b x) ^ 2 := sq_abs _
  nlinarith

private lemma memLp_two_mul_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => a x * b x) μ :=
  integrable_mul_of_integrable_sq ha.aestronglyMeasurable hb.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha)
    ((memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hb)

/-- Linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`. -/
private noncomputable def e2ToC : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' c x := by apply Complex.ext <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' x := by
    rw [Complex.norm_def, EuclideanSpace.norm_eq]
    congr 1
    simp [Complex.normSq_apply, Fin.sum_univ_two, sq]

private lemma e2ToC_apply_re (x : E2) : (e2ToC x).re = x 0 := rfl
private lemma e2ToC_apply_im (x : E2) : (e2ToC x).im = x 1 := rfl
private lemma e2ToC_symm_apply (z : ℂ) : e2ToC.symm z = WithLp.toLp 2 ![z.re, z.im] := rfl

private lemma e2ToC_single_zero : e2ToC (EuclideanSpace.single 0 1) = 1 := by
  apply Complex.ext <;> simp [e2ToC]

private lemma e2ToC_single_one : e2ToC (EuclideanSpace.single 1 1) = Complex.I := by
  apply Complex.ext <;> simp [e2ToC]

private noncomputable def r2ToE2 (p : ℝ × ℝ) : E2 := e2ToC.symm ⟨p.1, p.2⟩

private lemma r2ToE2_apply_zero (a b : ℝ) : r2ToE2 (a, b) 0 = a := by
  simp [r2ToE2, e2ToC_symm_apply]

private lemma r2ToE2_apply_one (a b : ℝ) : r2ToE2 (a, b) 1 = b := by
  simp [r2ToE2, e2ToC_symm_apply]

private lemma r2ToE2_coords (x : E2) : r2ToE2 (x 0, x 1) = x := by
  ext i; fin_cases i <;> simp [r2ToE2, e2ToC_symm_apply]

private lemma r2ToE2_eq_add_smul (a b : ℝ) :
    r2ToE2 (a, b) = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [r2ToE2, e2ToC_symm_apply]

private lemma e2ToC_r2ToE2 (a b : ℝ) : e2ToC (r2ToE2 (a, b)) = ⟨a, b⟩ := by
  simp [r2ToE2]

private lemma norm_r2ToE2_sq (a b : ℝ) : ‖r2ToE2 (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h := e2ToC.norm_map (r2ToE2 (a, b))
  rw [← h, e2ToC_r2ToE2, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma abs_coord_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private noncomputable def e2ToR2 : E2 ≃ᵐ ℝ × ℝ :=
  e2ToC.toHomeomorph.toMeasurableEquiv.trans Complex.measurableEquivRealProd

private lemma e2ToR2_apply (x : E2) : e2ToR2 x = (x 0, x 1) := rfl
private lemma e2ToR2_symm_apply (p : ℝ × ℝ) : e2ToR2.symm p = r2ToE2 p := rfl

private lemma measurePreserving_e2ToC : MeasurePreserving e2ToC volume volume :=
  e2ToC.measurePreserving

private lemma measurePreserving_e2ToC_symm : MeasurePreserving e2ToC.symm volume volume :=
  e2ToC.symm.measurePreserving

private lemma measurePreserving_e2ToR2 : MeasurePreserving e2ToR2 volume volume :=
  Complex.volume_preserving_equiv_real_prod.comp measurePreserving_e2ToC

private lemma measurePreserving_r2ToE2 : MeasurePreserving e2ToR2.symm volume volume :=
  measurePreserving_e2ToR2.symm

/-- Polar point `(r cos θ, r sin θ)` in `E2`. -/
private noncomputable def e2Polar (r θ : ℝ) : E2 :=
  e2ToC.symm (Complex.polarCoord.symm (r, θ))

private lemma e2ToC_e2Polar (r θ : ℝ) :
    e2ToC (e2Polar r θ) = (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) := by
  simp [e2Polar, Complex.polarCoord_symm_apply]

private lemma e2Polar_eq_r2ToE2 (r θ : ℝ) :
    e2Polar r θ = r2ToE2 (r * Real.cos θ, r * Real.sin θ) := by
  apply e2ToC.injective
  rw [e2ToC_e2Polar, e2ToC_r2ToE2]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma norm_e2Polar (r θ : ℝ) : ‖e2Polar r θ‖ = |r| := by
  rw [e2Polar, LinearIsometryEquiv.norm_map, Complex.norm_polarCoord_symm]

private lemma e2Polar_smul (r θ : ℝ) : e2Polar r θ = r • e2Polar 1 θ := by
  apply e2ToC.injective
  rw [map_smul, e2ToC_e2Polar, e2ToC_e2Polar, Complex.real_smul]
  simp only [Complex.ofReal_one, one_mul]

private lemma e2Polar_neg_pi (r : ℝ) : e2Polar r (-Real.pi) = e2Polar r Real.pi := by
  rw [e2Polar_eq_r2ToE2, e2Polar_eq_r2ToE2]
  simp [Real.cos_neg, Real.sin_neg, Real.sin_pi]

/-- Unit circle parameterization `θ ↦ (cos θ, sin θ)` into `Metric.sphere (0 : E2) 1`. -/
private noncomputable def unitCircle (θ : ℝ) : Metric.sphere (0 : E2) 1 :=
  ⟨e2Polar 1 θ, by rw [Metric.mem_sphere, dist_zero_right, norm_e2Polar, abs_one]⟩

private lemma unitCircle_val (θ : ℝ) : (unitCircle θ : E2) = e2Polar 1 θ := rfl

private lemma smul_unitCircle (r θ : ℝ) : r • (unitCircle θ : E2) = e2Polar r θ :=
  (e2Polar_smul r θ).symm

private lemma continuous_r2ToE2 : Continuous r2ToE2 := by
  change Continuous (fun p : ℝ × ℝ => e2ToC.symm (Complex.equivRealProdCLM.symm p))
  exact e2ToC.symm.continuous.comp Complex.equivRealProdCLM.symm.continuous

private lemma continuous_e2Polar : Continuous (fun p : ℝ × ℝ => e2Polar p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => e2Polar p.1 p.2) =
      fun p => r2ToE2 (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
    funext fun p => e2Polar_eq_r2ToE2 p.1 p.2
  rw [h]
  exact continuous_r2ToE2.comp (by fun_prop)

private lemma continuous_unitCircle : Continuous unitCircle :=
  Continuous.subtype_mk (continuous_e2Polar.comp (continuous_const.prodMk continuous_id)) _

private lemma measurable_unitCircle : Measurable unitCircle :=
  continuous_unitCircle.measurable

private lemma isOpen_Ω : IsOpen Ω :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma measurableSet_Ω : MeasurableSet Ω := isOpen_Ω.measurableSet

private lemma Ω_subset_ball : Ω ⊆ Metric.ball (0 : E2) 2 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.2

private lemma measure_Ω_lt_top : volume Ω < ⊤ :=
  lt_of_le_of_lt (measure_mono Ω_subset_ball) measure_ball_lt_top

private lemma isFiniteMeasure_Ω : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ω_lt_top⟩

private lemma toSphere_eq_map_unitCircle :
    (volume.toSphere (E := E2)) = (volume.restrict (Ioc (-Real.pi) Real.pi)).map unitCircle := by
  ext s hs
  rw [Measure.toSphere_apply' _ hs, Measure.map_apply measurable_unitCircle hs]
  have hdim : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  rw [hdim]
  set A : Set E2 := Ioo (0 : ℝ) 1 • ((↑) '' s)
  have hA_meas : MeasurableSet A := by
    have h1 : A = (Subtype.val : ({0}ᶜ : Set E2) → E2) ''
        (homeomorphUnitSphereProd E2 ⁻¹' (s ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩)) := by
      ext x
      constructor
      · rintro ⟨t, ht, y, ⟨ω, hω, rfl⟩, rfl⟩
        have hω1 : ‖(ω : E2)‖ = 1 := by simp
        have hxne : t • (ω : E2) ≠ 0 := by
          intro h0
          have hn := congrArg norm h0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hω1, mul_one, norm_zero] at hn
          linarith [ht.1]
        have hxmem : t • (ω : E2) ∈ ({0}ᶜ : Set E2) := by simp [hxne]
        refine ⟨⟨t • (ω : E2), hxmem⟩, ?_, rfl⟩
        have hnt : ‖t • (ω : E2)‖ = t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hω1, mul_one]
        constructor
        · have heq : (homeomorphUnitSphereProd E2 ⟨t • (ω : E2), hxmem⟩).1 = ω := by
            ext i
            simp [homeomorphUnitSphereProd, hnt, inv_smul_smul₀ ht.1.ne']
          rwa [heq]
        · show ((homeomorphUnitSphereProd E2 ⟨t • (ω : E2), hxmem⟩).2 : ℝ) < 1
          simp [homeomorphUnitSphereProd, hnt, ht.2]
      · rintro ⟨⟨x, hxmem⟩, ⟨h1, h2⟩, rfl⟩
        set ω := (homeomorphUnitSphereProd E2 ⟨x, hxmem⟩).1
        have hxne : x ≠ 0 := by simpa using hxmem
        have hnt_pos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
        have hnt_lt : ‖x‖ < 1 := by
          have hlt : ((homeomorphUnitSphereProd E2 ⟨x, hxmem⟩).2 : ℝ) < (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ)) :=
            Subtype.coe_lt_coe.mpr h2
          rwa [homeomorphUnitSphereProd_apply_snd_coe] at hlt
        refine ⟨‖x‖, ⟨hnt_pos, hnt_lt⟩, (ω : E2), ⟨ω, h1, rfl⟩, ?_⟩
        simp [ω, homeomorphUnitSphereProd, smul_inv_smul₀ hnt_pos.ne']
    rw [h1]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
      ((homeomorphUnitSphereProd E2).measurable (hs.prod measurableSet_Iio))
  have hvolA : volume A = ∫⁻ x : E2, A.indicator 1 x := (lintegral_indicator_one hA_meas).symm
  rw [hvolA]
  have hcomp : ∫⁻ x : E2, A.indicator 1 x = ∫⁻ z : ℂ, A.indicator 1 (e2ToC.symm z) := by
    symm
    exact measurePreserving_e2ToC_symm.lintegral_comp_emb e2ToC.symm.toHomeomorph.measurableEmbedding _
  rw [hcomp, ← Complex.lintegral_comp_polarCoord_symm]
  have hmem : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      ENNReal.ofReal p.1 • A.indicator 1 (e2ToC.symm (Complex.polarCoord.symm p)) =
        (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r) p.1 *
        (unitCircle ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    change ENNReal.ofReal p.1 * A.indicator 1 (e2Polar p.1 p.2) = _
    have hiff : e2Polar p.1 p.2 ∈ A ↔ p.1 ∈ Ioo (0 : ℝ) 1 ∧ unitCircle p.2 ∈ s := by
      constructor
      · rintro ⟨t, ht, y, ⟨ω, hω, rfl⟩, heq⟩
        have hω1 : ‖(ω : E2)‖ = 1 := by simp
        have hnorm : p.1 = t := by
          have h1 := congrArg norm heq
          rw [norm_e2Polar, abs_of_pos hp1, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1,
            hω1, mul_one] at h1
          exact h1.symm
        subst hnorm
        refine ⟨ht, ?_⟩
        have hsmul : p.1 • (unitCircle p.2 : E2) = p.1 • (ω : E2) := by
          rw [smul_unitCircle]; exact heq.symm
        have hvec : (unitCircle p.2 : E2) = (ω : E2) := smul_right_injective E2 hp1.ne' hsmul
        have : unitCircle p.2 = ω := Subtype.ext hvec
        rwa [this]
      · rintro ⟨ht, hω⟩
        refine ⟨p.1, ht, (unitCircle p.2 : E2), ⟨unitCircle p.2, hω, rfl⟩, ?_⟩
        exact smul_unitCircle p.1 p.2
    by_cases h1 : p.1 ∈ Ioo (0 : ℝ) 1
    · by_cases h2 : unitCircle p.2 ∈ s
      · have hA1 : e2Polar p.1 p.2 ∈ A := hiff.mpr ⟨h1, h2⟩
        simp [h1, h2, hA1]
      · have hA1 : e2Polar p.1 p.2 ∉ A := fun h => h2 (hiff.mp h).2
        simp [h1, h2, hA1]
    · have hA1 : e2Polar p.1 p.2 ∉ A := fun h => h1 (hiff.mp h).1
      simp [h1, hA1]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hmem]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hf1 : Measurable (fun r : ℝ => (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r) r) :=
    (ENNReal.measurable_ofReal).indicator measurableSet_Ioo
  have hf2 : Measurable (fun θ : ℝ => (unitCircle ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) θ) :=
    measurable_const.indicator (measurable_unitCircle hs)
  rw [lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable]
  have hint2 : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      (unitCircle ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) θ =
      (volume.restrict (Ioc (-Real.pi) Real.pi)) (unitCircle ⁻¹' s) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact lintegral_indicator_one (measurable_unitCircle hs)
  rw [hint2]
  have hint1 : ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal r) r =
      ENNReal.ofReal (1 / 2) := by
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (fun r hr => hr.1)]
    have hIoo : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r = ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r :=
      setLIntegral_congr Ioo_ae_eq_Ioc
    have hid_int : IntegrableOn (fun r : ℝ => r) (Ioc (0 : ℝ) 1) volume :=
      (continuousOn_id.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [hIoo, ← ofReal_integral_eq_lintegral_ofReal hid_int]
    · rw [← intervalIntegral.integral_of_le zero_le_one]
      norm_num
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => hr.1.le)
  rw [hint1, ← mul_assoc]
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [Nat.cast_ofNat, htwo, one_mul]

private lemma integral_toSphere_eq {f : Metric.sphere (0 : E2) 1 → ℝ}
    (hf : AEStronglyMeasurable f (volume.toSphere (E := E2))) :
    ∫ ω, f ω ∂volume.toSphere = ∫ θ in (-Real.pi)..Real.pi, f (unitCircle θ) := by
  rw [toSphere_eq_map_unitCircle] at hf ⊢
  rw [integral_map measurable_unitCircle.aemeasurable hf,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private lemma integrable_toSphere_iff {f : Metric.sphere (0 : E2) 1 → ℝ}
    (hf : AEStronglyMeasurable f (volume.toSphere (E := E2))) :
    Integrable f (volume.toSphere (E := E2)) ↔
      IntegrableOn (fun θ => f (unitCircle θ)) (Ioc (-Real.pi) Real.pi) volume := by
  rw [toSphere_eq_map_unitCircle] at hf ⊢
  exact integrable_map_measure hf measurable_unitCircle.aemeasurable

private lemma integral_annulus_polar_of_continuous {f : E2 → ℝ} (hf : Continuous f) :
    ∫ x in Ω, f x = ∫ r in (1 : ℝ)..2, ∫ θ in (-Real.pi)..Real.pi, r * f (e2Polar r θ) := by
  rw [← integral_indicator measurableSet_Ω]
  have hcomp : ∫ x : E2, Ω.indicator f x = ∫ z : ℂ, Ω.indicator f (e2ToC.symm z) := by
    symm
    exact measurePreserving_e2ToC_symm.integral_comp e2ToC.symm.toHomeomorph.measurableEmbedding _
  rw [hcomp, ← Complex.integral_comp_polarCoord_symm]
  have hcongr : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      p.1 • Ω.indicator f (e2ToC.symm (Complex.polarCoord.symm p)) =
        (Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun q => q.1 * f (e2Polar q.1 q.2)) p := by
    intro p hp
    change p.1 * Ω.indicator f (e2Polar p.1 p.2) = _
    have hp1 : 0 < p.1 := hp.1
    have hp2 : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
    have hmem : e2Polar p.1 p.2 ∈ Ω ↔ p.1 ∈ Ioo (1 : ℝ) 2 := by
      simp only [Ω, annulus, mem_ofPred_eq, norm_e2Polar, abs_of_pos hp1, mem_Ioo]
    by_cases h1 : p.1 ∈ Ioo (1 : ℝ) 2
    · have hΩ : e2Polar p.1 p.2 ∈ Ω := hmem.mpr h1
      simp [h1, hp2, hΩ]
    · have hΩ : e2Polar p.1 p.2 ∉ Ω := fun h => h1 (hmem.mp h)
      simp [h1, hΩ]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  have hsub : Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    intro p hp
    exact ⟨lt_trans zero_lt_one hp.1.1, hp.2⟩
  rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hcont_q : Continuous (fun q : ℝ × ℝ => q.1 * f (e2Polar q.1 q.2)) :=
    continuous_fst.mul (hf.comp continuous_e2Polar)
  have hint_prod : Integrable (fun q : ℝ × ℝ => q.1 * f (e2Polar q.1 q.2))
      ((volume.restrict (Ioc (1 : ℝ) 2)).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hcont_q.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_prod _ hint_prod,
    intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  congr 1
  ext r
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private lemma integral_rect_e2 {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : E2 → ℝ}
    (hf : IntegrableOn f (e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d)) volume) :
    ∫ x in e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d), f x =
      ∫ t in a..b, ∫ s in c..d, f (r2ToE2 (t, s)) := by
  have hmeas : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
  rw [← integral_indicator (e2ToR2.measurable hmeas)]
  have hcomp := measurePreserving_r2ToE2.integral_comp e2ToR2.symm.measurableEmbedding
    (fun x => (e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d)).indicator f x)
  rw [← hcomp]
  have hind : (fun p : ℝ × ℝ => (e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d)).indicator f (e2ToR2.symm p)) =
      (Ioc a b ×ˢ Ioc c d).indicator (fun p => f (r2ToE2 p)) := by
    ext p
    by_cases hp : p ∈ Ioc a b ×ˢ Ioc c d
    · rw [indicator_of_mem (by rw [mem_preimage, e2ToR2.apply_symm_apply]; exact hp),
        indicator_of_mem hp, e2ToR2_symm_apply]
    · rw [indicator_of_notMem (by rw [mem_preimage, e2ToR2.apply_symm_apply]; exact hp),
        indicator_of_notMem hp]
  rw [hind, integral_indicator hmeas, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint : Integrable (fun p : ℝ × ℝ => f (r2ToE2 p))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h1 : Integrable (fun p : ℝ × ℝ => (e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d)).indicator f (e2ToR2.symm p)) volume :=
      (measurePreserving_r2ToE2.integrable_comp_emb e2ToR2.symm.measurableEmbedding).mpr
        (hf.integrable_indicator (e2ToR2.measurable hmeas))
    rw [hind] at h1
    exact (integrable_indicator_iff hmeas).mp h1
  rw [integral_prod _ hint, intervalIntegral.integral_of_le hab]
  congr 1
  ext t
  rw [intervalIntegral.integral_of_le hcd]

private lemma integral_rect_e2_symm {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : E2 → ℝ}
    (hf : IntegrableOn f (e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d)) volume) :
    ∫ x in e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d), f x =
      ∫ s in c..d, ∫ t in a..b, f (r2ToE2 (t, s)) := by
  have hmeas : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
  rw [← integral_indicator (e2ToR2.measurable hmeas)]
  have hcomp := measurePreserving_r2ToE2.integral_comp e2ToR2.symm.measurableEmbedding
    (fun x => (e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d)).indicator f x)
  rw [← hcomp]
  have hind : (fun p : ℝ × ℝ => (e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d)).indicator f (e2ToR2.symm p)) =
      (Ioc a b ×ˢ Ioc c d).indicator (fun p => f (r2ToE2 p)) := by
    ext p
    by_cases hp : p ∈ Ioc a b ×ˢ Ioc c d
    · rw [indicator_of_mem (by rw [mem_preimage, e2ToR2.apply_symm_apply]; exact hp),
        indicator_of_mem hp, e2ToR2_symm_apply]
    · rw [indicator_of_notMem (by rw [mem_preimage, e2ToR2.apply_symm_apply]; exact hp),
        indicator_of_notMem hp]
  rw [hind, integral_indicator hmeas, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint : Integrable (fun p : ℝ × ℝ => f (r2ToE2 p))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h1 : Integrable (fun p : ℝ × ℝ => (e2ToR2 ⁻¹' (Ioc a b ×ˢ Ioc c d)).indicator f (e2ToR2.symm p)) volume :=
      (measurePreserving_r2ToE2.integrable_comp_emb e2ToR2.symm.measurableEmbedding).mpr
        (hf.integrable_indicator (e2ToR2.measurable hmeas))
    rw [hind] at h1
    exact (integrable_indicator_iff hmeas).mp h1
  rw [integral_prod_symm _ hint, intervalIntegral.integral_of_le hcd]
  congr 1
  ext s
  rw [intervalIntegral.integral_of_le hab]

/-! ### Section 2: Calculus Helpers, IBP for Test Functions, and 2D Green's First Identity -/

private lemma fderiv_r2ToE2_apply {f : E2 → ℝ} {x : E2} (a b : ℝ) :
    fderiv ℝ f x (r2ToE2 (a, b)) = a * partialDeriv 0 f x + b * partialDeriv 1 f x := by
  rw [r2ToE2_eq_add_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

private lemma hasDerivAt_r2ToE2_fst (a b : ℝ) :
    HasDerivAt (fun t : ℝ => r2ToE2 (t, b)) (EuclideanSpace.single 0 1) a := by
  have h : (fun t : ℝ => r2ToE2 (t, b)) =
      fun t => r2ToE2 (0, b) + t • EuclideanSpace.single 0 1 := by
    ext t i; fin_cases i <;> simp [r2ToE2, e2ToC_symm_apply]
  rw [h]
  simpa using ((hasDerivAt_id a).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add
    (r2ToE2 (0, b))

private lemma hasDerivAt_r2ToE2_snd (a b : ℝ) :
    HasDerivAt (fun t : ℝ => r2ToE2 (a, t)) (EuclideanSpace.single 1 1) b := by
  have h : (fun t : ℝ => r2ToE2 (a, t)) =
      fun t => r2ToE2 (a, 0) + t • EuclideanSpace.single 1 1 := by
    ext t i; fin_cases i <;> simp [r2ToE2, e2ToC_symm_apply]
  rw [h]
  simpa using ((hasDerivAt_id b).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (r2ToE2 (a, 0))

private lemma partialDeriv_mul {f g : E2 → ℝ} {x : E2} {i : Fin 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x = partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

private lemma partialDeriv_congr_nhds {f g : E2 → ℝ} {x : E2} {i : Fin 2} (h : f =ᶠ[𝓝 x] g) :
    partialDeriv i f x = partialDeriv i g x := by
  unfold partialDeriv
  rw [h.fderiv_eq]

private lemma partialDeriv_const {c : ℝ} {x : E2} {i : Fin 2} :
    partialDeriv i (fun _ : E2 => c) x = 0 := by
  simp [partialDeriv]

private lemma partialDeriv_zero {x : E2} {i : Fin 2} :
    partialDeriv i (0 : E2 → ℝ) x = 0 :=
  partialDeriv_const

private lemma contDiff_partialDeriv {f : E2 → ℝ} {i : Fin 2}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i f) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp h1

private lemma isTestFunction_partialDeriv {φ : E2 → ℝ} {i : Fin 2} (hφ : IsTestFunction Ω φ) :
    IsTestFunction Ω (partialDeriv i φ) := by
  refine ⟨contDiff_partialDeriv hφ.1, ?_, ?_⟩
  · have hsub : tsupport (partialDeriv i φ) ⊆ tsupport φ := by
      refine closure_minimal ?_ isClosed_closure
      intro x hx
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have h0 : partialDeriv i φ x = 0 := by
        rw [partialDeriv_congr_nhds hev]
        exact partialDeriv_zero
      exact hx h0
    exact HasCompactSupport.of_support_subset_isCompact hφ.2.1 ((subset_tsupport _).trans hsub)
  · refine (closure_minimal ?_ isClosed_closure).trans hφ.2.2
    intro x hx
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have h0 : partialDeriv i φ x = 0 := by
      rw [partialDeriv_congr_nhds hev]
      exact partialDeriv_zero
    exact hx h0

private lemma ibp_partialDeriv_test {f φ : E2 → ℝ} {i : Fin 2}
    (hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hf_cont : ContinuousOn f Ω)
    (hpf_cont : ContinuousOn (partialDeriv i f) Ω)
    (hφ : IsTestFunction Ω φ) :
    ∫ x in Ω, f x * partialDeriv i φ x = - ∫ x in Ω, partialDeriv i f x * φ x := by
  set G : E2 → ℝ := fun x => f x * φ x
  set H : E2 → ℝ := fun x => partialDeriv i f x * φ x + f x * partialDeriv i φ x
  have hφ_diff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hφ_cont : Continuous φ := hφ.1.continuous
  have hpφ_cont : Continuous (partialDeriv i φ) := (contDiff_partialDeriv hφ.1).continuous
  have hzero_out : ∀ x, x ∉ Ω → φ x = 0 ∧ partialDeriv i φ x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
    have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact ⟨hev.eq_of_nhds, by rw [partialDeriv_congr_nhds hev]; exact partialDeriv_zero⟩
  have hH_zero : ∀ x, x ∉ Ω → H x = 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hzero_out x hx
    simp [H, h1, h2]
  have hG_zero : ∀ x, x ∉ Ω → G x = 0 := by
    intro x hx
    simp [G, (hzero_out x hx).1]
  have hG_deriv : ∀ x : E2, HasFDerivAt G (fderiv ℝ G x) x ∧ partialDeriv i G x = H x := by
    intro x
    by_cases hx : x ∈ Ω
    · have h1 := hf_diff x hx
      have h2 := hφ_diff x
      exact ⟨(h1.mul h2).hasFDerivAt, partialDeriv_mul h1 h2⟩
    · have hnot : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
      have hevφ : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hevG : G =ᶠ[𝓝 x] (fun _ : E2 => (0 : ℝ)) := hevφ.mono (fun y hy => by simp [G, hy])
      have h0 : HasFDerivAt G (0 : E2 →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hevG
      refine ⟨by rw [h0.fderiv]; exact h0, ?_⟩
      rw [partialDeriv_congr_nhds hevG, partialDeriv_const, hH_zero x hx]
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact ((hpf_cont.mul hφ_cont.continuousOn).add
        (hf_cont.mul hpφ_cont.continuousOn)).continuousAt (isOpen_Ω.mem_nhds hx)
    · have hnot : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
      have hev : H =ᶠ[𝓝 x] (fun _ : E2 => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        have hevφ : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
        have h1 : φ y = 0 := hevφ.eq_of_nhds
        have h2 : partialDeriv i φ y = 0 := by
          rw [partialDeriv_congr_nhds hevφ]; exact partialDeriv_zero
        simp [H, h1, h2]
      exact (continuousAt_const : ContinuousAt (fun _ : E2 => (0 : ℝ)) x).congr hev.symm
  set Box : Set E2 := e2ToR2 ⁻¹' (Ioc (-3 : ℝ) 3 ×ˢ Ioc (-3 : ℝ) 3)
  have hBox_meas : MeasurableSet Box := e2ToR2.measurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hΩ_sub : Ω ⊆ Box := by
    intro x hx
    have h0 : |x 0| < 2 := lt_of_le_of_lt (abs_coord_le_norm x 0) hx.2
    have h1 : |x 1| < 2 := lt_of_le_of_lt (abs_coord_le_norm x 1) hx.2
    rw [abs_lt] at h0 h1
    change (x 0, x 1) ∈ Ioc (-3 : ℝ) 3 ×ˢ Ioc (-3 : ℝ) 3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hH_int_box : IntegrableOn H Box volume := by
    have hbox_sub : Box ⊆ Metric.closedBall (0 : E2) 5 := by
      intro x hx
      change (x 0, x 1) ∈ Ioc (-3 : ℝ) 3 ×ˢ Ioc (-3 : ℝ) 3 at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 25 := by
        rw [← r2ToE2_coords x, norm_r2ToE2_sq]
        have h0s : (x 0) ^ 2 ≤ 9 := by nlinarith [hx.1.1, hx.1.2]
        have h1s : (x 1) ^ 2 ≤ 9 := by nlinarith [hx.2.1, hx.2.2]
        linarith
      nlinarith [norm_nonneg x]
    exact (hH_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 5)).mono_set hbox_sub
  have hH_eq : ∫ x in Ω, H x = ∫ x in Box, H x := by
    symm
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hBox_meas.nullMeasurableSet hΩ_sub
      (Eventually.of_forall fun x hx => hH_zero x hx.2)
  have hH_zero_int : ∫ x in Ω, H x = 0 := by
    rw [hH_eq]
    fin_cases i
    · rw [integral_rect_e2_symm (by norm_num) (by norm_num) hH_int_box]
      refine (intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) (fun b _ => ?_)).trans
        intervalIntegral.integral_zero
      have hftc : ∫ a in (-3 : ℝ)..3, H (r2ToE2 (a, b)) = G (r2ToE2 (3, b)) - G (r2ToE2 (-3, b)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a => G (r2ToE2 (a, b))) (fun a _ => ?_) ?_
        · obtain ⟨hGd, hGp⟩ := hG_deriv (r2ToE2 (a, b))
          have hd := hGd.comp_hasDerivAt a (hasDerivAt_r2ToE2_fst a b)
          exact hd.congr_deriv hGp
        · exact (hH_cont.comp (continuous_r2ToE2.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
      rw [hftc]
      have h3 : r2ToE2 (3, b) ∉ Ω := by
        intro hmem
        have := abs_coord_le_norm (r2ToE2 (3, b)) 0
        rw [r2ToE2_apply_zero, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
        linarith [hmem.2]
      have hm3 : r2ToE2 (-3, b) ∉ Ω := by
        intro hmem
        have := abs_coord_le_norm (r2ToE2 (-3, b)) 0
        rw [r2ToE2_apply_zero, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
        linarith [hmem.2]
      rw [hG_zero _ h3, hG_zero _ hm3, sub_self]
    · rw [integral_rect_e2 (by norm_num) (by norm_num) hH_int_box]
      refine (intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) (fun a _ => ?_)).trans
        intervalIntegral.integral_zero
      have hftc : ∫ b in (-3 : ℝ)..3, H (r2ToE2 (a, b)) = G (r2ToE2 (a, 3)) - G (r2ToE2 (a, -3)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b => G (r2ToE2 (a, b))) (fun b _ => ?_) ?_
        · obtain ⟨hGd, hGp⟩ := hG_deriv (r2ToE2 (a, b))
          have hd := hGd.comp_hasDerivAt b (hasDerivAt_r2ToE2_snd a b)
          exact hd.congr_deriv hGp
        · exact (hH_cont.comp (continuous_r2ToE2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      rw [hftc]
      have h3 : r2ToE2 (a, 3) ∉ Ω := by
        intro hmem
        have := abs_coord_le_norm (r2ToE2 (a, 3)) 1
        rw [r2ToE2_apply_one, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
        linarith [hmem.2]
      have hm3 : r2ToE2 (a, -3) ∉ Ω := by
        intro hmem
        have := abs_coord_le_norm (r2ToE2 (a, -3)) 1
        rw [r2ToE2_apply_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
        linarith [hmem.2]
      rw [hG_zero _ h3, hG_zero _ hm3, sub_self]
  have hint1 : IntegrableOn (fun x => partialDeriv i f x * φ x) Ω volume := by
    have hcont : Continuous (fun x => partialDeriv i f x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact (hpf_cont.mul hφ_cont.continuousOn).continuousAt (isOpen_Ω.mem_nhds hx)
      · have hnot : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
        have hev : (fun y => partialDeriv i f y * φ y) =ᶠ[𝓝 x] (fun _ : E2 => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          simp [(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds]
        exact (continuousAt_const : ContinuousAt (fun _ : E2 => (0 : ℝ)) x).congr hev.symm
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      (Ω_subset_ball.trans Metric.ball_subset_closedBall)
  have hint2 : IntegrableOn (fun x => f x * partialDeriv i φ x) Ω volume := by
    have hcont : Continuous (fun x => f x * partialDeriv i φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact (hf_cont.mul hpφ_cont.continuousOn).continuousAt (isOpen_Ω.mem_nhds hx)
      · have hnot : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
        have hev : (fun y => f y * partialDeriv i φ y) =ᶠ[𝓝 x] (fun _ : E2 => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          have h0 : partialDeriv i φ y = 0 := by
            rw [partialDeriv_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hy)]
            exact partialDeriv_zero
          simp [h0]
        exact (continuousAt_const : ContinuousAt (fun _ : E2 => (0 : ℝ)) x).congr hev.symm
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      (Ω_subset_ball.trans Metric.ball_subset_closedBall)
  have hadd : ∫ x in Ω, H x =
      (∫ x in Ω, partialDeriv i f x * φ x) + (∫ x in Ω, f x * partialDeriv i φ x) :=
    integral_add hint1 hint2
  linarith

private lemma hasDerivAt_e2Polar_r (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => e2Polar t θ) (r2ToE2 (Real.cos θ, Real.sin θ)) r := by
  have h : (fun t : ℝ => e2Polar t θ) = fun t => t • r2ToE2 (Real.cos θ, Real.sin θ) := by
    ext t
    rw [e2Polar_eq_r2ToE2, r2ToE2_eq_add_smul, r2ToE2_eq_add_smul, smul_add, smul_smul, smul_smul]
  rw [h]
  simpa using (hasDerivAt_id r).smul_const (r2ToE2 (Real.cos θ, Real.sin θ))

private lemma hasDerivAt_e2Polar_theta (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => e2Polar r t) (r2ToE2 (-r * Real.sin θ, r * Real.cos θ)) θ := by
  have h : (fun t : ℝ => e2Polar r t) =
      fun t => (r * Real.cos t) • EuclideanSpace.single 0 1 +
        (r * Real.sin t) • EuclideanSpace.single 1 1 := by
    ext t
    rw [e2Polar_eq_r2ToE2, r2ToE2_eq_add_smul]
  rw [h, r2ToE2_eq_add_smul]
  have h1 : HasDerivAt (fun t : ℝ => r * Real.cos t) (-r * Real.sin θ) θ := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
  have h2 : HasDerivAt (fun t : ℝ => r * Real.sin t) (r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r
  exact (h1.smul_const _).add (h2.smul_const _)

private lemma hasDerivAt_comp_e2Polar_r {v : E2 → ℝ} (hv : Differentiable ℝ v) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => v (e2Polar t θ))
      (Real.cos θ * partialDeriv 0 v (e2Polar r θ) + Real.sin θ * partialDeriv 1 v (e2Polar r θ)) r := by
  have h := (hv (e2Polar r θ)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_e2Polar_r r θ)
  rwa [fderiv_r2ToE2_apply] at h

private lemma hasDerivAt_comp_e2Polar_theta {v : E2 → ℝ} (hv : Differentiable ℝ v) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => v (e2Polar r t))
      (-r * Real.sin θ * partialDeriv 0 v (e2Polar r θ) +
        r * Real.cos θ * partialDeriv 1 v (e2Polar r θ)) θ := by
  have h := (hv (e2Polar r θ)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_e2Polar_theta r θ)
  rwa [fderiv_r2ToE2_apply] at h

private noncomputable def lap2 (v : E2 → ℝ) (x : E2) : ℝ :=
  partialDeriv 0 (partialDeriv 0 v) x + partialDeriv 1 (partialDeriv 1 v) x

private noncomputable def radialDerivAt2 (v : E2 → ℝ) (θ : ℝ) : ℝ :=
  Real.cos θ * partialDeriv 0 v (e2Polar 2 θ) + Real.sin θ * partialDeriv 1 v (e2Polar 2 θ)

/-- 2D Green's first identity on `Ω = annulus 2 1 2` for globally smooth `v, φ` with `v = 0` near `Γ₀`. -/
private lemma green_first_identity {v φ : E2 → ℝ}
    (hv : IsSmoothZeroNearInner 1 v) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∫ x in Ω, (partialDeriv 0 v x * partialDeriv 0 φ x +
        partialDeriv 1 v x * partialDeriv 1 φ x + lap2 v x * φ x) =
      2 * ∫ θ in (-Real.pi)..Real.pi, radialDerivAt2 v θ * φ (e2Polar 2 θ) := by
  have hv0_smooth : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv 0 v) := contDiff_partialDeriv hv.1
  have hv1_smooth : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv 1 v) := contDiff_partialDeriv hv.1
  have hφ0_smooth : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv 0 φ) := contDiff_partialDeriv hφ
  have hφ1_smooth : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv 1 φ) := contDiff_partialDeriv hφ
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hv0_diff : Differentiable ℝ (partialDeriv 0 v) := hv0_smooth.differentiable (by simp)
  have hv1_diff : Differentiable ℝ (partialDeriv 1 v) := hv1_smooth.differentiable (by simp)
  have hv00_cont : Continuous (partialDeriv 0 (partialDeriv 0 v)) :=
    (contDiff_partialDeriv hv0_smooth).continuous
  have hv11_cont : Continuous (partialDeriv 1 (partialDeriv 1 v)) :=
    (contDiff_partialDeriv hv1_smooth).continuous
  have hv01_cont : Continuous (partialDeriv 1 (partialDeriv 0 v)) :=
    (contDiff_partialDeriv hv0_smooth).continuous
  have hv10_cont : Continuous (partialDeriv 0 (partialDeriv 1 v)) :=
    (contDiff_partialDeriv hv1_smooth).continuous
  have h_integrand_cont : Continuous (fun x => partialDeriv 0 v x * partialDeriv 0 φ x +
      partialDeriv 1 v x * partialDeriv 1 φ x + lap2 v x * φ x) :=
    ((hv0_smooth.continuous.mul hφ0_smooth.continuous).add
      (hv1_smooth.continuous.mul hφ1_smooth.continuous)).add
      ((hv00_cont.add hv11_cont).mul hφ.continuous)
  rw [integral_annulus_polar_of_continuous h_integrand_cont]
  -- Define polar flux terms
  set Ur : ℝ → ℝ → ℝ := fun r θ =>
    Real.cos θ * partialDeriv 0 v (e2Polar r θ) + Real.sin θ * partialDeriv 1 v (e2Polar r θ)
  set Uθ : ℝ → ℝ → ℝ := fun r θ =>
    -r * Real.sin θ * partialDeriv 0 v (e2Polar r θ) + r * Real.cos θ * partialDeriv 1 v (e2Polar r θ)
  set A : ℝ → ℝ → ℝ := fun r θ =>
    (Ur r θ + r * (Real.cos θ * (Real.cos θ * partialDeriv 0 (partialDeriv 0 v) (e2Polar r θ) +
      Real.sin θ * partialDeriv 1 (partialDeriv 0 v) (e2Polar r θ)) +
      Real.sin θ * (Real.cos θ * partialDeriv 0 (partialDeriv 1 v) (e2Polar r θ) +
      Real.sin θ * partialDeriv 1 (partialDeriv 1 v) (e2Polar r θ)))) * φ (e2Polar r θ) +
    (r * Ur r θ) * (Real.cos θ * partialDeriv 0 φ (e2Polar r θ) +
      Real.sin θ * partialDeriv 1 φ (e2Polar r θ))
  set B : ℝ → ℝ → ℝ := fun r θ =>
    ((-r * Real.cos θ * partialDeriv 0 v (e2Polar r θ) +
      (-r * Real.sin θ) * (-r * Real.sin θ * partialDeriv 0 (partialDeriv 0 v) (e2Polar r θ) +
        r * Real.cos θ * partialDeriv 1 (partialDeriv 0 v) (e2Polar r θ))) +
     (-r * Real.sin θ * partialDeriv 1 v (e2Polar r θ) +
      (r * Real.cos θ) * (-r * Real.sin θ * partialDeriv 0 (partialDeriv 1 v) (e2Polar r θ) +
        r * Real.cos θ * partialDeriv 1 (partialDeriv 1 v) (e2Polar r θ)))) * φ (e2Polar r θ) +
    Uθ r θ * (-r * Real.sin θ * partialDeriv 0 φ (e2Polar r θ) +
      r * Real.cos θ * partialDeriv 1 φ (e2Polar r θ))
  have hA_deriv : ∀ r θ : ℝ, HasDerivAt (fun t => t * Ur t θ * φ (e2Polar t θ)) (A r θ) r := by
    intro r θ
    have hUr : HasDerivAt (fun t => Ur t θ)
        (Real.cos θ * (Real.cos θ * partialDeriv 0 (partialDeriv 0 v) (e2Polar r θ) +
          Real.sin θ * partialDeriv 1 (partialDeriv 0 v) (e2Polar r θ)) +
         Real.sin θ * (Real.cos θ * partialDeriv 0 (partialDeriv 1 v) (e2Polar r θ) +
          Real.sin θ * partialDeriv 1 (partialDeriv 1 v) (e2Polar r θ))) r :=
      ((hasDerivAt_comp_e2Polar_r hv0_diff r θ).const_mul (Real.cos θ)).add
        ((hasDerivAt_comp_e2Polar_r hv1_diff r θ).const_mul (Real.sin θ))
    have hrUr : HasDerivAt (fun t => t * Ur t θ)
        (1 * Ur r θ + r * (Real.cos θ * (Real.cos θ * partialDeriv 0 (partialDeriv 0 v) (e2Polar r θ) +
          Real.sin θ * partialDeriv 1 (partialDeriv 0 v) (e2Polar r θ)) +
         Real.sin θ * (Real.cos θ * partialDeriv 0 (partialDeriv 1 v) (e2Polar r θ) +
          Real.sin θ * partialDeriv 1 (partialDeriv 1 v) (e2Polar r θ)))) r :=
      (hasDerivAt_id r).mul hUr
    exact (hrUr.mul (hasDerivAt_comp_e2Polar_r hφ_diff r θ)).congr_deriv (by simp only [A]; ring)
  have hB_deriv : ∀ r θ : ℝ, HasDerivAt (fun t => Uθ r t * φ (e2Polar r t)) (B r θ) θ := by
    intro r θ
    have h1 : HasDerivAt (fun t => -r * Real.sin t) (-r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (-r)
    have h2 : HasDerivAt (fun t => r * Real.cos t) (-r * Real.sin θ) θ := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
    have hUθ : HasDerivAt (fun t => Uθ r t)
        ((-r * Real.cos θ * partialDeriv 0 v (e2Polar r θ) +
          (-r * Real.sin θ) * (-r * Real.sin θ * partialDeriv 0 (partialDeriv 0 v) (e2Polar r θ) +
            r * Real.cos θ * partialDeriv 1 (partialDeriv 0 v) (e2Polar r θ))) +
         (-r * Real.sin θ * partialDeriv 1 v (e2Polar r θ) +
          (r * Real.cos θ) * (-r * Real.sin θ * partialDeriv 0 (partialDeriv 1 v) (e2Polar r θ) +
            r * Real.cos θ * partialDeriv 1 (partialDeriv 1 v) (e2Polar r θ)))) θ :=
      (h1.mul (hasDerivAt_comp_e2Polar_theta hv0_diff r θ)).add
        (h2.mul (hasDerivAt_comp_e2Polar_theta hv1_diff r θ))
    exact (hUθ.mul (hasDerivAt_comp_e2Polar_theta hφ_diff r θ)).congr_deriv (by simp only [B])
  have halg : ∀ r θ : ℝ, r ≠ 0 →
      r * (partialDeriv 0 v (e2Polar r θ) * partialDeriv 0 φ (e2Polar r θ) +
        partialDeriv 1 v (e2Polar r θ) * partialDeriv 1 φ (e2Polar r θ) +
        lap2 v (e2Polar r θ) * φ (e2Polar r θ)) = A r θ + r⁻¹ * B r θ := by
    intro r θ hr
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    simp only [A, B, Ur, Uθ, lap2]
    field_simp [hr]
    linear_combination
      -(r * (partialDeriv 0 v (e2Polar r θ) * partialDeriv 0 φ (e2Polar r θ) +
        partialDeriv 1 v (e2Polar r θ) * partialDeriv 1 φ (e2Polar r θ) +
        (partialDeriv 0 (partialDeriv 0 v) (e2Polar r θ) +
          partialDeriv 1 (partialDeriv 1 v) (e2Polar r θ)) * φ (e2Polar r θ))) * hcs
  have hA_cont : Continuous (fun p : ℝ × ℝ => A p.1 p.2) := by
    have hp : Continuous (fun p : ℝ × ℝ => e2Polar p.1 p.2) := continuous_e2Polar
    have h0 : Continuous (fun p : ℝ × ℝ => partialDeriv 0 v (e2Polar p.1 p.2)) :=
      hv0_smooth.continuous.comp hp
    have h1 : Continuous (fun p : ℝ × ℝ => partialDeriv 1 v (e2Polar p.1 p.2)) :=
      hv1_smooth.continuous.comp hp
    have h00 : Continuous (fun p : ℝ × ℝ => partialDeriv 0 (partialDeriv 0 v) (e2Polar p.1 p.2)) :=
      hv00_cont.comp hp
    have h01 : Continuous (fun p : ℝ × ℝ => partialDeriv 1 (partialDeriv 0 v) (e2Polar p.1 p.2)) :=
      hv01_cont.comp hp
    have h10 : Continuous (fun p : ℝ × ℝ => partialDeriv 0 (partialDeriv 1 v) (e2Polar p.1 p.2)) :=
      hv10_cont.comp hp
    have h11 : Continuous (fun p : ℝ × ℝ => partialDeriv 1 (partialDeriv 1 v) (e2Polar p.1 p.2)) :=
      hv11_cont.comp hp
    have hφc : Continuous (fun p : ℝ × ℝ => φ (e2Polar p.1 p.2)) := hφ.continuous.comp hp
    have hφ0 : Continuous (fun p : ℝ × ℝ => partialDeriv 0 φ (e2Polar p.1 p.2)) :=
      hφ0_smooth.continuous.comp hp
    have hφ1 : Continuous (fun p : ℝ × ℝ => partialDeriv 1 φ (e2Polar p.1 p.2)) :=
      hφ1_smooth.continuous.comp hp
    have hcos : Continuous (fun p : ℝ × ℝ => Real.cos p.2) := Real.continuous_cos.comp continuous_snd
    have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.2) := Real.continuous_sin.comp continuous_snd
    have hUr : Continuous (fun p : ℝ × ℝ => Ur p.1 p.2) := (hcos.mul h0).add (hsin.mul h1)
    exact ((hUr.add (continuous_fst.mul
      ((hcos.mul ((hcos.mul h00).add (hsin.mul h01))).add
       (hsin.mul ((hcos.mul h10).add (hsin.mul h11)))))).mul hφc).add
      ((continuous_fst.mul hUr).mul ((hcos.mul hφ0).add (hsin.mul hφ1)))
  have hB_cont : Continuous (fun p : ℝ × ℝ => B p.1 p.2) := by
    have hp : Continuous (fun p : ℝ × ℝ => e2Polar p.1 p.2) := continuous_e2Polar
    have h0 : Continuous (fun p : ℝ × ℝ => partialDeriv 0 v (e2Polar p.1 p.2)) :=
      hv0_smooth.continuous.comp hp
    have h1 : Continuous (fun p : ℝ × ℝ => partialDeriv 1 v (e2Polar p.1 p.2)) :=
      hv1_smooth.continuous.comp hp
    have h00 : Continuous (fun p : ℝ × ℝ => partialDeriv 0 (partialDeriv 0 v) (e2Polar p.1 p.2)) :=
      hv00_cont.comp hp
    have h01 : Continuous (fun p : ℝ × ℝ => partialDeriv 1 (partialDeriv 0 v) (e2Polar p.1 p.2)) :=
      hv01_cont.comp hp
    have h10 : Continuous (fun p : ℝ × ℝ => partialDeriv 0 (partialDeriv 1 v) (e2Polar p.1 p.2)) :=
      hv10_cont.comp hp
    have h11 : Continuous (fun p : ℝ × ℝ => partialDeriv 1 (partialDeriv 1 v) (e2Polar p.1 p.2)) :=
      hv11_cont.comp hp
    have hφc : Continuous (fun p : ℝ × ℝ => φ (e2Polar p.1 p.2)) := hφ.continuous.comp hp
    have hφ0 : Continuous (fun p : ℝ × ℝ => partialDeriv 0 φ (e2Polar p.1 p.2)) :=
      hφ0_smooth.continuous.comp hp
    have hφ1 : Continuous (fun p : ℝ × ℝ => partialDeriv 1 φ (e2Polar p.1 p.2)) :=
      hφ1_smooth.continuous.comp hp
    have hcos : Continuous (fun p : ℝ × ℝ => Real.cos p.2) := Real.continuous_cos.comp continuous_snd
    have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.2) := Real.continuous_sin.comp continuous_snd
    have hmsin : Continuous (fun p : ℝ × ℝ => -p.1 * Real.sin p.2) :=
      continuous_fst.neg.mul hsin
    have hrcos : Continuous (fun p : ℝ × ℝ => p.1 * Real.cos p.2) :=
      continuous_fst.mul hcos
    have hUθ : Continuous (fun p : ℝ × ℝ => Uθ p.1 p.2) := (hmsin.mul h0).add (hrcos.mul h1)
    exact ((((continuous_fst.neg.mul hcos).mul h0).add (hmsin.mul ((hmsin.mul h00).add (hrcos.mul h01)))).add
      ((hmsin.mul h1).add (hrcos.mul ((hmsin.mul h10).add (hrcos.mul h11)))) |>.mul hφc).add
      (hUθ.mul ((hmsin.mul hφ0).add (hrcos.mul hφ1)))
  have hstep1 : ∫ r in (1 : ℝ)..2, ∫ θ in (-Real.pi)..Real.pi,
      r * (partialDeriv 0 v (e2Polar r θ) * partialDeriv 0 φ (e2Polar r θ) +
        partialDeriv 1 v (e2Polar r θ) * partialDeriv 1 φ (e2Polar r θ) +
        lap2 v (e2Polar r θ) * φ (e2Polar r θ)) =
      ∫ r in (1 : ℝ)..2, ∫ θ in (-Real.pi)..Real.pi, (A r θ + r⁻¹ * B r θ) := by
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    have hr0 : r ≠ 0 := by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
      linarith [hr.1]
    exact intervalIntegral.integral_congr (fun θ _ => halg r θ hr0)
  rw [hstep1]
  have hB_zero : ∀ r : ℝ, ∫ θ in (-Real.pi)..Real.pi, r⁻¹ * B r θ = 0 := by
    intro r
    rw [intervalIntegral.integral_const_mul]
    have hftc : ∫ θ in (-Real.pi)..Real.pi, B r θ =
        Uθ r Real.pi * φ (e2Polar r Real.pi) - Uθ r (-Real.pi) * φ (e2Polar r (-Real.pi)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hB_deriv r θ)
        ((hB_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    rw [hftc, e2Polar_neg_pi]
    have hUθ_eq : Uθ r (-Real.pi) = Uθ r Real.pi := by
      simp [Uθ, Real.sin_neg, Real.sin_pi, Real.cos_neg, e2Polar_neg_pi]
    rw [hUθ_eq, sub_self, mul_zero]
  have hstep2 : ∫ r in (1 : ℝ)..2, ∫ θ in (-Real.pi)..Real.pi, (A r θ + r⁻¹ * B r θ) =
      ∫ r in (1 : ℝ)..2, ∫ θ in (-Real.pi)..Real.pi, A r θ := by
    refine intervalIntegral.integral_congr (fun r _ => ?_)
    have hAi : IntervalIntegrable (fun θ => A r θ) volume (-Real.pi) Real.pi :=
      (hA_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hBi : IntervalIntegrable (fun θ => r⁻¹ * B r θ) volume (-Real.pi) Real.pi :=
      ((hB_cont.comp (continuous_const.prodMk continuous_id)).const_mul r⁻¹).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hAi hBi, hB_zero r, add_zero]
  rw [hstep2]
  have hswap : ∫ r in (1 : ℝ)..2, ∫ θ in (-Real.pi)..Real.pi, A r θ =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in (1 : ℝ)..2, A r θ := by
    have hle1 : (1 : ℝ) ≤ 2 := by norm_num
    have hle2 : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2]
    have hint : Integrable (Function.uncurry A)
        ((volume.restrict (Ioc (1 : ℝ) 2)).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hA_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact integral_integral_swap hint
  rw [hswap, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  have hftc : ∫ r in (1 : ℝ)..2, A r θ =
      2 * Ur 2 θ * φ (e2Polar 2 θ) - 1 * Ur 1 θ * φ (e2Polar 1 θ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hA_deriv r θ)
      ((hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  rw [hftc]
  obtain ⟨ε, hε, hzero⟩ := hv.2
  have hev_v : v =ᶠ[𝓝 (e2Polar 1 θ)] 0 := by
    have hopen : IsOpen {x : E2 | ‖x‖ < 1 + ε} := isOpen_lt continuous_norm continuous_const
    have hmem : e2Polar 1 θ ∈ {x : E2 | ‖x‖ < 1 + ε} := by
      simp [norm_e2Polar, hε]
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact hzero y hy
  have h0 : partialDeriv 0 v (e2Polar 1 θ) = 0 := by
    rw [partialDeriv_congr_nhds hev_v]; exact partialDeriv_zero
  have h1 : partialDeriv 1 v (e2Polar 1 θ) = 0 := by
    rw [partialDeriv_congr_nhds hev_v]; exact partialDeriv_zero
  have hUr1 : Ur 1 θ = 0 := by simp [Ur, h0, h1]
  rw [hUr1]
  simp [radialDerivAt2, Ur, mul_assoc]

/-! ### Section 3: Explicit Closed-Form Counterexample `u` and Approximants `uApprox δ` -/

private noncomputable def η (r : ℝ) : ℝ := Real.smoothTransition (3 * r - 4)

private noncomputable def ηRad (x : E2) : ℝ := η ‖x‖

private lemma η_zero_of_le {r : ℝ} (hr : r ≤ 4 / 3) : η r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma η_one_of_ge {r : ℝ} (hr : 5 / 3 ≤ r) : η r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma η_nonneg (r : ℝ) : 0 ≤ η r := Real.smoothTransition.nonneg _
private lemma η_le_one (r : ℝ) : η r ≤ 1 := Real.smoothTransition.le_one _

private lemma contDiff_η : ContDiff ℝ (⊤ : ℕ∞) η :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma contDiff_ηRad : ContDiff ℝ (⊤ : ℕ∞) ηRad := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 4 / 3
  · have hev : ηRad =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact η_zero_of_le hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx; linarith
    exact contDiff_η.contDiffAt.comp x (contDiffAt_id.norm ℝ hne)

private noncomputable def ζ (δ r : ℝ) : ℝ :=
  1 - Real.smoothTransition ((r - (2 + δ / 4)) / (δ / 4))

private noncomputable def ζRad (δ : ℝ) (x : E2) : ℝ := ζ δ ‖x‖

private lemma ζ_one_of_le {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ 2 + δ / 4) : ζ δ r = 1 := by
  unfold ζ
  have hle : (r - (2 + δ / 4)) / (δ / 4) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

private lemma ζ_zero_of_ge {δ r : ℝ} (hδ : 0 < δ) (hr : 2 + δ / 2 ≤ r) : ζ δ r = 0 := by
  unfold ζ
  have hge : 1 ≤ (r - (2 + δ / 4)) / (δ / 4) := by
    rw [one_le_div (by linarith)]
    linarith
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

private lemma contDiff_ζ {δ : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (ζ δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (δ / 4)))

private lemma contDiff_ζRad {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (ζRad δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 2 + δ / 4
  · have hev : ζRad δ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact ζ_one_of_le hδ hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx; linarith
    exact contDiff_ζ.contDiffAt.comp x (contDiffAt_id.norm ℝ hne)

/-- Shifted holomorphic building blocks `F δ z = (2 + δ - z) log(2 + δ - z)`. -/
private noncomputable def cShift (δ : ℝ) : ℂ := ((2 + δ : ℝ) : ℂ)

private noncomputable def F (δ : ℝ) (z : ℂ) : ℂ :=
  (cShift δ - z) * Complex.log (cShift δ - z)

private noncomputable def F' (δ : ℝ) (z : ℂ) : ℂ :=
  -Complex.log (cShift δ - z) - 1

private noncomputable def F'' (δ : ℝ) (z : ℂ) : ℂ :=
  (cShift δ - z)⁻¹

private lemma cShift_sub_mem_slitPlane {δ : ℝ} {z : ℂ} (hz : ‖z‖ < 2 + δ) :
    cShift δ - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  change 0 < ((2 + δ : ℝ) : ℂ).re - z.re
  rw [Complex.ofReal_re]
  linarith

private lemma hasDerivAt_F {δ : ℝ} {z : ℂ} (hz : ‖z‖ < 2 + δ) :
    HasDerivAt (F δ) (F' δ z) z := by
  have hslit := cShift_sub_mem_slitPlane hz
  have hne : cShift δ - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hsub : HasDerivAt (fun w : ℂ => cShift δ - w) (-1 : ℂ) z :=
    ((hasDerivAt_const z (cShift δ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (cShift δ - w)) ((cShift δ - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hslit).comp z hsub
  exact (hsub.mul hlog).congr_deriv (by unfold F'; field_simp [hne]; ring)

private lemma hasDerivAt_F' {δ : ℝ} {z : ℂ} (hz : ‖z‖ < 2 + δ) :
    HasDerivAt (F' δ) (F'' δ z) z := by
  have hslit := cShift_sub_mem_slitPlane hz
  have hsub : HasDerivAt (fun w : ℂ => cShift δ - w) (-1 : ℂ) z :=
    ((hasDerivAt_const z (cShift δ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (cShift δ - w)) ((cShift δ - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hslit).comp z hsub
  exact ((hlog.neg).sub (hasDerivAt_const z (1 : ℂ))).congr_deriv (by unfold F''; ring)

private lemma contDiffAt_F {δ : ℝ} {z : ℂ} (hz : ‖z‖ < 2 + δ) :
    ContDiffAt ℂ (⊤ : ℕ∞) (F δ) z := by
  have hslit := cShift_sub_mem_slitPlane hz
  have hsub : ContDiffAt ℂ (⊤ : ℕ∞) (fun w : ℂ => cShift δ - w) z :=
    contDiffAt_const.sub contDiffAt_id
  exact hsub.mul ((Complex.contDiffAt_log hslit).comp z hsub)

private lemma hasFDerivAt_re_holo {G : ℂ → ℂ} {w : ℂ} {x : E2}
    (hG : HasDerivAt G w (e2ToC x)) :
    HasFDerivAt (fun y : E2 => (G (e2ToC y)).re)
      (Complex.reCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).restrictScalars ℝ).comp
        e2ToC.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
  Complex.reCLM.hasFDerivAt.comp x ((hG.hasFDerivAt.restrictScalars ℝ).comp x e2ToC.hasFDerivAt)

private lemma hasFDerivAt_im_holo {G : ℂ → ℂ} {w : ℂ} {x : E2}
    (hG : HasDerivAt G w (e2ToC x)) :
    HasFDerivAt (fun y : E2 => (G (e2ToC y)).im)
      (Complex.imCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).restrictScalars ℝ).comp
        e2ToC.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
  Complex.imCLM.hasFDerivAt.comp x ((hG.hasFDerivAt.restrictScalars ℝ).comp x e2ToC.hasFDerivAt)

private lemma partialDeriv_re_holo {G : ℂ → ℂ} {w : ℂ} {x : E2}
    (hG : HasDerivAt G w (e2ToC x)) :
    partialDeriv 0 (fun y => (G (e2ToC y)).re) x = w.re ∧
    partialDeriv 1 (fun y => (G (e2ToC y)).re) x = -w.im := by
  have hf := (hasFDerivAt_re_holo hG).fderiv
  constructor
  · simp [partialDeriv, hf, e2ToC_single_zero, Complex.reCLM_apply]
  · simp [partialDeriv, hf, e2ToC_single_one, Complex.reCLM_apply]

private lemma partialDeriv_neg_im_holo {G : ℂ → ℂ} {w : ℂ} {x : E2}
    (hG : HasDerivAt G w (e2ToC x)) :
    partialDeriv 1 (fun y => -(G (e2ToC y)).im) x = -w.re := by
  have hf := (hasFDerivAt_im_holo hG).fderiv
  unfold partialDeriv
  rw [fderiv_fun_neg, neg_apply, hf]
  simp [e2ToC_single_one, Complex.imCLM_apply]

/-- Harmonic building block `h δ x = Re(F δ (e2ToC x))`. -/
private noncomputable def h (δ : ℝ) (x : E2) : ℝ := (F δ (e2ToC x)).re

private lemma contDiffAt_h {δ : ℝ} {x : E2} (hx : ‖x‖ < 2 + δ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (h δ) x := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (F δ) (e2ToC x) :=
    (contDiffAt_F (by rwa [e2ToC.norm_map])).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp x (h1.comp x e2ToC.toContinuousLinearEquiv.contDiff.contDiffAt)

private lemma partialDeriv_h_zero {δ : ℝ} {x : E2} (hx : ‖x‖ < 2 + δ) :
    partialDeriv 0 (h δ) x = (F' δ (e2ToC x)).re :=
  (partialDeriv_re_holo (hasDerivAt_F (by rwa [e2ToC.norm_map]))).1

private lemma partialDeriv_h_one {δ : ℝ} {x : E2} (hx : ‖x‖ < 2 + δ) :
    partialDeriv 1 (h δ) x = -(F' δ (e2ToC x)).im :=
  (partialDeriv_re_holo (hasDerivAt_F (by rwa [e2ToC.norm_map]))).2

private lemma partialDeriv_h_00 {δ : ℝ} {x : E2} (hx : ‖x‖ < 2 + δ) :
    partialDeriv 0 (partialDeriv 0 (h δ)) x = (F'' δ (e2ToC x)).re := by
  have hev : partialDeriv 0 (h δ) =ᶠ[𝓝 x] fun y => (F' δ (e2ToC y)).re := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact partialDeriv_h_zero hy
  rw [partialDeriv_congr_nhds hev]
  exact (partialDeriv_re_holo (hasDerivAt_F' (by rwa [e2ToC.norm_map]))).1

private lemma partialDeriv_h_11 {δ : ℝ} {x : E2} (hx : ‖x‖ < 2 + δ) :
    partialDeriv 1 (partialDeriv 1 (h δ)) x = -(F'' δ (e2ToC x)).re := by
  have hev : partialDeriv 1 (h δ) =ᶠ[𝓝 x] fun y => -(F' δ (e2ToC y)).im := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact partialDeriv_h_one hy
  rw [partialDeriv_congr_nhds hev]
  exact partialDeriv_neg_im_holo (hasDerivAt_F' (by rwa [e2ToC.norm_map]))

private lemma lap2_h_eq_zero {δ : ℝ} {x : E2} (hx : ‖x‖ < 2 + δ) :
    lap2 (h δ) x = 0 := by
  unfold lap2
  rw [partialDeriv_h_00 hx, partialDeriv_h_11 hx, add_neg_cancel]

/-- The counterexample `u(x) = η(‖x‖) * Re((2 - z) log(2 - z))` and its smooth approximants. -/
private noncomputable def u (x : E2) : ℝ := ηRad x * h 0 x

private noncomputable def uApprox (δ : ℝ) (x : E2) : ℝ :=
  if ‖x‖ < 2 + δ / 2 then ζRad δ x * ηRad x * h δ x else 0

private noncomputable def gradU (i : Fin 2) (x : E2) : ℝ := partialDeriv i u x

private noncomputable def lapU (x : E2) : ℝ := lap2 u x

private noncomputable def fData (x : E2) : ℝ := -lapU x + u x

private noncomputable def traceU (ω : Metric.sphere (0 : E2) 1) : ℝ :=
  h 0 ((2 : ℝ) • (ω : E2))

private noncomputable def gData (ω : Metric.sphere (0 : E2) 1) : ℝ :=
  traceU ω + (F' 0 (e2ToC ((2 : ℝ) • (ω : E2))) * e2ToC (ω : E2)).re

private lemma uApprox_eq_of_lt {δ : ℝ} (hδ : 0 < δ) {x : E2} :
    uApprox δ x = ζRad δ x * ηRad x * h δ x := by
  unfold uApprox
  split_ifs with hlt
  · rfl
  · push Not at hlt
    rw [ζRad, ζ_zero_of_ge hδ hlt, zero_mul, zero_mul]

private lemma uApprox_eq_η_mul_h_of_le {δ : ℝ} (hδ : 0 < δ) {x : E2} (hx : ‖x‖ ≤ 2 + δ / 4) :
    uApprox δ x = ηRad x * h δ x := by
  rw [uApprox_eq_of_lt hδ, ζRad, ζ_one_of_le hδ hx, one_mul]

private lemma uApprox_ev_eq_η_mul_h {δ : ℝ} (hδ : 0 < δ) {x : E2} (hx : ‖x‖ < 2 + δ / 4) :
    uApprox δ =ᶠ[𝓝 x] fun y => ηRad y * h δ y := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact uApprox_eq_η_mul_h_of_le hδ hy.le

private lemma isSmoothZeroNearInner_uApprox {δ : ℝ} (hδ : 0 < δ) :
    IsSmoothZeroNearInner 1 (uApprox δ) := by
  refine ⟨?_, 1 / 3, by norm_num, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < 2 + δ
    · have hev : uApprox δ =ᶠ[𝓝 x] fun y => ζRad δ y * ηRad y * h δ y :=
        Eventually.of_forall (fun _ => uApprox_eq_of_lt hδ)
      exact (((contDiff_ζRad hδ).contDiffAt.mul contDiff_ηRad.contDiffAt).mul
        (contDiffAt_h hx)).congr_of_eventuallyEq hev
    · have hgt : 2 + δ / 2 < ‖x‖ := by linarith
      have hev : uApprox δ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        unfold uApprox
        rw [if_neg (not_lt.mpr hy.le)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro x hx
    have h43 : ‖x‖ ≤ 4 / 3 := by linarith
    rw [uApprox_eq_η_mul_h_of_le hδ (by linarith), ηRad, η_zero_of_le h43, zero_mul]

private lemma contDiffAt_u {x : E2} (hx : ‖x‖ < 2) : ContDiffAt ℝ (⊤ : ℕ∞) u x :=
  contDiff_ηRad.contDiffAt.mul (contDiffAt_h (by simpa using hx))

private lemma contDiffAt_gradU {i : Fin 2} {x : E2} (hx : ‖x‖ < 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gradU i) x := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ u) x :=
    (contDiffAt_u hx).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x h1

private lemma contDiffAt_lapU {x : E2} (hx : ‖x‖ < 2) : ContDiffAt ℝ (⊤ : ℕ∞) lapU x := by
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (partialDeriv 0 (partialDeriv 0 u)) x := by
    have h1 := (contDiffAt_gradU (i := 0) hx).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).contDiff.contDiffAt.comp x h1
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (partialDeriv 1 (partialDeriv 1 u)) x := by
    have h2 := (contDiffAt_gradU (i := 1) hx).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).contDiff.contDiffAt.comp x h2
  exact h0.add h1

/-- Explicit product-rule formula for `partialDeriv i (ηRad * h δ)` and `lap2 (ηRad * h δ)`. -/
private lemma partialDeriv_η_mul_h {δ : ℝ} {i : Fin 2} {x : E2} (hx : ‖x‖ < 2 + δ) :
    partialDeriv i (fun y => ηRad y * h δ y) x =
      partialDeriv i ηRad x * h δ x + ηRad x * partialDeriv i (h δ) x :=
  partialDeriv_mul (contDiff_ηRad.differentiable (by simp) x)
    ((contDiffAt_h hx).differentiableAt (by simp))

private lemma lap2_η_mul_h {δ : ℝ} {x : E2} (hx : ‖x‖ < 2 + δ) :
    lap2 (fun y => ηRad y * h δ y) x =
      lap2 ηRad x * h δ x +
      2 * (partialDeriv 0 ηRad x * partialDeriv 0 (h δ) x +
           partialDeriv 1 ηRad x * partialDeriv 1 (h δ) x) := by
  have hterm : ∀ i : Fin 2,
      partialDeriv i (partialDeriv i (fun y => ηRad y * h δ y)) x =
        partialDeriv i (partialDeriv i ηRad) x * h δ x +
        2 * (partialDeriv i ηRad x * partialDeriv i (h δ) x) +
        ηRad x * partialDeriv i (partialDeriv i (h δ)) x := by
    intro i
    have hev : partialDeriv i (fun y => ηRad y * h δ y) =ᶠ[𝓝 x]
        fun y => partialDeriv i ηRad y * h δ y + ηRad y * partialDeriv i (h δ) y := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact partialDeriv_η_mul_h hy
    rw [partialDeriv_congr_nhds hev]
    have hdη : DifferentiableAt ℝ ηRad x := contDiff_ηRad.differentiable (by simp) x
    have hdpη : DifferentiableAt ℝ (partialDeriv i ηRad) x :=
      (contDiff_partialDeriv contDiff_ηRad).differentiable (by simp) x
    have hdh : DifferentiableAt ℝ (h δ) x := (contDiffAt_h hx).differentiableAt (by simp)
    have hdph : DifferentiableAt ℝ (partialDeriv i (h δ)) x := by
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (partialDeriv i (h δ)) x := by
        have hf := (contDiffAt_h hx).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x hf
      exact h1.differentiableAt (by simp)
    have hadd_fd := (hdpη.fun_mul hdh).hasFDerivAt.fun_add (hdη.fun_mul hdph).hasFDerivAt
    have hadd : partialDeriv i (fun y => partialDeriv i ηRad y * h δ y + ηRad y * partialDeriv i (h δ) y) x =
        partialDeriv i (fun y => partialDeriv i ηRad y * h δ y) x +
        partialDeriv i (fun y => ηRad y * partialDeriv i (h δ) y) x :=
      congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hadd_fd.fderiv
    rw [hadd, partialDeriv_mul hdpη hdh, partialDeriv_mul hdη hdph]
    ring
  unfold lap2
  rw [hterm 0, hterm 1]
  have hharm : partialDeriv 0 (partialDeriv 0 (h δ)) x + partialDeriv 1 (partialDeriv 1 (h δ)) x = 0 :=
    lap2_h_eq_zero hx
  linear_combination ηRad x * hharm

private lemma lap2_η_mul_h_zero_outside {δ : ℝ} {x : E2} (hx : ‖x‖ < 2 + δ)
    (hout : ‖x‖ < 4 / 3 ∨ 5 / 3 < ‖x‖) :
    lap2 (fun y => ηRad y * h δ y) x = 0 := by
  have hη_const : ∀ i : Fin 2, partialDeriv i ηRad x = 0 ∧ partialDeriv i (partialDeriv i ηRad) x = 0 := by
    intro i
    rcases hout with hlt | hgt
    · have hev : ηRad =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
        exact η_zero_of_le hy.le
      have hevp : partialDeriv i ηRad =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
        have hy_ev : ηRad =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
          exact η_zero_of_le hz.le
        rw [partialDeriv_congr_nhds hy_ev]; exact partialDeriv_const
      exact ⟨by rw [partialDeriv_congr_nhds hev]; exact partialDeriv_const,
             by rw [partialDeriv_congr_nhds hevp]; exact partialDeriv_const⟩
    · have hev : ηRad =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        exact η_one_of_ge hy.le
      have hevp : partialDeriv i ηRad =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        have hy_ev : ηRad =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
          exact η_one_of_ge hz.le
        rw [partialDeriv_congr_nhds hy_ev]; exact partialDeriv_const
      exact ⟨by rw [partialDeriv_congr_nhds hev]; exact partialDeriv_const,
             by rw [partialDeriv_congr_nhds hevp]; exact partialDeriv_const⟩
  rw [lap2_η_mul_h hx, lap2, (hη_const 0).1, (hη_const 0).2, (hη_const 1).1, (hη_const 1).2]
  ring

private lemma radialDerivAt2_uApprox {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    radialDerivAt2 (uApprox δ) θ =
      (F' δ (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re := by
  have hnorm2 : ‖e2Polar 2 θ‖ = 2 := by rw [norm_e2Polar, abs_of_pos (by norm_num)]
  have hev1 : uApprox δ =ᶠ[𝓝 (e2Polar 2 θ)] fun y => ηRad y * h δ y :=
    uApprox_ev_eq_η_mul_h hδ (by linarith)
  have hev2 : (fun y => ηRad y * h δ y) =ᶠ[𝓝 (e2Polar 2 θ)] h δ := by
    have hgt : (5 / 3 : ℝ) < ‖e2Polar 2 θ‖ := by linarith
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
    rw [ηRad, η_one_of_ge hy.le, one_mul]
  have hev : uApprox δ =ᶠ[𝓝 (e2Polar 2 θ)] h δ := hev1.trans hev2
  have hlt : ‖e2Polar 2 θ‖ < 2 + δ := by linarith
  unfold radialDerivAt2
  rw [partialDeriv_congr_nhds hev, partialDeriv_congr_nhds hev,
    partialDeriv_h_zero hlt, partialDeriv_h_one hlt]
  rw [smul_unitCircle, unitCircle_val, e2ToC_e2Polar 1 θ]
  simp only [Complex.ofReal_one, one_mul, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-! ### Section 4: Uniform Domination Bounds, Integrability, and Weak Solution Verification -/

private lemma norm_sub_le_norm_cShift_sub {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖(2 : ℂ) - z‖ ≤ ‖cShift δ - z‖ := by
  have hre : 0 ≤ 2 - z.re := by
    have := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [cShift, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  nlinarith

private lemma norm_cShift_sub_le_five {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖cShift δ - z‖ ≤ 5 := by
  calc ‖cShift δ - z‖ ≤ ‖cShift δ‖ + ‖z‖ := norm_sub_le _ _
    _ = |2 + δ| + ‖z‖ := by simp only [cShift, Complex.norm_real, Real.norm_eq_abs]
    _ = (2 + δ) + ‖z‖ := by rw [abs_of_nonneg (by linarith)]
    _ ≤ 5 := by linarith

private lemma abs_real_log_le_rpow {s : ℝ} (hs0 : 0 < s) (hs5 : s ≤ 5) :
    |Real.log s| ≤ 4 * s ^ (-(1 / 4 : ℝ)) + Real.log 5 := by
  have hrp_nn : 0 ≤ s ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hs0.le _
  have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  by_cases h1 : 1 ≤ s
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hle : Real.log s ≤ Real.log 5 := Real.log_le_log hs0 hs5
    linarith
  · push Not at h1
    rw [abs_of_nonpos (Real.log_nonpos hs0.le h1.le)]
    have hpos : 0 < s ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hs0 _
    have hlog_eq : -Real.log s = 4 * Real.log (s ^ (-(1 / 4 : ℝ))) := by
      rw [Real.log_rpow hs0]; ring
    have hlog_le : Real.log (s ^ (-(1 / 4 : ℝ))) ≤ s ^ (-(1 / 4 : ℝ)) :=
      (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    linarith

private lemma norm_complex_log_le {w : ℂ} (hw0 : w ≠ 0) (hw5 : ‖w‖ ≤ 5) :
    ‖Complex.log w‖ ≤ 4 * ‖w‖ ^ (-(1 / 4 : ℝ)) + Real.log 5 + Real.pi := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hle1 : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
    have hsum : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
    rw [hsum]
    calc ‖(Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I‖
        ≤ ‖(Real.log ‖w‖ : ℂ)‖ + ‖(Complex.arg w : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.log ‖w‖| + |Complex.arg w| := by
          simp [Complex.norm_real, Complex.norm_I]
      _ ≤ |Real.log ‖w‖| + Real.pi := by gcongr; exact Complex.abs_arg_le_pi w
  linarith [abs_real_log_le_rpow hnorm_pos hw5]

private lemma norm_F_le_const {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖F δ z‖ ≤ 20 + 5 * (Real.log 5 + Real.pi) := by
  set w := cShift δ - z
  by_cases hw : w = 0
  · simp only [F, w] at *
    rw [hw, zero_mul, norm_zero]
    have : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    linarith [Real.pi_pos]
  · have hw5 : ‖w‖ ≤ 5 := norm_cShift_sub_le_five hδ0 hδ1 hz
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 := norm_complex_log_le hw hw5
    have hrp : ‖w‖ * ‖w‖ ^ (-(1 / 4 : ℝ)) ≤ 5 := by
      have hmul : ‖w‖ * ‖w‖ ^ (-(1 / 4 : ℝ)) = ‖w‖ ^ ((3 / 4 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one ‖w‖]
        rw [← Real.rpow_add hpos]
        norm_num
      rw [hmul]
      calc ‖w‖ ^ (3 / 4 : ℝ) ≤ (5 : ℝ) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow hpos.le hw5 (by norm_num)
        _ ≤ (5 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 5 := Real.rpow_one 5
    have hlogpi : 0 ≤ Real.log 5 + Real.pi := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5), Real.pi_pos]
    calc ‖F δ z‖ = ‖w‖ * ‖Complex.log w‖ := norm_mul _ _
      _ ≤ ‖w‖ * (4 * ‖w‖ ^ (-(1 / 4 : ℝ)) + Real.log 5 + Real.pi) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = 4 * (‖w‖ * ‖w‖ ^ (-(1 / 4 : ℝ))) + ‖w‖ * (Real.log 5 + Real.pi) := by ring
      _ ≤ 4 * 5 + 5 * (Real.log 5 + Real.pi) := by
          nlinarith
      _ = 20 + 5 * (Real.log 5 + Real.pi) := by ring

private noncomputable def CF : ℝ := 20 + 5 * (Real.log 5 + Real.pi)
private noncomputable def CL : ℝ := Real.log 5 + Real.pi + 1

private lemma norm_F'_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 2) (hne : z ≠ 2) :
    ‖F' δ z‖ ≤ 4 * ‖(2 : ℂ) - z‖ ^ (-(1 / 4 : ℝ)) + CL := by
  have h2z_pos : 0 < ‖(2 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hmono : ‖(2 : ℂ) - z‖ ≤ ‖cShift δ - z‖ := norm_sub_le_norm_cShift_sub hδ0 hz
  have hw0 : cShift δ - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h2z_pos hmono)
  have hw5 : ‖cShift δ - z‖ ≤ 5 := norm_cShift_sub_le_five hδ0 hδ1 hz
  have hlog := norm_complex_log_le hw0 hw5
  have hrpow : ‖cShift δ - z‖ ^ (-(1 / 4 : ℝ)) ≤ ‖(2 : ℂ) - z‖ ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h2z_pos hmono (by norm_num)
  calc ‖F' δ z‖ = ‖-Complex.log (cShift δ - z) - 1‖ := rfl
    _ ≤ ‖-Complex.log (cShift δ - z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖Complex.log (cShift δ - z)‖ + 1 := by simp
    _ ≤ 4 * ‖(2 : ℂ) - z‖ ^ (-(1 / 4 : ℝ)) + CL := by
        unfold CL; linarith

private lemma norm_F'_sq_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 2) (hne : z ≠ 2) :
    ‖F' δ z‖ ^ 2 ≤ 32 * ‖(2 : ℂ) - z‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2 := by
  have h1 := norm_F'_le hδ0 hδ1 hz hne
  have h2z_nn : 0 ≤ ‖(2 : ℂ) - z‖ := norm_nonneg _
  have hsq : (‖(2 : ℂ) - z‖ ^ (-(1 / 4 : ℝ))) ^ 2 = ‖(2 : ℂ) - z‖ ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2z_nn]
    norm_num
  have hle : ‖F' δ z‖ ^ 2 ≤ (4 * ‖(2 : ℂ) - z‖ ^ (-(1 / 4 : ℝ)) + CL) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b; nlinarith [sq_nonneg (a - b)]
  calc ‖F' δ z‖ ^ 2 ≤ 2 * (4 * ‖(2 : ℂ) - z‖ ^ (-(1 / 4 : ℝ))) ^ 2 + 2 * CL ^ 2 :=
        hle.trans (hab _ _)
    _ = 32 * (‖(2 : ℂ) - z‖ ^ (-(1 / 4 : ℝ))) ^ 2 + 2 * CL ^ 2 := by ring
    _ = 32 * ‖(2 : ℂ) - z‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2 := by rw [hsq]

/-- 2D integrability of `x ↦ ‖2 - e2ToC x‖ ^ (-1/2)` on `Ω`. -/
private lemma integrableOn_inv_sqrt_Ω :
    IntegrableOn (fun x : E2 => ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ))) Ω volume := by
  have hmeas : Measurable (fun x : E2 => ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ))) :=
    ((continuous_const.sub e2ToC.continuous).norm.measurable).pow_const _
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq_nn : ∀ x : E2, ‖‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ))‖ₑ =
      ENNReal.ofReal (‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ))) := by
    intro x
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [heq_nn]
  have hsub : Ω ⊆ (fun x : E2 => (2 : ℂ) - e2ToC x) ⁻¹' Metric.ball (0 : ℂ) 4 := by
    intro x hx
    rw [mem_preimage, Metric.mem_ball, dist_zero_right]
    calc ‖(2 : ℂ) - e2ToC x‖ ≤ ‖(2 : ℂ)‖ + ‖e2ToC x‖ := norm_sub_le _ _
      _ = 2 + ‖x‖ := by simp [e2ToC.norm_map]
      _ < 4 := by linarith [hx.2]
  have hle1 : ∫⁻ x in Ω, ENNReal.ofReal (‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ))) ≤
      ∫⁻ x in (fun x : E2 => (2 : ℂ) - e2ToC x) ⁻¹' Metric.ball (0 : ℂ) 4,
        ENNReal.ofReal (‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ))) :=
    lintegral_mono_set hsub
  refine lt_of_le_of_lt hle1 ?_
  let T : E2 ≃ᵐ ℂ := e2ToC.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.subLeft (2 : ℂ))
  have hT_mp : MeasurePreserving T volume volume :=
    (Measure.measurePreserving_sub_left volume (2 : ℂ)).comp measurePreserving_e2ToC
  have hcomp : ∫⁻ x in T ⁻¹' Metric.ball (0 : ℂ) 4, ENNReal.ofReal (‖T x‖ ^ (-(1 / 2 : ℝ))) =
      ∫⁻ w in Metric.ball (0 : ℂ) 4, ENNReal.ofReal (‖w‖ ^ (-(1 / 2 : ℝ))) := by
    rw [← lintegral_indicator (T.measurable measurableSet_ball),
      ← lintegral_indicator measurableSet_ball]
    have hind : (T ⁻¹' Metric.ball (0 : ℂ) 4).indicator (fun x => ENNReal.ofReal (‖T x‖ ^ (-(1 / 2 : ℝ)))) =
        fun x => (Metric.ball (0 : ℂ) 4).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(1 / 2 : ℝ)))) (T x) := by
      ext x; by_cases hx : T x ∈ Metric.ball (0 : ℂ) 4 <;> simp [hx]
    rw [hind]
    exact hT_mp.lintegral_comp_emb T.measurableEmbedding _
  change ∫⁻ x in T ⁻¹' Metric.ball (0 : ℂ) 4, ENNReal.ofReal (‖T x‖ ^ (-(1 / 2 : ℝ))) < ⊤
  rw [hcomp, ← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hbound : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) 4).indicator
        (fun w => ENNReal.ofReal (‖w‖ ^ (-(1 / 2 : ℝ)))) (Complex.polarCoord.symm p) ≤
        (Ioo (0 : ℝ) 4).indicator (fun _ => ENNReal.ofReal 2) p.1 *
        (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
    change ENNReal.ofReal p.1 * _ ≤ _
    by_cases h4 : p.1 < 4
    · have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 4 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp1]
        exact h4
      have hIoo : p.1 ∈ Ioo (0 : ℝ) 4 := ⟨hp1, h4⟩
      simp only [indicator_of_mem hmem, indicator_of_mem hIoo, indicator_of_mem hp2, mul_one]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1, ← ENNReal.ofReal_mul hp1.le]
      apply ENNReal.ofReal_le_ofReal
      have hmul : p.1 * p.1 ^ (-(1 / 2 : ℝ)) = p.1 ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one p.1]
        rw [← Real.rpow_add hp1]
        norm_num
      rw [hmul]
      calc p.1 ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hp1.le h4.le (by norm_num)
        _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
    · have hnot : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) 4 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp1]
        exact h4
      rw [indicator_of_notMem hnot, mul_zero]
      exact bot_le
  calc ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) 4).indicator
          (fun w => ENNReal.ofReal (‖w‖ ^ (-(1 / 2 : ℝ)))) (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target,
        (Ioo (0 : ℝ) 4).indicator (fun _ => ENNReal.ofReal 2) p.1 *
        (Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ≥0∞)) p.2 :=
      setLIntegral_mono' polarCoord.open_target.measurableSet hbound
    _ < ⊤ := by
      have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
      rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_mul (measurable_const.indicator measurableSet_Ioo).aemeasurable
          (measurable_const.indicator measurableSet_Ioo).aemeasurable]
      apply ENNReal.mul_lt_top
      · rw [lintegral_indicator measurableSet_Ioo, lintegral_const,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (fun r hr => hr.1)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])
      · rw [lintegral_indicator measurableSet_Ioo, lintegral_const, one_mul,
          Measure.restrict_apply_univ]
        simp [Real.volume_Ioo]

/-- 1D lower bound `‖2 - 2 e^{iθ}‖ ≥ (2 / π) |θ|` on `[-π, π]`. -/
private lemma norm_two_sub_circle_ge {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    (2 / Real.pi) * |θ| ≤ ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ := by
  rw [smul_unitCircle, e2ToC_e2Polar, Complex.ofReal_ofNat]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm_eq : ‖(2 : ℂ) - (2 : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)‖ =
      2 * Real.sqrt ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) := by
    have hfac : (2 : ℂ) - (2 : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) =
        (2 : ℂ) * (((1 - Real.cos θ : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hfac, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_def]
    congr 2
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hnorm_eq]
  by_cases habs : |θ| ≤ Real.pi / 2
  · have hsin : (2 / Real.pi) * |θ| ≤ |Real.sin θ| := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0] at habs ⊢
        exact (Real.mul_le_sin h0 habs).trans (le_abs_self _)
      · have h0' : 0 ≤ -θ := by linarith
        rw [abs_of_neg h0] at habs ⊢
        have h1 := Real.mul_le_sin h0' habs
        rw [Real.sin_neg] at h1
        exact h1.trans (by rw [← abs_neg]; exact le_abs_self _)
    have hsqrt : |Real.sin θ| ≤ Real.sqrt ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - Real.cos θ)])
    have h2 : (2 / Real.pi) * |θ| ≤ 2 * |Real.sin θ| := by
      have : 0 ≤ (2 / Real.pi) * |θ| := by positivity
      linarith
    linarith
  · push Not at habs
    have hcos : Real.cos θ ≤ 0 := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0] at habs
        exact Real.cos_nonpos_of_pi_div_two_le_of_le habs.le (by linarith [hθ.2, Real.pi_pos])
      · rw [abs_of_neg h0] at habs
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le habs.le (by linarith [hθ.1, Real.pi_pos])
    have hsqrt : 1 ≤ Real.sqrt ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin θ)])
    have hle : (2 / Real.pi) * |θ| ≤ 2 := by
      have h1 : |θ| ≤ Real.pi := abs_le.mpr hθ
      calc (2 / Real.pi) * |θ| ≤ (2 / Real.pi) * Real.pi := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 := by field_simp
    linarith

private lemma ae_ne_zero_Ioc : ∀ᵐ θ ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), θ ≠ 0 := by
  rw [ae_iff]
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) (bot_le)

/-- 1D integrability of `θ ↦ ‖2 - 2 e^{iθ}‖ ^ (-1/2)` on `Ioc (-π) π`. -/
private lemma integrableOn_inv_sqrt_circle :
    IntegrableOn (fun θ : ℝ => ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ)))
      (Ioc (-Real.pi) Real.pi) volume := by
  have hint_abs : IntegrableOn (fun θ : ℝ => |θ| ^ (-(1 / 2 : ℝ))) (Ioc (-Real.pi) Real.pi) volume := by
    have hpos : IntegrableOn (fun θ : ℝ => θ ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) Real.pi) volume := by
      have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp h1
    have hpos_abs : IntegrableOn (fun θ : ℝ => |θ| ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) Real.pi) volume :=
      hpos.congr_fun (fun θ hθ => by rw [abs_of_pos hθ.1]) measurableSet_Ioc
    have hneg_abs : IntegrableOn (fun θ : ℝ => |θ| ^ (-(1 / 2 : ℝ))) (Ioc (-Real.pi) 0) volume := by
      have h1 : IntegrableOn (fun θ : ℝ => |(-θ)| ^ (-(1 / 2 : ℝ))) (Ioo (-Real.pi) 0) volume := by
        have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding (s := Ioo (0 : ℝ) Real.pi)
          (f := fun θ : ℝ => |θ| ^ (-(1 / 2 : ℝ)))
        have hIoo : IntegrableOn (fun θ : ℝ => |θ| ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) Real.pi) volume := by
          rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact hpos_abs
        have hpre : (fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) Real.pi = Ioo (-Real.pi) 0 := by
          ext x; simp
        rw [hpre] at hcomp
        exact hcomp.mpr hIoo
      have h2 : IntegrableOn (fun θ : ℝ => |θ| ^ (-(1 / 2 : ℝ))) (Ioo (-Real.pi) 0) volume := by
        simpa using h1
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact h2
    have hunion : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) 0 ∪ Ioc 0 Real.pi :=
      (Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le).symm
    rw [hunion]
    exact hneg_abs.union hpos_abs
  have hmeas : Measurable (fun θ : ℝ => ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ))) := by
    have hcont : Continuous (fun θ : ℝ => ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖) :=
      (continuous_const.sub (e2ToC.continuous.comp
        ((continuous_subtype_val.comp continuous_unitCircle).const_smul (2 : ℝ)))).norm
    exact hcont.measurable.pow_const _
  refine Integrable.mono' (hint_abs.const_mul ((2 / Real.pi) ^ (-(1 / 2 : ℝ))))
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_zero_Ioc] with θ hθ hne
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hpos_t : 0 < (2 / Real.pi) * |θ| := mul_pos (by positivity) (abs_pos.mpr hne)
  have hge := norm_two_sub_circle_ge (Ioc_subset_Icc_self hθ)
  calc ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ))
      ≤ ((2 / Real.pi) * |θ|) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos_t hge (by norm_num)
    _ = (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * |θ| ^ (-(1 / 2 : ℝ)) :=
        Real.mul_rpow (by positivity) (abs_nonneg _)

/-- Boundedness of `∂_i ηRad` and `lap2 ηRad` on `Ω`. -/
private lemma exists_bound_ηRad_derivs :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ x ∈ Ω,
      |partialDeriv 0 ηRad x| ≤ Cη ∧ |partialDeriv 1 ηRad x| ≤ Cη ∧ |lap2 ηRad x| ≤ Cη := by
  have hK : IsCompact (Metric.closedBall (0 : E2) 2) := isCompact_closedBall 0 2
  have h0 := hK.exists_bound_of_continuousOn (contDiff_partialDeriv (i := 0) contDiff_ηRad).continuous.continuousOn
  have h1 := hK.exists_bound_of_continuousOn (contDiff_partialDeriv (i := 1) contDiff_ηRad).continuous.continuousOn
  have hl : Continuous (lap2 ηRad) :=
    (contDiff_partialDeriv (i := 0) (contDiff_partialDeriv (i := 0) contDiff_ηRad)).continuous.add
      (contDiff_partialDeriv (i := 1) (contDiff_partialDeriv (i := 1) contDiff_ηRad)).continuous
  have h2 := hK.exists_bound_of_continuousOn hl.continuousOn
  obtain ⟨C0, hC0⟩ := h0
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max 0 (max C0 (max C1 C2)), le_max_left _ _, fun x hx => ?_⟩
  have hmem : x ∈ Metric.closedBall (0 : E2) 2 := Metric.ball_subset_closedBall (Ω_subset_ball hx)
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.norm_eq_abs _ ▸ hC0 x hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Real.norm_eq_abs _ ▸ hC1 x hmem).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (Real.norm_eq_abs _ ▸ hC2 x hmem).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- Uniform constant bound on `|lap2 (ηRad * h δ) x|` over `Ω` for all `δ ∈ [0, 1]`. -/
private lemma exists_bound_lap_uApprox :
    ∃ Clap : ℝ, 0 ≤ Clap ∧ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω,
      |lap2 (fun y => ηRad y * h δ y) x| ≤ Clap := by
  obtain ⟨Cη, hCη0, hCη⟩ := exists_bound_ηRad_derivs
  have hCF0 : 0 ≤ CF := by unfold CF; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5), Real.pi_pos]
  have hCL0 : 0 ≤ CL := by unfold CL; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5), Real.pi_pos]
  set M1 : ℝ := 4 * (1 / 3 : ℝ) ^ (-(1 / 4 : ℝ)) + CL
  have hM10 : 0 ≤ M1 := by positivity
  refine ⟨Cη * CF + 4 * Cη * M1, by positivity, fun δ hδ x hx => ?_⟩
  have hxlt : ‖x‖ < 2 + δ := by linarith [hx.2, hδ.1]
  by_cases hmid : 4 / 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 3
  · rw [lap2_η_mul_h hxlt]
    have hz2 : ‖e2ToC x‖ ≤ 2 := by rw [e2ToC.norm_map]; exact hx.2.le
    have h2z_ge : (1 / 3 : ℝ) ≤ ‖(2 : ℂ) - e2ToC x‖ := by
      have htri := norm_sub_norm_le (2 : ℂ) (e2ToC x)
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num, e2ToC.norm_map] at htri
      linarith [hmid.2]
    have hne : e2ToC x ≠ 2 := by
      intro heq
      rw [heq, sub_self, norm_zero] at h2z_ge
      linarith
    have hh_le : |h δ x| ≤ CF :=
      (Complex.abs_re_le_norm _).trans (norm_F_le_const hδ.1 hδ.2 hz2)
    have hF'_le : ‖F' δ (e2ToC x)‖ ≤ M1 := by
      have h1 := norm_F'_le hδ.1 hδ.2 hz2 hne
      have h2 : ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 4 : ℝ)) ≤ (1 / 3 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h2z_ge (by norm_num)
      linarith
    have hp0 : |partialDeriv 0 (h δ) x| ≤ M1 := by
      rw [partialDeriv_h_zero hxlt]
      exact (Complex.abs_re_le_norm _).trans hF'_le
    have hp1 : |partialDeriv 1 (h δ) x| ≤ M1 := by
      rw [partialDeriv_h_one hxlt, abs_neg]
      exact (Complex.abs_im_le_norm _).trans hF'_le
    obtain ⟨hη0, hη1, hηl⟩ := hCη x hx
    have h2m : |2 * (partialDeriv 0 ηRad x * partialDeriv 0 (h δ) x +
        partialDeriv 1 ηRad x * partialDeriv 1 (h δ) x)| =
        2 * |partialDeriv 0 ηRad x * partialDeriv 0 (h δ) x +
          partialDeriv 1 ηRad x * partialDeriv 1 (h δ) x| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |lap2 ηRad x * h δ x +
          2 * (partialDeriv 0 ηRad x * partialDeriv 0 (h δ) x +
               partialDeriv 1 ηRad x * partialDeriv 1 (h δ) x)|
        ≤ |lap2 ηRad x * h δ x| +
          2 * (|partialDeriv 0 ηRad x * partialDeriv 0 (h δ) x| +
               |partialDeriv 1 ηRad x * partialDeriv 1 (h δ) x|) := by
          have h1 := abs_add_le (lap2 ηRad x * h δ x)
            (2 * (partialDeriv 0 ηRad x * partialDeriv 0 (h δ) x +
                  partialDeriv 1 ηRad x * partialDeriv 1 (h δ) x))
          have h2 := abs_add_le (partialDeriv 0 ηRad x * partialDeriv 0 (h δ) x)
            (partialDeriv 1 ηRad x * partialDeriv 1 (h δ) x)
          rw [h2m] at h1
          linarith
      _ = |lap2 ηRad x| * |h δ x| +
          2 * (|partialDeriv 0 ηRad x| * |partialDeriv 0 (h δ) x| +
               |partialDeriv 1 ηRad x| * |partialDeriv 1 (h δ) x|) := by
          simp only [abs_mul]
      _ ≤ Cη * CF + 2 * (Cη * M1 + Cη * M1) := by
          gcongr
      _ = Cη * CF + 4 * Cη * M1 := by ring
  · have hout : ‖x‖ < 4 / 3 ∨ 5 / 3 < ‖x‖ := by
      by_cases h1 : ‖x‖ < 4 / 3
      · exact Or.inl h1
      · push Not at h1
        exact Or.inr (lt_of_not_ge fun h2 => hmid ⟨h1, h2⟩)
    rw [lap2_η_mul_h_zero_outside hxlt hout, abs_zero]
    positivity

/-- Uniform bound on `|partialDeriv i (ηRad * h δ) x| ^ 2` over `Ω` for `δ ∈ [0, 1]`. -/
private lemma exists_grad_dom_Ω :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2, ∀ x ∈ Ω,
      (partialDeriv i (fun y => ηRad y * h δ y) x) ^ 2 ≤
        A * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + B := by
  obtain ⟨Cη, hCη0, hCη⟩ := exists_bound_ηRad_derivs
  refine ⟨64, 2 * (Cη * CF) ^ 2 + 4 * CL ^ 2, by norm_num, by positivity, fun δ hδ i x hx => ?_⟩
  have hxlt : ‖x‖ < 2 + δ := by linarith [hx.2, hδ.1]
  have hz2 : ‖e2ToC x‖ ≤ 2 := by rw [e2ToC.norm_map]; exact hx.2.le
  have hne : e2ToC x ≠ 2 := by
    intro heq
    have := e2ToC.norm_map x
    rw [heq, show ‖(2 : ℂ)‖ = 2 by norm_num] at this
    linarith [hx.2]
  rw [partialDeriv_η_mul_h hxlt]
  have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b; nlinarith [sq_nonneg (a - b)]
  have h1 : |partialDeriv i ηRad x| ≤ Cη := by
    fin_cases i
    · exact (hCη x hx).1
    · exact (hCη x hx).2.1
  have h2 : |h δ x| ≤ CF := (Complex.abs_re_le_norm _).trans (norm_F_le_const hδ.1 hδ.2 hz2)
  have hterm1 : (partialDeriv i ηRad x * h δ x) ^ 2 ≤ (Cη * CF) ^ 2 := by
    rw [← sq_abs, abs_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul h1 h2 (abs_nonneg _) hCη0) 2
  have hηle : (ηRad x) ^ 2 ≤ 1 := by
    rw [ηRad]
    nlinarith [η_nonneg ‖x‖, η_le_one ‖x‖]
  have hph : (partialDeriv i (h δ) x) ^ 2 ≤ ‖F' δ (e2ToC x)‖ ^ 2 := by
    fin_cases i <;> dsimp
    · rw [partialDeriv_h_zero hxlt, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    · rw [partialDeriv_h_one hxlt, ← sq_abs, abs_neg]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hterm2 : (ηRad x * partialDeriv i (h δ) x) ^ 2 ≤
      32 * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2 := by
    calc (ηRad x * partialDeriv i (h δ) x) ^ 2
        = (ηRad x) ^ 2 * (partialDeriv i (h δ) x) ^ 2 := by ring
      _ ≤ 1 * ‖F' δ (e2ToC x)‖ ^ 2 :=
          mul_le_mul hηle hph (sq_nonneg _) zero_le_one
      _ = ‖F' δ (e2ToC x)‖ ^ 2 := one_mul _
      _ ≤ 32 * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2 :=
          norm_F'_sq_le hδ.1 hδ.2 hz2 hne
  have hcomb := hsq_add (partialDeriv i ηRad x * h δ x) (ηRad x * partialDeriv i (h δ) x)
  linarith

private lemma memLp_u : MemLp u 2 (volume.restrict Ω) := by
  have hcont : ContinuousOn u Ω := fun x hx => (contDiffAt_u hx.2).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable u (volume.restrict Ω) := hcont.aestronglyMeasurable measurableSet_Ω
  rw [memLp_two_iff_integrable_sq hmeas]
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  refine Integrable.mono' (integrable_const (CF ^ 2)) (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 : |u x| ≤ CF := by
    rw [u, ηRad, abs_mul, abs_of_nonneg (η_nonneg ‖x‖)]
    have hz2 : ‖e2ToC x‖ ≤ 2 := by rw [e2ToC.norm_map]; exact hx.2.le
    calc η ‖x‖ * |h 0 x| ≤ 1 * CF :=
          mul_le_mul (η_le_one _) ((Complex.abs_re_le_norm _).trans
            (norm_F_le_const le_rfl zero_le_one hz2)) (abs_nonneg _) zero_le_one
      _ = CF := one_mul _
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

private lemma memLp_gradU (i : Fin 2) : MemLp (gradU i) 2 (volume.restrict Ω) := by
  have hcont : ContinuousOn (gradU i) Ω :=
    fun x hx => (contDiffAt_gradU hx.2).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (gradU i) (volume.restrict Ω) :=
    hcont.aestronglyMeasurable measurableSet_Ω
  rw [memLp_two_iff_integrable_sq hmeas]
  obtain ⟨A, B, hA, hB, hdom⟩ := exists_grad_dom_Ω
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  have hdom_int : Integrable (fun x : E2 => A * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + B)
      (volume.restrict Ω) :=
    (integrableOn_inv_sqrt_Ω.const_mul A).add (integrable_const B)
  refine Integrable.mono' hdom_int (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hdom 0 ⟨le_rfl, zero_le_one⟩ i x hx

private lemma memLp_lapU : MemLp lapU 2 (volume.restrict Ω) := by
  have hcont : ContinuousOn lapU Ω := fun x hx => (contDiffAt_lapU hx.2).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable lapU (volume.restrict Ω) :=
    hcont.aestronglyMeasurable measurableSet_Ω
  rw [memLp_two_iff_integrable_sq hmeas]
  obtain ⟨Clap, hClap0, hClap⟩ := exists_bound_lap_uApprox
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  refine Integrable.mono' (integrable_const (Clap ^ 2)) (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hClap 0 ⟨le_rfl, zero_le_one⟩ x hx) 2

private lemma memLp_fData : MemLp fData 2 (volume.restrict Ω) :=
  memLp_lapU.neg.add memLp_u

private lemma measurable_h (δ : ℝ) : Measurable (h δ) :=
  Complex.continuous_re.measurable.comp
    (((measurable_const.sub e2ToC.continuous.measurable).mul
      (Complex.measurable_log.comp (measurable_const.sub e2ToC.continuous.measurable))))

private lemma measurable_F' (δ : ℝ) : Measurable (F' δ) :=
  (Complex.measurable_log.comp (measurable_const.sub measurable_id)).neg.sub measurable_const

private lemma measurable_traceU : Measurable traceU :=
  (measurable_h 0).comp (measurable_subtype_coe.const_smul (2 : ℝ))

private lemma measurable_gData : Measurable gData := by
  refine measurable_traceU.add ?_
  exact Complex.continuous_re.measurable.comp
    (((measurable_F' 0).comp (e2ToC.continuous.measurable.comp
        (measurable_subtype_coe.const_smul (2 : ℝ)))).mul
      (e2ToC.continuous.measurable.comp measurable_subtype_coe))

private lemma memLp_traceU : MemLp traceU 2 (volume.toSphere (E := E2)) := by
  have hmeas : AEStronglyMeasurable traceU (volume.toSphere (E := E2)) :=
    measurable_traceU.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine Integrable.mono' (integrable_const (CF ^ 2)) (hmeas.pow 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have hω1 : ‖(ω : E2)‖ = 1 := by simp
  have hz2 : ‖e2ToC ((2 : ℝ) • (ω : E2))‖ ≤ 2 := by
    rw [e2ToC.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      hω1, mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (norm_F_le_const le_rfl zero_le_one hz2)) 2

private lemma memLp_gData : MemLp gData 2 (volume.toSphere (E := E2)) := by
  have hmeas : AEStronglyMeasurable gData (volume.toSphere (E := E2)) :=
    measurable_gData.aestronglyMeasurable
  have hmeas_sq : AEStronglyMeasurable (fun ω => (gData ω) ^ 2) (volume.toSphere (E := E2)) :=
    (measurable_gData.pow_const 2).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas, integrable_toSphere_iff hmeas_sq]
  have hdom_int : IntegrableOn (fun θ : ℝ =>
      2 * CF ^ 2 + 2 * (32 * ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2))
      (Ioc (-Real.pi) Real.pi) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact (integrable_const _).add (((integrableOn_inv_sqrt_circle.const_mul 32).add
      (integrable_const _)).const_mul 2)
  refine Integrable.mono' hdom_int
    ((measurable_gData.comp measurable_unitCircle).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_zero_Ioc] with θ hθ hne
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b; nlinarith [sq_nonneg (a - b)]
  have hnorm_ω : ‖e2ToC (unitCircle θ : E2)‖ = 1 := by
    rw [e2ToC.norm_map, unitCircle_val, norm_e2Polar, abs_one]
  have hz2 : ‖e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ≤ 2 := by
    rw [e2ToC.norm_map, smul_unitCircle, norm_e2Polar, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hzne : e2ToC ((2 : ℝ) • (unitCircle θ : E2)) ≠ 2 := by
    intro heq
    have hge := norm_two_sub_circle_ge (Ioc_subset_Icc_self hθ)
    rw [heq, sub_self, norm_zero] at hge
    have hpos : 0 < (2 / Real.pi) * |θ| := mul_pos (by positivity) (abs_pos.mpr hne)
    linarith
  have h1 : (traceU (unitCircle θ)) ^ 2 ≤ CF ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans (norm_F_le_const le_rfl zero_le_one hz2)) 2
  have h2 : ((F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re) ^ 2 ≤
      32 * ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2 := by
    have ha : |(F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re| ≤
        ‖F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2)))‖ := by
      calc |(F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re|
          ≤ ‖F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2)))‖ * 1 := by rw [norm_mul, hnorm_ω]
        _ = ‖F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2)))‖ := mul_one _
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (norm_F'_sq_le le_rfl zero_le_one hz2 hzne)
  calc (gData (unitCircle θ)) ^ 2
      ≤ 2 * (traceU (unitCircle θ)) ^ 2 +
        2 * ((F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re) ^ 2 :=
        hsq_add _ _
    _ ≤ 2 * CF ^ 2 +
        2 * (32 * ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2) := by
        linarith

private lemma hasWeakPartialDeriv_u (i : Fin 2) : HasWeakPartialDeriv Ω i u (gradU i) := by
  intro φ hφ
  exact ibp_partialDeriv_test
    (fun x hx => (contDiffAt_u hx.2).differentiableAt (by simp))
    (fun x hx => (contDiffAt_u hx.2).continuousAt.continuousWithinAt)
    (fun x hx => (contDiffAt_gradU hx.2).continuousAt.continuousWithinAt)
    hφ

private lemma hasWeakLaplacian_u : HasWeakLaplacian Ω u lapU := by
  intro φ hφ
  have hsum : ∀ i : Fin 2,
      ∫ x in Ω, u x * partialDeriv i (partialDeriv i φ) x =
        ∫ x in Ω, partialDeriv i (partialDeriv i u) x * φ x := by
    intro i
    rw [hasWeakPartialDeriv_u i (partialDeriv i φ) (isTestFunction_partialDeriv hφ)]
    have h2 := ibp_partialDeriv_test (f := gradU i) (i := i)
      (fun x hx => (contDiffAt_gradU hx.2).differentiableAt (by simp))
      (fun x hx => (contDiffAt_gradU hx.2).continuousAt.continuousWithinAt)
      (fun x hx => by
        have hc : ContDiffAt ℝ (⊤ : ℕ∞) (partialDeriv i (gradU i)) x := by
          have hf := (contDiffAt_gradU (i := i) hx.2).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x hf
        exact hc.continuousAt.continuousWithinAt)
      hφ
    change ∫ x in Ω, gradU i x * partialDeriv i φ x = - ∫ x in Ω, partialDeriv i (partialDeriv i u) x * φ x at h2
    linarith
  have hint_l : ∀ i : Fin 2, IntegrableOn (fun x => u x * partialDeriv i (partialDeriv i φ) x) Ω volume := by
    intro i
    have hcont : Continuous (fun x => u x * partialDeriv i (partialDeriv i φ) x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · exact ((contDiffAt_u hx.2).continuousAt.mul
          (contDiff_partialDeriv (contDiff_partialDeriv hφ.1)).continuous.continuousAt)
      · have hnot : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
        have hev : (fun y => u y * partialDeriv i (partialDeriv i φ) y) =ᶠ[𝓝 x] (fun _ : E2 => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          have hp0 : partialDeriv i φ =ᶠ[𝓝 y] (0 : E2 → ℝ) := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
            rw [partialDeriv_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hz)]
            exact partialDeriv_zero
          rw [partialDeriv_congr_nhds hp0, partialDeriv_zero, mul_zero]
        exact (continuousAt_const : ContinuousAt (fun _ : E2 => (0 : ℝ)) x).congr hev.symm
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      (Ω_subset_ball.trans Metric.ball_subset_closedBall)
  have hint_r : ∀ i : Fin 2, IntegrableOn (fun x => partialDeriv i (partialDeriv i u) x * φ x) Ω volume := by
    intro i
    have hcont : Continuous (fun x => partialDeriv i (partialDeriv i u) x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · have hc : ContDiffAt ℝ (⊤ : ℕ∞) (partialDeriv i (gradU i)) x := by
          have hf := (contDiffAt_gradU (i := i) hx.2).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x hf
        exact hc.continuousAt.mul hφ.1.continuous.continuousAt
      · have hnot : x ∉ tsupport φ := fun hm => hx (hφ.2.2 hm)
        have hev : (fun y => partialDeriv i (partialDeriv i u) y * φ y) =ᶠ[𝓝 x] (fun _ : E2 => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          simp [(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds]
        exact (continuousAt_const : ContinuousAt (fun _ : E2 => (0 : ℝ)) x).congr hev.symm
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      (Ω_subset_ball.trans Metric.ball_subset_closedBall)
  simp only [Fin.sum_univ_two, mul_add, add_mul, lapU, lap2]
  rw [integral_add (hint_l 0) (hint_l 1), integral_add (hint_r 0) (hint_r 1), hsum 0, hsum 1]

/-- Pointwise convergence as `δ_k = 1 / (k + 1) → 0⁺`. -/
private noncomputable def δSeq (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

private lemma δSeq_pos (k : ℕ) : 0 < δSeq k := by unfold δSeq; positivity
private lemma δSeq_le_one (k : ℕ) : δSeq k ≤ 1 := by
  unfold δSeq
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma tendsto_δSeq : Tendsto δSeq atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_cShift_sub (z : ℂ) :
    Tendsto (fun k => cShift (δSeq k) - z) atTop (𝓝 ((2 : ℂ) - z)) := by
  have h1 : Tendsto (fun k => (2 + δSeq k : ℝ)) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add tendsto_δSeq
  have h2 : Tendsto (fun k => cShift (δSeq k)) atTop (𝓝 (2 : ℂ)) := by
    change Tendsto (fun k => ((2 + δSeq k : ℝ) : ℂ)) atTop (𝓝 ((2 : ℝ) : ℂ))
    exact (Complex.continuous_ofReal.tendsto 2).comp h1
  exact h2.sub tendsto_const_nhds

private lemma tendsto_F'_of_slit {z : ℂ} (hz : (2 : ℂ) - z ∈ Complex.slitPlane) :
    Tendsto (fun k => F' (δSeq k) z) atTop (𝓝 (F' 0 z)) := by
  have hlog : Tendsto (fun k => Complex.log (cShift (δSeq k) - z)) atTop
      (𝓝 (Complex.log ((2 : ℂ) - z))) :=
    ((Complex.hasDerivAt_log hz).continuousAt.tendsto).comp (tendsto_cShift_sub z)
  have h0 : cShift 0 = (2 : ℂ) := by simp [cShift]
  simpa [F', h0] using hlog.neg.sub tendsto_const_nhds

private lemma tendsto_F_of_slit {z : ℂ} (hz : (2 : ℂ) - z ∈ Complex.slitPlane) :
    Tendsto (fun k => F (δSeq k) z) atTop (𝓝 (F 0 z)) := by
  have hlog : Tendsto (fun k => Complex.log (cShift (δSeq k) - z)) atTop
      (𝓝 (Complex.log ((2 : ℂ) - z))) :=
    ((Complex.hasDerivAt_log hz).continuousAt.tendsto).comp (tendsto_cShift_sub z)
  have h0 : cShift 0 = (2 : ℂ) := by simp [cShift]
  simpa [F, h0] using (tendsto_cShift_sub z).mul hlog

private lemma two_sub_circle_mem_slitPlane {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) (hne : θ ≠ 0) :
    (2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [smul_unitCircle, e2ToC_e2Polar, Complex.ofReal_ofNat]
  have hre : ((2 : ℂ) - (2 : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).re = 2 * (1 - Real.cos θ) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  have hcos_lt : Real.cos θ < 1 := by
    by_contra hge
    push Not at hge
    have hcos1 : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) hge
    have hsin0 : Real.sin θ = 0 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [hcos1] at this
      nlinarith
    rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
    have hm_int : m = 0 := by
      have h1 : -Real.pi < (m : ℝ) * Real.pi := by linarith [hθ.1]
      have h2 : (m : ℝ) * Real.pi ≤ Real.pi := by linarith [hθ.2]
      have h3 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
      have h4 : (m : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
      have hm_le : m ≤ 1 := by exact_mod_cast h4
      have hm_gt : -1 < m := by exact_mod_cast h3
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with rfl | rfl
      · rfl
      · exfalso
        simp only [Int.cast_one, one_mul] at hm
        rw [← hm, Real.cos_pi] at hcos1
        norm_num at hcos1
    subst hm_int
    simp only [Int.cast_zero, zero_mul] at hm
    exact hne hm.symm
  linarith

/-- `u` lies in `H¹_{Γ₀}(Ω)` via the smooth approximants `uApprox (δSeq k)`. -/
private lemma inH1ZeroInner_u : InH1ZeroInner 1 2 u gradU traceU := by
  refine ⟨memLp_u, fun i => ⟨memLp_gradU i, hasWeakPartialDeriv_u i⟩, memLp_traceU, ?_⟩
  have hfinΩ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  -- 1. L²(Ω) convergence of uApprox (δSeq k) to u
  have hconv_u : Tendsto (fun k => ∫ x in Ω, (uApprox (δSeq k) x - u x) ^ 2) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ x in Ω, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * CF) ^ 2) ?_ (integrable_const _) ?_ ?_
    · intro k
      have hu_cont : ContinuousOn u Ω := fun x hx => (contDiffAt_u hx.2).continuousAt.continuousWithinAt
      have h1 : ContinuousOn (fun x => (uApprox (δSeq k) x - u x) ^ 2) Ω :=
        ((isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous.continuousOn.sub hu_cont).pow 2
      exact h1.aestronglyMeasurable measurableSet_Ω
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      rw [uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [hx.2, δSeq_pos k]), u]
      have hz2 : ‖e2ToC x‖ ≤ 2 := by rw [e2ToC.norm_map]; exact hx.2.le
      have h1 : |ηRad x * h (δSeq k) x| ≤ CF := by
        rw [ηRad, abs_mul, abs_of_nonneg (η_nonneg _)]
        calc η ‖x‖ * |h (δSeq k) x| ≤ 1 * CF :=
              mul_le_mul (η_le_one _) ((Complex.abs_re_le_norm _).trans
                (norm_F_le_const (δSeq_pos k).le (δSeq_le_one k) hz2)) (abs_nonneg _) zero_le_one
          _ = CF := one_mul _
      have h2 : |ηRad x * h 0 x| ≤ CF := by
        rw [ηRad, abs_mul, abs_of_nonneg (η_nonneg _)]
        calc η ‖x‖ * |h 0 x| ≤ 1 * CF :=
              mul_le_mul (η_le_one _) ((Complex.abs_re_le_norm _).trans
                (norm_F_le_const le_rfl zero_le_one hz2)) (abs_nonneg _) zero_le_one
          _ = CF := one_mul _
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    · filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
      have hslit : (2 : ℂ) - e2ToC x ∈ Complex.slitPlane := by
        simpa [cShift] using cShift_sub_mem_slitPlane (δ := 0) (by rw [e2ToC.norm_map]; linarith [hx.2])
      have hlim : Tendsto (fun k => uApprox (δSeq k) x) atTop (𝓝 (u x)) := by
        have heq : (fun k => uApprox (δSeq k) x) = fun k => ηRad x * h (δSeq k) x := by
          ext k; exact uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [hx.2, δSeq_pos k])
        rw [heq]
        exact tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (tendsto_F_of_slit hslit))
      simpa using (hlim.sub (tendsto_const_nhds (x := u x))).pow 2
  -- 2. L²(Ω) convergence of partialDeriv i (uApprox (δSeq k)) to gradU i
  have hconv_grad : ∀ i : Fin 2,
      Tendsto (fun k => ∫ x in Ω, (partialDeriv i (uApprox (δSeq k)) x - gradU i x) ^ 2) atTop (𝓝 0) := by
    intro i
    obtain ⟨A, B, hA, hB, hdom⟩ := exists_grad_dom_Ω
    have hzero : (0 : ℝ) = ∫ x in Ω, (0 : ℝ) := by simp
    rw [hzero]
    have hdom_int : Integrable (fun x : E2 => 4 * (A * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + B))
        (volume.restrict Ω) :=
      ((integrableOn_inv_sqrt_Ω.const_mul A).add (integrable_const B)).const_mul 4
    refine tendsto_integral_of_dominated_convergence _ ?_ hdom_int ?_ ?_
    · intro k
      have hg_cont : ContinuousOn (gradU i) Ω :=
        fun x hx => (contDiffAt_gradU hx.2).continuousAt.continuousWithinAt
      have h1 : ContinuousOn (fun x => (partialDeriv i (uApprox (δSeq k)) x - gradU i x) ^ 2) Ω :=
        ((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.continuousOn.sub
          hg_cont).pow 2
      exact h1.aestronglyMeasurable measurableSet_Ω
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hev := uApprox_ev_eq_η_mul_h (δSeq_pos k) (x := x) (by linarith [hx.2, δSeq_pos k])
      rw [partialDeriv_congr_nhds hev]
      have h1 := hdom (δSeq k) ⟨(δSeq_pos k).le, δSeq_le_one k⟩ i x hx
      have h2 : (gradU i x) ^ 2 ≤ A * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + B :=
        hdom 0 ⟨le_rfl, zero_le_one⟩ i x hx
      have hsq : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        intro a b; nlinarith [sq_nonneg (a + b)]
      exact (hsq _ _).trans (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
      have hslit : (2 : ℂ) - e2ToC x ∈ Complex.slitPlane := by
        simpa [cShift] using cShift_sub_mem_slitPlane (δ := 0) (by rw [e2ToC.norm_map]; linarith [hx.2])
      have hlim_g : Tendsto (fun k => partialDeriv i (uApprox (δSeq k)) x) atTop (𝓝 (gradU i x)) := by
        have heq : (fun k => partialDeriv i (uApprox (δSeq k)) x) =
            fun k => partialDeriv i ηRad x * h (δSeq k) x + ηRad x * partialDeriv i (h (δSeq k)) x := by
          ext k
          rw [partialDeriv_congr_nhds (uApprox_ev_eq_η_mul_h (δSeq_pos k) (x := x) (by linarith [hx.2, δSeq_pos k])),
            partialDeriv_η_mul_h (by linarith [hx.2, δSeq_pos k])]
        have hgu : gradU i x = partialDeriv i ηRad x * h 0 x + ηRad x * partialDeriv i (h 0) x :=
          partialDeriv_η_mul_h (by simpa using hx.2)
        rw [heq, hgu]
        have hlim_h : Tendsto (fun k => h (δSeq k) x) atTop (𝓝 (h 0 x)) :=
          (Complex.continuous_re.tendsto _).comp (tendsto_F_of_slit hslit)
        have hlim_ph : Tendsto (fun k => partialDeriv i (h (δSeq k)) x) atTop (𝓝 (partialDeriv i (h 0) x)) := by
          fin_cases i <;> dsimp
          · have heq' : (fun k => partialDeriv 0 (h (δSeq k)) x) = fun k => (F' (δSeq k) (e2ToC x)).re := by
              ext k; exact partialDeriv_h_zero (by linarith [hx.2, δSeq_pos k])
            rw [heq', partialDeriv_h_zero (by simpa using hx.2)]
            exact (Complex.continuous_re.tendsto _).comp (tendsto_F'_of_slit hslit)
          · have heq' : (fun k => partialDeriv 1 (h (δSeq k)) x) = fun k => -(F' (δSeq k) (e2ToC x)).im := by
              ext k; exact partialDeriv_h_one (by linarith [hx.2, δSeq_pos k])
            rw [heq', partialDeriv_h_one (by simpa using hx.2)]
            exact ((Complex.continuous_im.tendsto _).comp (tendsto_F'_of_slit hslit)).neg
        exact (tendsto_const_nhds.mul hlim_h).add (tendsto_const_nhds.mul hlim_ph)
      simpa using (hlim_g.sub (tendsto_const_nhds (x := gradU i x))).pow 2
  -- 3. L²(Γ₁) convergence of uApprox (δSeq k) (2 • ω) to traceU ω
  have hconv_tr : Tendsto (fun k => ∫ ω : Metric.sphere (0 : E2) 1,
      (uApprox (δSeq k) ((2 : ℝ) • (ω : E2)) - traceU ω) ^ 2 ∂volume.toSphere) atTop (𝓝 0) := by
    have hrewrite : ∀ k, ∫ ω : Metric.sphere (0 : E2) 1,
        (uApprox (δSeq k) ((2 : ℝ) • (ω : E2)) - traceU ω) ^ 2 ∂volume.toSphere =
        ∫ θ in Ioc (-Real.pi) Real.pi,
          (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) - traceU (unitCircle θ)) ^ 2 := by
      intro k
      have hm : AEStronglyMeasurable (fun ω : Metric.sphere (0 : E2) 1 =>
          (uApprox (δSeq k) ((2 : ℝ) • (ω : E2)) - traceU ω) ^ 2) (volume.toSphere (E := E2)) :=
        ((((isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous.comp
          (continuous_subtype_val.const_smul (2 : ℝ))).aestronglyMeasurable).sub
          measurable_traceU.aestronglyMeasurable).pow 2
      rw [integral_toSphere_eq hm, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp_rw [hrewrite]
    have hfinI : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hzero : (0 : ℝ) = ∫ θ in Ioc (-Real.pi) Real.pi, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * CF) ^ 2) ?_ (integrable_const _) ?_ ?_
    · intro k
      have hm : Measurable (fun θ : ℝ =>
          (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) - traceU (unitCircle θ)) ^ 2) :=
        (((isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous.measurable.comp
          ((measurable_subtype_coe.comp measurable_unitCircle).const_smul (2 : ℝ))).sub
          (measurable_traceU.comp measurable_unitCircle)).pow_const 2
      exact hm.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hnorm2 : ‖(2 : ℝ) • (unitCircle θ : E2)‖ = 2 := by
        rw [smul_unitCircle, norm_e2Polar, abs_of_pos (by norm_num)]
      rw [uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [δSeq_pos k]), ηRad,
        η_one_of_ge (by linarith), one_mul, traceU]
      have hz2 : ‖e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ≤ 2 := by rw [e2ToC.norm_map, hnorm2]
      have h1 : |h (δSeq k) ((2 : ℝ) • (unitCircle θ : E2))| ≤ CF :=
        (Complex.abs_re_le_norm _).trans (norm_F_le_const (δSeq_pos k).le (δSeq_le_one k) hz2)
      have h2 : |h 0 ((2 : ℝ) • (unitCircle θ : E2))| ≤ CF :=
        (Complex.abs_re_le_norm _).trans (norm_F_le_const le_rfl zero_le_one hz2)
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_zero_Ioc] with θ hθ hne
      have hslit := two_sub_circle_mem_slitPlane hθ hne
      have hnorm2 : ‖(2 : ℝ) • (unitCircle θ : E2)‖ = 2 := by
        rw [smul_unitCircle, norm_e2Polar, abs_of_pos (by norm_num)]
      have hlim : Tendsto (fun k => uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2))) atTop
          (𝓝 (traceU (unitCircle θ))) := by
        have heq : (fun k => uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2))) =
            fun k => h (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) := by
          ext k
          rw [uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [δSeq_pos k]), ηRad,
            η_one_of_ge (by linarith), one_mul]
        rw [heq]
        exact (Complex.continuous_re.tendsto _).comp (tendsto_F_of_slit hslit)
      simpa using (hlim.sub (tendsto_const_nhds (x := traceU (unitCircle θ)))).pow 2
  -- Combine all 4 limits for any ε > 0
  intro ε hε
  have ev_u : ∀ᶠ k in atTop, ∫ x in Ω, (uApprox (δSeq k) x - u x) ^ 2 < ε :=
    (tendsto_order.mp hconv_u).2 ε hε
  have ev_g0 : ∀ᶠ k in atTop, ∫ x in Ω, (partialDeriv 0 (uApprox (δSeq k)) x - gradU 0 x) ^ 2 < ε :=
    (tendsto_order.mp (hconv_grad 0)).2 ε hε
  have ev_g1 : ∀ᶠ k in atTop, ∫ x in Ω, (partialDeriv 1 (uApprox (δSeq k)) x - gradU 1 x) ^ 2 < ε :=
    (tendsto_order.mp (hconv_grad 1)).2 ε hε
  have ev_tr : ∀ᶠ k in atTop, ∫ ω : Metric.sphere (0 : E2) 1,
      (uApprox (δSeq k) ((2 : ℝ) • (ω : E2)) - traceU ω) ^ 2 ∂volume.toSphere < ε :=
    (tendsto_order.mp hconv_tr).2 ε hε
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (ev_u.and (ev_g0.and (ev_g1.and ev_tr))).exists
  refine ⟨uApprox (δSeq k), isSmoothZeroNearInner_uApprox (δSeq_pos k), hk1, ?_, hk4⟩
  intro i; fin_cases i
  · exact hk2
  · exact hk3

/-- Weak solution identity on smooth test functions `ψ` via `green_first_identity` + DCT. -/
private lemma weak_identity_smooth {ψ : E2 → ℝ} (hψ : IsSmoothZeroNearInner 1 ψ) :
    (∫ x in Ω, (∑ i : Fin 2, gradU i x * partialDeriv i ψ x) + u x * ψ x) +
      (2 : ℝ) ^ (2 - 1) * (∫ ω : Metric.sphere (0 : E2) 1,
        traceU ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere) =
    (∫ x in Ω, fData x * ψ x) +
      (2 : ℝ) ^ (2 - 1) * (∫ ω : Metric.sphere (0 : E2) 1,
        gData ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere) := by
  have hfinΩ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  have hfinI : IsFiniteMeasure (volume.restrict (Ioc (-Real.pi) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hK : IsCompact (Metric.closedBall (0 : E2) 2) := isCompact_closedBall 0 2
  obtain ⟨Mψ0, hMψ0⟩ := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  obtain ⟨Mψ1, hMψ1⟩ := hK.exists_bound_of_continuousOn
    (contDiff_partialDeriv (i := 0) hψ.1).continuous.continuousOn
  obtain ⟨Mψ2, hMψ2⟩ := hK.exists_bound_of_continuousOn
    (contDiff_partialDeriv (i := 1) hψ.1).continuous.continuousOn
  set Mψ := max 0 (max Mψ0 (max Mψ1 Mψ2))
  have hMψ_nn : 0 ≤ Mψ := le_max_left _ _
  have hψ_bd : ∀ x : E2, ‖x‖ ≤ 2 →
      |ψ x| ≤ Mψ ∧ |partialDeriv 0 ψ x| ≤ Mψ ∧ |partialDeriv 1 ψ x| ≤ Mψ := by
    intro x hx
    have hmem : x ∈ Metric.closedBall (0 : E2) 2 := by rwa [Metric.mem_closedBall, dist_zero_right]
    refine ⟨(Real.norm_eq_abs _ ▸ hMψ0 x hmem).trans ((le_max_left _ _).trans (le_max_right _ _)),
            (Real.norm_eq_abs _ ▸ hMψ1 x hmem).trans
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
            (Real.norm_eq_abs _ ▸ hMψ2 x hmem).trans
              (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  have hgreen_k : ∀ k : ℕ,
      (∫ x in Ω, (partialDeriv 0 (uApprox (δSeq k)) x * partialDeriv 0 ψ x +
          partialDeriv 1 (uApprox (δSeq k)) x * partialDeriv 1 ψ x) +
          uApprox (δSeq k) x * ψ x) +
        2 * (∫ θ in Ioc (-Real.pi) Real.pi,
          uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) * ψ ((2 : ℝ) • (unitCircle θ : E2))) =
      (∫ x in Ω, (-lap2 (uApprox (δSeq k)) x + uApprox (δSeq k) x) * ψ x) +
        2 * (∫ θ in Ioc (-Real.pi) Real.pi,
          (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) + radialDerivAt2 (uApprox (δSeq k)) θ) *
            ψ ((2 : ℝ) • (unitCircle θ : E2))) := by
    intro k
    have hgk := green_first_identity (isSmoothZeroNearInner_uApprox (δSeq_pos k)) hψ.1
    have hc1 : Continuous (fun x => partialDeriv 0 (uApprox (δSeq k)) x * partialDeriv 0 ψ x +
        partialDeriv 1 (uApprox (δSeq k)) x * partialDeriv 1 ψ x) :=
      ((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.mul
        (contDiff_partialDeriv hψ.1).continuous).add
      ((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.mul
        (contDiff_partialDeriv hψ.1).continuous)
    have hc2 : Continuous (fun x => lap2 (uApprox (δSeq k)) x * ψ x) :=
      ((contDiff_partialDeriv (contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1)).continuous.add
        (contDiff_partialDeriv (contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1)).continuous).mul
        hψ.1.continuous
    have hc3 : Continuous (fun x => uApprox (δSeq k) x * ψ x) :=
      (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous.mul hψ.1.continuous
    have hint_c : ∀ {g : E2 → ℝ}, Continuous g → IntegrableOn g Ω volume := fun hg =>
      (hg.continuousOn.integrableOn_compact hK).mono_set (Ω_subset_ball.trans Metric.ball_subset_closedBall)
    have hint_I : ∀ {g : ℝ → ℝ}, Continuous g → IntegrableOn g (Ioc (-Real.pi) Real.pi) volume := fun hg =>
      (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hrad_c : Continuous (fun θ => radialDerivAt2 (uApprox (δSeq k)) θ * ψ (e2Polar 2 θ)) :=
      (((Real.continuous_cos.mul ((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.comp
        (continuous_e2Polar.comp (continuous_const.prodMk continuous_id)))).add
        (Real.continuous_sin.mul ((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.comp
        (continuous_e2Polar.comp (continuous_const.prodMk continuous_id))))).mul
        (hψ.1.continuous.comp (continuous_e2Polar.comp (continuous_const.prodMk continuous_id))))
    have htr_c : Continuous (fun θ => uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) *
        ψ ((2 : ℝ) • (unitCircle θ : E2))) :=
      ((isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous.comp
        ((continuous_subtype_val.comp continuous_unitCircle).const_smul (2 : ℝ))).mul
      (hψ.1.continuous.comp ((continuous_subtype_val.comp continuous_unitCircle).const_smul (2 : ℝ)))
    rw [integral_add (hint_c hc1) (hint_c hc2),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hgk
    have hlhs : ∫ x in Ω, (partialDeriv 0 (uApprox (δSeq k)) x * partialDeriv 0 ψ x +
        partialDeriv 1 (uApprox (δSeq k)) x * partialDeriv 1 ψ x) + uApprox (δSeq k) x * ψ x =
        (∫ x in Ω, partialDeriv 0 (uApprox (δSeq k)) x * partialDeriv 0 ψ x +
          partialDeriv 1 (uApprox (δSeq k)) x * partialDeriv 1 ψ x) +
        (∫ x in Ω, uApprox (δSeq k) x * ψ x) :=
      integral_add (hint_c hc1) (hint_c hc3)
    have hrhs1 : ∫ x in Ω, (-lap2 (uApprox (δSeq k)) x + uApprox (δSeq k) x) * ψ x =
        -(∫ x in Ω, lap2 (uApprox (δSeq k)) x * ψ x) + (∫ x in Ω, uApprox (δSeq k) x * ψ x) := by
      have heq : (fun x => (-lap2 (uApprox (δSeq k)) x + uApprox (δSeq k) x) * ψ x) =
          fun x => -(lap2 (uApprox (δSeq k)) x * ψ x) + uApprox (δSeq k) x * ψ x := by
        ext x; ring
      have hneg_int : IntegrableOn (fun x => -(lap2 (uApprox (δSeq k)) x * ψ x)) Ω volume :=
        (hint_c hc2).neg
      rw [heq, integral_add hneg_int (hint_c hc3), integral_neg]
    have hrhs2 : ∫ θ in Ioc (-Real.pi) Real.pi,
        (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) + radialDerivAt2 (uApprox (δSeq k)) θ) *
          ψ ((2 : ℝ) • (unitCircle θ : E2)) =
        (∫ θ in Ioc (-Real.pi) Real.pi,
          uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) * ψ ((2 : ℝ) • (unitCircle θ : E2))) +
        (∫ θ in Ioc (-Real.pi) Real.pi,
          radialDerivAt2 (uApprox (δSeq k)) θ * ψ (e2Polar 2 θ)) := by
      have heq : (fun θ => (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) +
            radialDerivAt2 (uApprox (δSeq k)) θ) * ψ ((2 : ℝ) • (unitCircle θ : E2))) =
          fun θ => uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) * ψ ((2 : ℝ) • (unitCircle θ : E2)) +
            radialDerivAt2 (uApprox (δSeq k)) θ * ψ (e2Polar 2 θ) := by
        ext θ; rw [smul_unitCircle]; ring
      rw [heq, integral_add (hint_I htr_c) (hint_I hrad_c)]
    rw [hlhs, hrhs1, hrhs2]
    linarith
  obtain ⟨A, B, hA, hB, hdom_g⟩ := exists_grad_dom_Ω
  obtain ⟨Clap, hClap0, hClap⟩ := exists_bound_lap_uApprox
  have hlim_L1 : Tendsto (fun k => ∫ x in Ω,
      (partialDeriv 0 (uApprox (δSeq k)) x * partialDeriv 0 ψ x +
       partialDeriv 1 (uApprox (δSeq k)) x * partialDeriv 1 ψ x) +
      uApprox (δSeq k) x * ψ x) atTop
      (𝓝 (∫ x in Ω, (∑ i : Fin 2, gradU i x * partialDeriv i ψ x) + u x * ψ x)) := by
    have hdom_int : Integrable (fun x : E2 =>
        2 * (A * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + B + Mψ ^ 2) + CF * Mψ)
        (volume.restrict Ω) :=
      ((((integrableOn_inv_sqrt_Ω.const_mul A).add (integrable_const B)).add
        (integrable_const (Mψ ^ 2))).const_mul 2).add (integrable_const (CF * Mψ))
    refine tendsto_integral_of_dominated_convergence _ ?_ hdom_int ?_ ?_
    · intro k
      have hc : Continuous (fun x =>
          (partialDeriv 0 (uApprox (δSeq k)) x * partialDeriv 0 ψ x +
           partialDeriv 1 (uApprox (δSeq k)) x * partialDeriv 1 ψ x) +
          uApprox (δSeq k) x * ψ x) :=
        (((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.mul
          (contDiff_partialDeriv hψ.1).continuous).add
        ((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.mul
          (contDiff_partialDeriv hψ.1).continuous)).add
        ((isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous.mul hψ.1.continuous)
      exact hc.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
      rw [Real.norm_eq_abs]
      have hev := uApprox_ev_eq_η_mul_h (δSeq_pos k) (x := x) (by linarith [hx.2, δSeq_pos k])
      rw [partialDeriv_congr_nhds hev, partialDeriv_congr_nhds hev,
        uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [hx.2, δSeq_pos k])]
      obtain ⟨hψ0, hψ1, hψ2⟩ := hψ_bd x hx.2.le
      have hz2 : ‖e2ToC x‖ ≤ 2 := by rw [e2ToC.norm_map]; exact hx.2.le
      have hu_bd : |ηRad x * h (δSeq k) x| ≤ CF := by
        rw [ηRad, abs_mul, abs_of_nonneg (η_nonneg _)]
        calc η ‖x‖ * |h (δSeq k) x| ≤ 1 * CF :=
              mul_le_mul (η_le_one _) ((Complex.abs_re_le_norm _).trans
                (norm_F_le_const (δSeq_pos k).le (δSeq_le_one k) hz2)) (abs_nonneg _) zero_le_one
          _ = CF := one_mul _
      have hg0 := hdom_g (δSeq k) ⟨(δSeq_pos k).le, δSeq_le_one k⟩ 0 x hx
      have hg1 := hdom_g (δSeq k) ⟨(δSeq_pos k).le, δSeq_le_one k⟩ 1 x hx
      have hab : ∀ a b : ℝ, |a * b| ≤ a ^ 2 + b ^ 2 := by
        intro a b; rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
      have hp0 : |partialDeriv 0 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 0 ψ x| ≤
          A * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + B + Mψ ^ 2 := by
        have h1 := hab (partialDeriv 0 (fun y => ηRad y * h (δSeq k) y) x) (partialDeriv 0 ψ x)
        have h2 : (partialDeriv 0 ψ x) ^ 2 ≤ Mψ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hψ1 2
        linarith
      have hp1 : |partialDeriv 1 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 1 ψ x| ≤
          A * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + B + Mψ ^ 2 := by
        have h1 := hab (partialDeriv 1 (fun y => ηRad y * h (δSeq k) y) x) (partialDeriv 1 ψ x)
        have h2 : (partialDeriv 1 ψ x) ^ 2 ≤ Mψ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hψ2 2
        linarith
      have huψ : |ηRad x * h (δSeq k) x * ψ x| ≤ CF * Mψ := by
        rw [abs_mul]; exact mul_le_mul hu_bd hψ0 (abs_nonneg _)
          (by unfold CF; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5), Real.pi_pos])
      calc |(partialDeriv 0 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 0 ψ x +
            partialDeriv 1 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 1 ψ x) +
            ηRad x * h (δSeq k) x * ψ x|
          ≤ |partialDeriv 0 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 0 ψ x| +
            |partialDeriv 1 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 1 ψ x| +
            |ηRad x * h (δSeq k) x * ψ x| := by
            have h1 := abs_add_le
              (partialDeriv 0 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 0 ψ x +
                partialDeriv 1 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 1 ψ x)
              (ηRad x * h (δSeq k) x * ψ x)
            have h2 := abs_add_le
              (partialDeriv 0 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 0 ψ x)
              (partialDeriv 1 (fun y => ηRad y * h (δSeq k) y) x * partialDeriv 1 ψ x)
            linarith
        _ ≤ 2 * (A * ‖(2 : ℂ) - e2ToC x‖ ^ (-(1 / 2 : ℝ)) + B + Mψ ^ 2) + CF * Mψ := by linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
      have hslit : (2 : ℂ) - e2ToC x ∈ Complex.slitPlane := by
        simpa [cShift] using cShift_sub_mem_slitPlane (δ := 0) (by rw [e2ToC.norm_map]; linarith [hx.2])
      have hlim_h : Tendsto (fun k => h (δSeq k) x) atTop (𝓝 (h 0 x)) :=
        (Complex.continuous_re.tendsto _).comp (tendsto_F_of_slit hslit)
      have hlim_u : Tendsto (fun k => uApprox (δSeq k) x) atTop (𝓝 (u x)) := by
        have heq : (fun k => uApprox (δSeq k) x) = fun k => ηRad x * h (δSeq k) x := by
          ext k; exact uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [hx.2, δSeq_pos k])
        rw [heq]; exact tendsto_const_nhds.mul hlim_h
      have hlim_g0 : Tendsto (fun k => partialDeriv 0 (uApprox (δSeq k)) x) atTop (𝓝 (gradU 0 x)) := by
        have heq : (fun k => partialDeriv 0 (uApprox (δSeq k)) x) =
            fun k => partialDeriv 0 ηRad x * h (δSeq k) x + ηRad x * (F' (δSeq k) (e2ToC x)).re := by
          ext k
          rw [partialDeriv_congr_nhds (uApprox_ev_eq_η_mul_h (δSeq_pos k) (x := x) (by linarith [hx.2, δSeq_pos k])),
            partialDeriv_η_mul_h (by linarith [hx.2, δSeq_pos k]),
            partialDeriv_h_zero (by linarith [hx.2, δSeq_pos k])]
        have hgu0 : gradU 0 x = partialDeriv 0 ηRad x * h 0 x + ηRad x * (F' 0 (e2ToC x)).re := by
          rw [gradU, show u = fun y => ηRad y * h 0 y from rfl,
            partialDeriv_η_mul_h (by simpa using hx.2), partialDeriv_h_zero (by simpa using hx.2)]
        rw [heq, hgu0]
        exact (tendsto_const_nhds.mul hlim_h).add
          (tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (tendsto_F'_of_slit hslit)))
      have hlim_g1 : Tendsto (fun k => partialDeriv 1 (uApprox (δSeq k)) x) atTop (𝓝 (gradU 1 x)) := by
        have heq : (fun k => partialDeriv 1 (uApprox (δSeq k)) x) =
            fun k => partialDeriv 1 ηRad x * h (δSeq k) x + ηRad x * -(F' (δSeq k) (e2ToC x)).im := by
          ext k
          rw [partialDeriv_congr_nhds (uApprox_ev_eq_η_mul_h (δSeq_pos k) (x := x) (by linarith [hx.2, δSeq_pos k])),
            partialDeriv_η_mul_h (by linarith [hx.2, δSeq_pos k]),
            partialDeriv_h_one (by linarith [hx.2, δSeq_pos k])]
        have hgu1 : gradU 1 x = partialDeriv 1 ηRad x * h 0 x + ηRad x * -(F' 0 (e2ToC x)).im := by
          rw [gradU, show u = fun y => ηRad y * h 0 y from rfl,
            partialDeriv_η_mul_h (by simpa using hx.2), partialDeriv_h_one (by simpa using hx.2)]
        rw [heq, hgu1]
        exact (tendsto_const_nhds.mul hlim_h).add
          (tendsto_const_nhds.mul (((Complex.continuous_im.tendsto _).comp (tendsto_F'_of_slit hslit)).neg))
      simp only [Fin.sum_univ_two]
      exact ((hlim_g0.mul tendsto_const_nhds).add (hlim_g1.mul tendsto_const_nhds)).add
        (hlim_u.mul tendsto_const_nhds)
  have hlim_L2 : Tendsto (fun k => ∫ θ in Ioc (-Real.pi) Real.pi,
      uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) * ψ ((2 : ℝ) • (unitCircle θ : E2))) atTop
      (𝓝 (∫ ω : Metric.sphere (0 : E2) 1, traceU ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere)) := by
    have hm_tr : AEStronglyMeasurable (fun ω : Metric.sphere (0 : E2) 1 =>
        traceU ω * ψ ((2 : ℝ) • (ω : E2))) (volume.toSphere (E := E2)) :=
      measurable_traceU.aestronglyMeasurable.mul
        ((hψ.1.continuous.comp (continuous_subtype_val.const_smul (2 : ℝ))).aestronglyMeasurable)
    rw [integral_toSphere_eq hm_tr, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine tendsto_integral_of_dominated_convergence (fun _ => CF * Mψ) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact (((isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous.comp
        ((continuous_subtype_val.comp continuous_unitCircle).const_smul (2 : ℝ))).mul
        (hψ.1.continuous.comp ((continuous_subtype_val.comp continuous_unitCircle).const_smul (2 : ℝ)))).aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      rw [Real.norm_eq_abs, abs_mul]
      have hnorm2 : ‖(2 : ℝ) • (unitCircle θ : E2)‖ = 2 := by
        rw [smul_unitCircle, norm_e2Polar, abs_of_pos (by norm_num)]
      rw [uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [δSeq_pos k]), ηRad,
        η_one_of_ge (by linarith), one_mul]
      have hz2 : ‖e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ≤ 2 := by rw [e2ToC.norm_map, hnorm2]
      exact mul_le_mul ((Complex.abs_re_le_norm _).trans (norm_F_le_const (δSeq_pos k).le (δSeq_le_one k) hz2))
        (hψ_bd _ hnorm2.le).1 (abs_nonneg _)
        (by unfold CF; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5), Real.pi_pos])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_zero_Ioc] with θ hθ hne
      have hslit := two_sub_circle_mem_slitPlane hθ hne
      have hnorm2 : ‖(2 : ℝ) • (unitCircle θ : E2)‖ = 2 := by
        rw [smul_unitCircle, norm_e2Polar, abs_of_pos (by norm_num)]
      have hlim_tr : Tendsto (fun k => uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2))) atTop
          (𝓝 (traceU (unitCircle θ))) := by
        have heq : (fun k => uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2))) =
            fun k => h (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) := by
          ext k
          rw [uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [δSeq_pos k]), ηRad,
            η_one_of_ge (by linarith), one_mul]
        rw [heq]
        exact (Complex.continuous_re.tendsto _).comp (tendsto_F_of_slit hslit)
      exact hlim_tr.mul tendsto_const_nhds
  have hlim_R1 : Tendsto (fun k => ∫ x in Ω, (-lap2 (uApprox (δSeq k)) x + uApprox (δSeq k) x) * ψ x)
      atTop (𝓝 (∫ x in Ω, fData x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (Clap + CF) * Mψ) ?_ (integrable_const _) ?_ ?_
    · intro k
      have hc : Continuous (fun x => (-lap2 (uApprox (δSeq k)) x + uApprox (δSeq k) x) * ψ x) :=
        ((((contDiff_partialDeriv (contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1)).continuous.add
          (contDiff_partialDeriv (contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1)).continuous).neg).add
          (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous).mul hψ.1.continuous
      exact hc.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hlap_eq : lap2 (uApprox (δSeq k)) x = lap2 (fun y => ηRad y * h (δSeq k) y) x := by
        unfold lap2
        have hp_ev : ∀ i : Fin 2, partialDeriv i (uApprox (δSeq k)) =ᶠ[𝓝 x]
            partialDeriv i (fun y => ηRad y * h (δSeq k) y) := fun i => by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖x‖ < 2 + δSeq k / 4 by linarith [hx.2, δSeq_pos k])] with y hy
          exact partialDeriv_congr_nhds (uApprox_ev_eq_η_mul_h (δSeq_pos k) hy)
        rw [partialDeriv_congr_nhds (hp_ev 0), partialDeriv_congr_nhds (hp_ev 1)]
      rw [hlap_eq, uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [hx.2, δSeq_pos k])]
      have hz2 : ‖e2ToC x‖ ≤ 2 := by rw [e2ToC.norm_map]; exact hx.2.le
      have hl_bd := hClap (δSeq k) ⟨(δSeq_pos k).le, δSeq_le_one k⟩ x hx
      have hu_bd : |ηRad x * h (δSeq k) x| ≤ CF := by
        rw [ηRad, abs_mul, abs_of_nonneg (η_nonneg _)]
        calc η ‖x‖ * |h (δSeq k) x| ≤ 1 * CF :=
              mul_le_mul (η_le_one _) ((Complex.abs_re_le_norm _).trans
                (norm_F_le_const (δSeq_pos k).le (δSeq_le_one k) hz2)) (abs_nonneg _) zero_le_one
          _ = CF := one_mul _
      have hsum_bd : |-lap2 (fun y => ηRad y * h (δSeq k) y) x + ηRad x * h (δSeq k) x| ≤ Clap + CF := by
        calc |-lap2 (fun y => ηRad y * h (δSeq k) y) x + ηRad x * h (δSeq k) x|
            ≤ |-lap2 (fun y => ηRad y * h (δSeq k) y) x| + |ηRad x * h (δSeq k) x| := abs_add_le _ _
          _ = |lap2 (fun y => ηRad y * h (δSeq k) y) x| + |ηRad x * h (δSeq k) x| := by rw [abs_neg]
          _ ≤ Clap + CF := add_le_add hl_bd hu_bd
      exact mul_le_mul hsum_bd (hψ_bd x hx.2.le).1 (abs_nonneg _)
        (by unfold CF; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5), Real.pi_pos])
    · filter_upwards [ae_restrict_mem measurableSet_Ω] with x hx
      have hslit : (2 : ℂ) - e2ToC x ∈ Complex.slitPlane := by
        simpa [cShift] using cShift_sub_mem_slitPlane (δ := 0) (by rw [e2ToC.norm_map]; linarith [hx.2])
      have hlim_h : Tendsto (fun k => h (δSeq k) x) atTop (𝓝 (h 0 x)) :=
        (Complex.continuous_re.tendsto _).comp (tendsto_F_of_slit hslit)
      have hlim_u : Tendsto (fun k => uApprox (δSeq k) x) atTop (𝓝 (u x)) := by
        have heq : (fun k => uApprox (δSeq k) x) = fun k => ηRad x * h (δSeq k) x := by
          ext k; exact uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [hx.2, δSeq_pos k])
        rw [heq]; exact tendsto_const_nhds.mul hlim_h
      have hlim_lap : Tendsto (fun k => lap2 (uApprox (δSeq k)) x) atTop (𝓝 (lapU x)) := by
        have heq : (fun k => lap2 (uApprox (δSeq k)) x) =
            fun k => lap2 ηRad x * h (δSeq k) x +
              2 * (partialDeriv 0 ηRad x * (F' (δSeq k) (e2ToC x)).re +
                   partialDeriv 1 ηRad x * -(F' (δSeq k) (e2ToC x)).im) := by
          ext k
          have hp_ev : ∀ i : Fin 2, partialDeriv i (uApprox (δSeq k)) =ᶠ[𝓝 x]
              partialDeriv i (fun y => ηRad y * h (δSeq k) y) := fun i => by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
              (show ‖x‖ < 2 + δSeq k / 4 by linarith [hx.2, δSeq_pos k])] with y hy
            exact partialDeriv_congr_nhds (uApprox_ev_eq_η_mul_h (δSeq_pos k) hy)
          have h1 : lap2 (uApprox (δSeq k)) x = lap2 (fun y => ηRad y * h (δSeq k) y) x := by
            unfold lap2; rw [partialDeriv_congr_nhds (hp_ev 0), partialDeriv_congr_nhds (hp_ev 1)]
          rw [h1, lap2_η_mul_h (by linarith [hx.2, δSeq_pos k]),
            partialDeriv_h_zero (by linarith [hx.2, δSeq_pos k]),
            partialDeriv_h_one (by linarith [hx.2, δSeq_pos k])]
        have hlap0 : lapU x = lap2 ηRad x * h 0 x +
            2 * (partialDeriv 0 ηRad x * (F' 0 (e2ToC x)).re +
                 partialDeriv 1 ηRad x * -(F' 0 (e2ToC x)).im) := by
          rw [lapU, show u = fun y => ηRad y * h 0 y from rfl,
            lap2_η_mul_h (by simpa using hx.2),
            partialDeriv_h_zero (by simpa using hx.2), partialDeriv_h_one (by simpa using hx.2)]
        rw [heq, hlap0]
        exact (tendsto_const_nhds.mul hlim_h).add (tendsto_const_nhds.mul
          ((tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (tendsto_F'_of_slit hslit))).add
           (tendsto_const_nhds.mul (((Complex.continuous_im.tendsto _).comp (tendsto_F'_of_slit hslit)).neg))))
      exact (hlim_lap.neg.add hlim_u).mul tendsto_const_nhds
  have hlim_R2 : Tendsto (fun k => ∫ θ in Ioc (-Real.pi) Real.pi,
      (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) + radialDerivAt2 (uApprox (δSeq k)) θ) *
        ψ ((2 : ℝ) • (unitCircle θ : E2))) atTop
      (𝓝 (∫ ω : Metric.sphere (0 : E2) 1, gData ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere)) := by
    have hm_g : AEStronglyMeasurable (fun ω : Metric.sphere (0 : E2) 1 =>
        gData ω * ψ ((2 : ℝ) • (ω : E2))) (volume.toSphere (E := E2)) :=
      measurable_gData.aestronglyMeasurable.mul
        ((hψ.1.continuous.comp (continuous_subtype_val.const_smul (2 : ℝ))).aestronglyMeasurable)
    rw [integral_toSphere_eq hm_g, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hdom_int : IntegrableOn (fun θ : ℝ =>
        (CF + 32 * ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2 + 1) * Mψ)
        (Ioc (-Real.pi) Real.pi) volume :=
      ((((integrable_const CF).add (integrableOn_inv_sqrt_circle.const_mul 32)).add
        (integrable_const (2 * CL ^ 2))).add (integrable_const 1)).mul_const Mψ
    refine tendsto_integral_of_dominated_convergence _ ?_ hdom_int ?_ ?_
    · intro k
      have hc : Continuous (fun θ =>
          (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) + radialDerivAt2 (uApprox (δSeq k)) θ) *
            ψ ((2 : ℝ) • (unitCircle θ : E2))) := by
        have h1 : Continuous (fun θ => uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2))) :=
          (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1.continuous.comp
            ((continuous_subtype_val.comp continuous_unitCircle).const_smul (2 : ℝ))
        have h2 : Continuous (fun θ => radialDerivAt2 (uApprox (δSeq k)) θ) :=
          (Real.continuous_cos.mul ((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.comp
            (continuous_e2Polar.comp (continuous_const.prodMk continuous_id)))).add
          (Real.continuous_sin.mul ((contDiff_partialDeriv (isSmoothZeroNearInner_uApprox (δSeq_pos k)).1).continuous.comp
            (continuous_e2Polar.comp (continuous_const.prodMk continuous_id))))
        have h3 : Continuous (fun θ => ψ ((2 : ℝ) • (unitCircle θ : E2))) :=
          hψ.1.continuous.comp ((continuous_subtype_val.comp continuous_unitCircle).const_smul (2 : ℝ))
        exact (h1.add h2).mul h3
      exact hc.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_zero_Ioc] with θ hθ hne
      rw [Real.norm_eq_abs, abs_mul, radialDerivAt2_uApprox (δSeq_pos k)]
      have hnorm2 : ‖(2 : ℝ) • (unitCircle θ : E2)‖ = 2 := by
        rw [smul_unitCircle, norm_e2Polar, abs_of_pos (by norm_num)]
      rw [uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [δSeq_pos k]), ηRad,
        η_one_of_ge (by linarith), one_mul]
      have hz2 : ‖e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ≤ 2 := by rw [e2ToC.norm_map, hnorm2]
      have hzne : e2ToC ((2 : ℝ) • (unitCircle θ : E2)) ≠ 2 := by
        intro heq
        have hge := norm_two_sub_circle_ge (Ioc_subset_Icc_self hθ)
        rw [heq, sub_self, norm_zero] at hge
        linarith [mul_pos (show 0 < 2 / Real.pi by positivity) (abs_pos.mpr hne)]
      have hnorm_ω : ‖e2ToC (unitCircle θ : E2)‖ = 1 := by
        rw [e2ToC.norm_map, unitCircle_val, norm_e2Polar, abs_one]
      have h1 : |h (δSeq k) ((2 : ℝ) • (unitCircle θ : E2))| ≤ CF :=
        (Complex.abs_re_le_norm _).trans (norm_F_le_const (δSeq_pos k).le (δSeq_le_one k) hz2)
      have h2 : |(F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re| ≤
          32 * ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2 + 1 := by
        have ha : |(F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re| ≤
            ‖F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2)))‖ := by
          calc _ ≤ ‖F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)‖ :=
                Complex.abs_re_le_norm _
            _ = ‖F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2)))‖ := by rw [norm_mul, hnorm_ω, mul_one]
        have hsq := norm_F'_sq_le (δSeq_pos k).le (δSeq_le_one k) hz2 hzne
        have hle_sq : ‖F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2)))‖ ≤
            ‖F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2)))‖ ^ 2 + 1 := by
          nlinarith [sq_nonneg (‖F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2)))‖ - 1)]
        linarith
      have hsum : |h (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) +
          (F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re| ≤
          CF + 32 * ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ)) + 2 * CL ^ 2 + 1 :=
        (abs_add_le _ _).trans (by linarith)
      exact mul_le_mul hsum (hψ_bd _ hnorm2.le).1 (abs_nonneg _)
        (by
          have : 0 ≤ CF := by unfold CF; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5), Real.pi_pos]
          have : 0 ≤ ‖(2 : ℂ) - e2ToC ((2 : ℝ) • (unitCircle θ : E2))‖ ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_nonneg (norm_nonneg _) _
          positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_ne_zero_Ioc] with θ hθ hne
      have hslit := two_sub_circle_mem_slitPlane hθ hne
      have hnorm2 : ‖(2 : ℝ) • (unitCircle θ : E2)‖ = 2 := by
        rw [smul_unitCircle, norm_e2Polar, abs_of_pos (by norm_num)]
      have heq : (fun k => (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) +
            radialDerivAt2 (uApprox (δSeq k)) θ) * ψ ((2 : ℝ) • (unitCircle θ : E2))) =
          fun k => (h (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) +
            (F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re) *
            ψ ((2 : ℝ) • (unitCircle θ : E2)) := by
        ext k
        rw [radialDerivAt2_uApprox (δSeq_pos k),
          uApprox_eq_η_mul_h_of_le (δSeq_pos k) (by linarith [δSeq_pos k]), ηRad,
          η_one_of_ge (by linarith), one_mul]
      rw [heq]
      have hlim1 : Tendsto (fun k => h (δSeq k) ((2 : ℝ) • (unitCircle θ : E2))) atTop
          (𝓝 (traceU (unitCircle θ))) :=
        (Complex.continuous_re.tendsto _).comp (tendsto_F_of_slit hslit)
      have hlim2 : Tendsto (fun k => (F' (δSeq k) (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) *
            e2ToC (unitCircle θ : E2)).re) atTop
          (𝓝 ((F' 0 (e2ToC ((2 : ℝ) • (unitCircle θ : E2))) * e2ToC (unitCircle θ : E2)).re)) :=
        (Complex.continuous_re.tendsto _).comp ((tendsto_F'_of_slit hslit).mul tendsto_const_nhds)
      exact (hlim1.add hlim2).mul tendsto_const_nhds
  have hLHS : Tendsto (fun k =>
      (∫ x in Ω, (partialDeriv 0 (uApprox (δSeq k)) x * partialDeriv 0 ψ x +
          partialDeriv 1 (uApprox (δSeq k)) x * partialDeriv 1 ψ x) +
          uApprox (δSeq k) x * ψ x) +
        2 * (∫ θ in Ioc (-Real.pi) Real.pi,
          uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) * ψ ((2 : ℝ) • (unitCircle θ : E2)))) atTop
      (𝓝 ((∫ x in Ω, (∑ i : Fin 2, gradU i x * partialDeriv i ψ x) + u x * ψ x) +
        (2 : ℝ) ^ (2 - 1) * (∫ ω : Metric.sphere (0 : E2) 1,
          traceU ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere))) := by
    simpa using hlim_L1.add (tendsto_const_nhds.mul hlim_L2)
  have hRHS : Tendsto (fun k =>
      (∫ x in Ω, (-lap2 (uApprox (δSeq k)) x + uApprox (δSeq k) x) * ψ x) +
        2 * (∫ θ in Ioc (-Real.pi) Real.pi,
          (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) + radialDerivAt2 (uApprox (δSeq k)) θ) *
            ψ ((2 : ℝ) • (unitCircle θ : E2)))) atTop
      (𝓝 ((∫ x in Ω, fData x * ψ x) +
        (2 : ℝ) ^ (2 - 1) * (∫ ω : Metric.sphere (0 : E2) 1,
          gData ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere))) := by
    simpa using hlim_R1.add (tendsto_const_nhds.mul hlim_R2)
  have heq_seq : (fun k =>
      (∫ x in Ω, (partialDeriv 0 (uApprox (δSeq k)) x * partialDeriv 0 ψ x +
          partialDeriv 1 (uApprox (δSeq k)) x * partialDeriv 1 ψ x) +
          uApprox (δSeq k) x * ψ x) +
        2 * (∫ θ in Ioc (-Real.pi) Real.pi,
          uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) * ψ ((2 : ℝ) • (unitCircle θ : E2)))) =
      fun k =>
      (∫ x in Ω, (-lap2 (uApprox (δSeq k)) x + uApprox (δSeq k) x) * ψ x) +
        2 * (∫ θ in Ioc (-Real.pi) Real.pi,
          (uApprox (δSeq k) ((2 : ℝ) • (unitCircle θ : E2)) + radialDerivAt2 (uApprox (δSeq k)) θ) *
            ψ ((2 : ℝ) • (unitCircle θ : E2))) := funext hgreen_k
  rw [heq_seq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Full weak solution verification by extending `weak_identity_smooth` to all `H¹_{Γ₀}(Ω)` via Cauchy–Schwarz. -/
private lemma isWeakSolution_u : IsWeakSolution 1 2 fData gData u gradU traceU := by
  refine ⟨inH1ZeroInner_u, ?_⟩
  intro φ gradφ traceφ hφ
  obtain ⟨hφ_L2, hφ_grad, hφ_tr, hφ_approx⟩ := hφ
  set L := ((∫ x in Ω, (∑ i : Fin 2, gradU i x * gradφ i x) + u x * φ x) +
      (2 : ℝ) ^ (2 - 1) * (∫ ω : Metric.sphere (0 : E2) 1, traceU ω * traceφ ω ∂volume.toSphere)) -
    ((∫ x in Ω, fData x * φ x) +
      (2 : ℝ) ^ (2 - 1) * (∫ ω : Metric.sphere (0 : E2) 1, gData ω * traceφ ω ∂volume.toSphere))
  suffices hL0 : L = 0 by linarith
  set M := Real.sqrt (∫ x in Ω, (gradU 0 x) ^ 2) +
           Real.sqrt (∫ x in Ω, (gradU 1 x) ^ 2) +
           Real.sqrt (∫ x in Ω, (u x) ^ 2) +
           Real.sqrt (∫ x in Ω, (fData x) ^ 2) +
           2 * Real.sqrt (∫ ω, (traceU ω) ^ 2 ∂volume.toSphere) +
           2 * Real.sqrt (∫ ω, (gData ω) ^ 2 ∂volume.toSphere)
  have hM_nn : 0 ≤ M := by positivity
  have hbound : ∀ ε > 0, |L| ≤ M * Real.sqrt ε := by
    intro ε hε
    obtain ⟨ψ, hψ_sm, hε_u, hε_g, hε_tr⟩ := hφ_approx ε hε
    have hψ_id := weak_identity_smooth hψ_sm
    have hK : IsCompact (Metric.closedBall (0 : E2) 2) := isCompact_closedBall 0 2
    have hmemLp_cont_Ω : ∀ {v : E2 → ℝ}, Continuous v → MemLp v 2 (volume.restrict Ω) := by
      intro v hv
      rw [memLp_two_iff_integrable_sq hv.aestronglyMeasurable]
      exact ((hv.pow 2).continuousOn.integrableOn_compact hK).mono_set
        (Ω_subset_ball.trans Metric.ball_subset_closedBall)
    have hψ_L2 : MemLp ψ 2 (volume.restrict Ω) := hmemLp_cont_Ω hψ_sm.1.continuous
    have hψ0_L2 : MemLp (partialDeriv 0 ψ) 2 (volume.restrict Ω) :=
      hmemLp_cont_Ω (contDiff_partialDeriv hψ_sm.1).continuous
    have hψ1_L2 : MemLp (partialDeriv 1 ψ) 2 (volume.restrict Ω) :=
      hmemLp_cont_Ω (contDiff_partialDeriv hψ_sm.1).continuous
    have hψ_tr_L2 : MemLp (fun ω : Metric.sphere (0 : E2) 1 => ψ ((2 : ℝ) • (ω : E2))) 2
        (volume.toSphere (E := E2)) := by
      have hc : Continuous (fun ω : Metric.sphere (0 : E2) 1 => ψ ((2 : ℝ) • (ω : E2))) :=
        hψ_sm.1.continuous.comp (continuous_subtype_val.const_smul (2 : ℝ))
      rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
      exact (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcs_pair : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {a b c : α → ℝ},
        MemLp a 2 μ → MemLp b 2 μ → MemLp c 2 μ →
        (∫ x, (c x - b x) ^ 2 ∂μ) < ε →
        |∫ x, a x * b x ∂μ - ∫ x, a x * c x ∂μ| ≤
          Real.sqrt (∫ x, (a x) ^ 2 ∂μ) * Real.sqrt ε := by
      intro α _ μ a b c ha hb hc hlt
      have hab := memLp_two_mul_integrable ha hb
      have hac := memLp_two_mul_integrable ha hc
      rw [← integral_sub hab hac]
      have heq : (fun x => a x * b x - a x * c x) = fun x => -(a x * (c x - b x)) := by
        ext x; ring
      rw [heq, integral_neg, abs_neg]
      have h1 := cauchy_schwarz_integral
        ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha)
        ((memLp_two_iff_integrable_sq (hc.sub hb).aestronglyMeasurable).mp (hc.sub hb))
        (memLp_two_mul_integrable ha (hc.sub hb))
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlt.le) (Real.sqrt_nonneg _))
    have hL_split : L =
        ((∫ x in Ω, gradU 0 x * gradφ 0 x) - (∫ x in Ω, gradU 0 x * partialDeriv 0 ψ x)) +
        ((∫ x in Ω, gradU 1 x * gradφ 1 x) - (∫ x in Ω, gradU 1 x * partialDeriv 1 ψ x)) +
        ((∫ x in Ω, u x * φ x) - (∫ x in Ω, u x * ψ x)) -
        ((∫ x in Ω, fData x * φ x) - (∫ x in Ω, fData x * ψ x)) +
        2 * ((∫ ω, traceU ω * traceφ ω ∂volume.toSphere) -
             (∫ ω, traceU ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere)) -
        2 * ((∫ ω, gData ω * traceφ ω ∂volume.toSphere) -
             (∫ ω, gData ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere)) := by
      have hi1 : ∫ x in Ω, (∑ i : Fin 2, gradU i x * gradφ i x) + u x * φ x =
          (∫ x in Ω, gradU 0 x * gradφ 0 x) + (∫ x in Ω, gradU 1 x * gradφ 1 x) +
          (∫ x in Ω, u x * φ x) := by
        simp only [Fin.sum_univ_two]
        have h01 : Integrable (fun x => gradU 0 x * gradφ 0 x + gradU 1 x * gradφ 1 x)
            (volume.restrict Ω) :=
          (memLp_two_mul_integrable (memLp_gradU 0) (hφ_grad 0).1).add
            (memLp_two_mul_integrable (memLp_gradU 1) (hφ_grad 1).1)
        rw [integral_add h01 (memLp_two_mul_integrable memLp_u hφ_L2),
          integral_add (memLp_two_mul_integrable (memLp_gradU 0) (hφ_grad 0).1)
            (memLp_two_mul_integrable (memLp_gradU 1) (hφ_grad 1).1)]
      have hi2 : ∫ x in Ω, (∑ i : Fin 2, gradU i x * partialDeriv i ψ x) + u x * ψ x =
          (∫ x in Ω, gradU 0 x * partialDeriv 0 ψ x) + (∫ x in Ω, gradU 1 x * partialDeriv 1 ψ x) +
          (∫ x in Ω, u x * ψ x) := by
        simp only [Fin.sum_univ_two]
        have h01 : Integrable (fun x => gradU 0 x * partialDeriv 0 ψ x + gradU 1 x * partialDeriv 1 ψ x)
            (volume.restrict Ω) :=
          (memLp_two_mul_integrable (memLp_gradU 0) hψ0_L2).add
            (memLp_two_mul_integrable (memLp_gradU 1) hψ1_L2)
        rw [integral_add h01 (memLp_two_mul_integrable memLp_u hψ_L2),
          integral_add (memLp_two_mul_integrable (memLp_gradU 0) hψ0_L2)
            (memLp_two_mul_integrable (memLp_gradU 1) hψ1_L2)]
      simp only [L]
      rw [hi1]
      rw [hi2] at hψ_id
      norm_num at hψ_id ⊢
      linarith
    have hb0 := hcs_pair (memLp_gradU 0) (hφ_grad 0).1 hψ0_L2 (hε_g 0)
    have hb1 := hcs_pair (memLp_gradU 1) (hφ_grad 1).1 hψ1_L2 (hε_g 1)
    have hbu := hcs_pair memLp_u hφ_L2 hψ_L2 hε_u
    have hbf := hcs_pair memLp_fData hφ_L2 hψ_L2 hε_u
    have hbtr := hcs_pair memLp_traceU hφ_tr hψ_tr_L2 hε_tr
    have hbg := hcs_pair memLp_gData hφ_tr hψ_tr_L2 hε_tr
    have htri : ∀ a b c d e f : ℝ,
        |a + b + c - d + 2 * e - 2 * f| ≤ |a| + |b| + |c| + |d| + 2 * |e| + 2 * |f| := by
      intro a b c d e f
      have h1 := abs_sub (a + b + c - d + 2 * e) (2 * f)
      have h2 := abs_add_le (a + b + c - d) (2 * e)
      have h3 := abs_sub (a + b + c) d
      have h4 := abs_add_le (a + b) c
      have h5 := abs_add_le a b
      have h2e : |2 * e| = 2 * |e| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2f : |2 * f| = 2 * |f| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h1 := htri
      ((∫ x in Ω, gradU 0 x * gradφ 0 x) - (∫ x in Ω, gradU 0 x * partialDeriv 0 ψ x))
      ((∫ x in Ω, gradU 1 x * gradφ 1 x) - (∫ x in Ω, gradU 1 x * partialDeriv 1 ψ x))
      ((∫ x in Ω, u x * φ x) - (∫ x in Ω, u x * ψ x))
      ((∫ x in Ω, fData x * φ x) - (∫ x in Ω, fData x * ψ x))
      ((∫ ω, traceU ω * traceφ ω ∂volume.toSphere) -
        (∫ ω, traceU ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere))
      ((∫ ω, gData ω * traceφ ω ∂volume.toSphere) -
        (∫ ω, gData ω * ψ ((2 : ℝ) • (ω : E2)) ∂volume.toSphere))
    rw [← hL_split] at h1
    simp only [M]
    linarith
  by_contra hne
  have hpos : 0 < |L| := abs_pos.mpr hne
  set ε := (|L| / (2 * (M + 1))) ^ 2
  have hε : 0 < ε := by positivity
  have hlt := hbound ε hε
  have hsqrt : Real.sqrt ε = |L| / (2 * (M + 1)) :=
    Real.sqrt_sq (by positivity)
  rw [hsqrt] at hlt
  have h1 : M * (|L| / (2 * (M + 1))) < |L| := by
    have hMlt : M < 2 * (M + 1) := by linarith
    have : M * |L| < (2 * (M + 1)) * |L| := mul_lt_mul_of_pos_right hMlt hpos
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-! ### Section 5: Disproof of `InH2 Ω u` via Disjoint Dyadic Rectangles -/

private noncomputable def bump1D (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t))

private lemma contDiff_bump1D : ContDiff ℝ (⊤ : ℕ∞) bump1D :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump1D_le_one (t : ℝ) : bump1D t ≤ 1 := by
  unfold bump1D
  calc Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t))
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma bump1D_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : bump1D t = 0 := by
  unfold bump1D
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma bump1D_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : bump1D t = 0 := by
  unfold bump1D
  rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (1 - t)) (by linarith), mul_zero]

private lemma bump1D_one_of_mem {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) : bump1D t = 1 := by
  unfold bump1D
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private noncomputable def dyadicA (k : ℕ) : ℝ := 2 - (2 : ℝ)⁻¹ ^ k
private noncomputable def dyadicS (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)

private lemma dyadicS_pos (k : ℕ) : 0 < dyadicS k := by unfold dyadicS; positivity

private lemma dyadicA_add_S (k : ℕ) : dyadicA k + dyadicS k = 2 - (2 : ℝ)⁻¹ ^ (k + 1) := by
  unfold dyadicA dyadicS
  rw [pow_succ]
  ring

private noncomputable def dyadicBox (k : ℕ) : Set E2 :=
  e2ToR2 ⁻¹' (Icc (dyadicA k) (dyadicA k + dyadicS k) ×ˢ Icc (-dyadicS k / 2) (dyadicS k / 2))

private lemma dyadicBox_subset_outer {k : ℕ} (hk : 3 ≤ k) {x : E2} (hx : x ∈ dyadicBox k) :
    5 / 3 < ‖x‖ ∧ ‖x‖ < 2 := by
  change (x 0, x 1) ∈ Icc (dyadicA k) (dyadicA k + dyadicS k) ×ˢ Icc (-dyadicS k / 2) (dyadicS k / 2) at hx
  have hx0_lo : dyadicA k ≤ x 0 := hx.1.1
  have hx0_hi : x 0 ≤ dyadicA k + dyadicS k := hx.1.2
  have hx1_lo : -dyadicS k / 2 ≤ x 1 := hx.2.1
  have hx1_hi : x 1 ≤ dyadicS k / 2 := hx.2.2
  have hpow3 : (2 : ℝ)⁻¹ ^ k ≤ (1 / 8 : ℝ) := by
    calc (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 8 := by norm_num
  have hS_le : dyadicS k ≤ (1 / 16 : ℝ) := by
    unfold dyadicS; rw [pow_succ]; linarith
  have hS_pos : 0 < dyadicS k := dyadicS_pos k
  have hx0_gt : (5 / 3 : ℝ) < x 0 := by unfold dyadicA at hx0_lo; linarith
  constructor
  · exact lt_of_lt_of_le hx0_gt ((le_abs_self (x 0)).trans (abs_coord_le_norm x 0))
  · have hsq : ‖x‖ ^ 2 < 4 := by
      rw [← r2ToE2_coords x, norm_r2ToE2_sq]
      have hx0_pos : 0 ≤ x 0 := by linarith
      have hx0_bound : x 0 ≤ 2 - dyadicS k := by
        rw [dyadicA_add_S] at hx0_hi; unfold dyadicS; exact hx0_hi
      have h0sq : (x 0) ^ 2 ≤ (2 - dyadicS k) ^ 2 := by nlinarith
      have h1sq : (x 1) ^ 2 ≤ (dyadicS k / 2) ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg x]

private lemma dyadicBox_subset_Ω {k : ℕ} (hk : 3 ≤ k) : dyadicBox k ⊆ Ω := by
  intro x hx
  have h := dyadicBox_subset_outer hk hx
  exact ⟨by linarith [h.1], h.2⟩

private noncomputable def dyadicBump (k : ℕ) (x : E2) : ℝ :=
  (2 : ℝ) ^ k * bump1D ((x 0 - dyadicA k) / dyadicS k) *
    bump1D ((x 1 + dyadicS k / 2) / dyadicS k)

private lemma contDiff_dyadicBump (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (dyadicBump k) := by
  have hcoord0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => x 0) :=
    Complex.reCLM.contDiff.comp e2ToC.toContinuousLinearEquiv.contDiff
  have hcoord1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => x 1) :=
    Complex.imCLM.contDiff.comp e2ToC.toContinuousLinearEquiv.contDiff
  exact (contDiff_const.mul (contDiff_bump1D.comp ((hcoord0.sub contDiff_const).div_const _))).mul
    (contDiff_bump1D.comp ((hcoord1.add contDiff_const).div_const _))

private lemma dyadicBump_nonneg (k : ℕ) (x : E2) : 0 ≤ dyadicBump k x := by
  unfold dyadicBump
  exact mul_nonneg (mul_nonneg (by positivity) (bump1D_nonneg _)) (bump1D_nonneg _)

private lemma dyadicBump_zero_of_not_mem (k : ℕ) {x : E2} (hx : x ∉ dyadicBox k) :
    dyadicBump k x = 0 := by
  unfold dyadicBump
  have hS : 0 < dyadicS k := dyadicS_pos k
  by_contra hne
  apply hx
  have h1 : bump1D ((x 0 - dyadicA k) / dyadicS k) ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have h2 : bump1D ((x 1 + dyadicS k / 2) / dyadicS k) ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have ht0_gt : 0 < (x 0 - dyadicA k) / dyadicS k := by
    by_contra hle; push Not at hle; exact h1 (bump1D_zero_of_le_zero hle)
  have ht0_lt : (x 0 - dyadicA k) / dyadicS k < 1 := by
    by_contra hge; push Not at hge; exact h1 (bump1D_zero_of_one_le hge)
  have ht1_gt : 0 < (x 1 + dyadicS k / 2) / dyadicS k := by
    by_contra hle; push Not at hle; exact h2 (bump1D_zero_of_le_zero hle)
  have ht1_lt : (x 1 + dyadicS k / 2) / dyadicS k < 1 := by
    by_contra hge; push Not at hge; exact h2 (bump1D_zero_of_one_le hge)
  rw [div_pos_iff_of_pos_right hS] at ht0_gt ht1_gt
  rw [div_lt_one hS] at ht0_lt ht1_lt
  change (x 0, x 1) ∈ Icc (dyadicA k) (dyadicA k + dyadicS k) ×ˢ Icc (-dyadicS k / 2) (dyadicS k / 2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma dyadicBump_support_open_x0 (k : ℕ) {x : E2} (hx : dyadicBump k x ≠ 0) :
    dyadicA k < x 0 ∧ x 0 < dyadicA k + dyadicS k := by
  have hS : 0 < dyadicS k := dyadicS_pos k
  have h1 : bump1D ((x 0 - dyadicA k) / dyadicS k) ≠ 0 := by
    intro h0; exact hx (by simp [dyadicBump, h0])
  have ht0_gt : 0 < (x 0 - dyadicA k) / dyadicS k := by
    by_contra hle; push Not at hle; exact h1 (bump1D_zero_of_le_zero hle)
  have ht0_lt : (x 0 - dyadicA k) / dyadicS k < 1 := by
    by_contra hge; push Not at hge; exact h1 (bump1D_zero_of_one_le hge)
  rw [div_pos_iff_of_pos_right hS] at ht0_gt
  rw [div_lt_one hS] at ht0_lt
  exact ⟨by linarith, by linarith⟩

private lemma isTestFunction_dyadicBump {k : ℕ} (hk : 3 ≤ k) :
    IsTestFunction Ω (dyadicBump k) := by
  have hbox_closed : IsClosed (dyadicBox k) :=
    (isClosed_Icc.prod isClosed_Icc).preimage
      (Complex.equivRealProdCLM.continuous.comp e2ToC.continuous)
  have hsub : tsupport (dyadicBump k) ⊆ dyadicBox k :=
    closure_minimal (fun x hx => by
      by_contra hnot; exact hx (dyadicBump_zero_of_not_mem k hnot)) hbox_closed
  have hbox_compact : IsCompact (dyadicBox k) := by
    have heq : dyadicBox k =
        r2ToE2 '' (Icc (dyadicA k) (dyadicA k + dyadicS k) ×ˢ Icc (-dyadicS k / 2) (dyadicS k / 2)) := by
      ext x
      constructor
      · intro hx; exact ⟨(x 0, x 1), hx, r2ToE2_coords x⟩
      · rintro ⟨⟨a, b⟩, hp, rfl⟩
        exact ⟨by simpa [e2ToR2_apply, r2ToE2_apply_zero] using hp.1,
               by simpa [e2ToR2_apply, r2ToE2_apply_one] using hp.2⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image continuous_r2ToE2
  refine ⟨contDiff_dyadicBump k, ?_, hsub.trans (dyadicBox_subset_Ω hk)⟩
  exact HasCompactSupport.of_support_subset_isCompact hbox_compact ((subset_tsupport _).trans hsub)

private lemma dyadicBump_disjoint {k m : ℕ} (hkm : k ≠ m) (x : E2) :
    dyadicBump k x * dyadicBump m x = 0 := by
  by_contra hne
  have hk : dyadicBump k x ≠ 0 := left_ne_zero_of_mul hne
  have hm : dyadicBump m x ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨hk1, hk2⟩ := dyadicBump_support_open_x0 k hk
  obtain ⟨hm1, hm2⟩ := dyadicBump_support_open_x0 m hm
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have hle : dyadicA k + dyadicS k ≤ dyadicA m := by
      rw [dyadicA_add_S]; unfold dyadicA
      have : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
      linarith
    linarith
  · have hle : dyadicA m + dyadicS m ≤ dyadicA k := by
      rw [dyadicA_add_S]; unfold dyadicA
      have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      linarith
    linarith

private lemma partialDeriv_00_u_outer {x : E2} (h53 : 5 / 3 < ‖x‖) (h2 : ‖x‖ < 2) :
    partialDeriv 0 (partialDeriv 0 u) x = (2 - x 0) / ((2 - x 0) ^ 2 + (x 1) ^ 2) := by
  have hev : u =ᶠ[𝓝 x] h 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h53] with y hy
    rw [u, ηRad, η_one_of_ge hy.le, one_mul]
  have hevp : partialDeriv 0 u =ᶠ[𝓝 x] partialDeriv 0 (h 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h53] with y hy
    have hy_ev : u =ᶠ[𝓝 y] h 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      rw [u, ηRad, η_one_of_ge hz.le, one_mul]
    exact partialDeriv_congr_nhds hy_ev
  rw [partialDeriv_congr_nhds hevp, partialDeriv_h_00 (by simpa using h2), F'', cShift]
  simp only [add_zero, Complex.ofReal_ofNat, Complex.inv_re, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, e2ToC_apply_re,
    e2ToC_apply_im, zero_sub, neg_mul, mul_neg, neg_neg]
  ring

private lemma integral_dyadicBump_sq_le {k : ℕ} (hk : 3 ≤ k) :
    ∫ x in Ω, (dyadicBump k x) ^ 2 ≤ 1 / 4 := by
  set R := e2ToR2 ⁻¹' (Ioc (dyadicA k) (dyadicA k + dyadicS k) ×ˢ Ioc (-dyadicS k / 2) (dyadicS k / 2))
  have hS : 0 < dyadicS k := dyadicS_pos k
  have hR_sub : R ⊆ Ω := fun x hx => dyadicBox_subset_Ω hk ⟨Ioc_subset_Icc_self hx.1, Ioc_subset_Icc_self hx.2⟩
  have hR_meas : MeasurableSet R := e2ToR2.measurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hcont : Continuous (fun x => (dyadicBump k x) ^ 2) := (contDiff_dyadicBump k).continuous.pow 2
  have hzero_diff : ∀ᵐ x ∂volume, x ∈ Ω \ R → (dyadicBump k x) ^ 2 = 0 := by
    have hdiff_sub : Ω \ R ⊆ (dyadicBox k)ᶜ ∪ (dyadicBox k \ R) := by
      intro x hx
      by_cases hb : x ∈ dyadicBox k
      · exact Or.inr ⟨hb, hx.2⟩
      · exact Or.inl hb
    have hmeas0 : volume (dyadicBox k \ R) = 0 := by
      have hsub_sdiff : dyadicBox k \ R ⊆
          e2ToR2 ⁻¹' (({dyadicA k} ×ˢ univ) ∪ (univ ×ˢ {-dyadicS k / 2})) := by
        intro x ⟨hb, hr⟩
        change (x 0, x 1) ∈ Icc (dyadicA k) (dyadicA k + dyadicS k) ×ˢ Icc (-dyadicS k / 2) (dyadicS k / 2) at hb
        change ¬ ((x 0, x 1) ∈ Ioc (dyadicA k) (dyadicA k + dyadicS k) ×ˢ Ioc (-dyadicS k / 2) (dyadicS k / 2)) at hr
        rw [mem_preimage, e2ToR2_apply]
        by_cases h0 : x 0 = dyadicA k
        · exact Or.inl ⟨h0, trivial⟩
        · have h0gt : dyadicA k < x 0 := lt_of_le_of_ne hb.1.1 (Ne.symm h0)
          by_cases h1 : x 1 = -dyadicS k / 2
          · exact Or.inr ⟨trivial, h1⟩
          · exfalso
            exact hr ⟨⟨h0gt, hb.1.2⟩, ⟨lt_of_le_of_ne hb.2.1 (Ne.symm h1), hb.2.2⟩⟩
      have hvol_rhs : volume (e2ToR2 ⁻¹' (({dyadicA k} ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ {-dyadicS k / 2}))) = 0 := by
        rw [measurePreserving_e2ToR2.measure_preimage
          ((measurableSet_singleton _ |>.prod MeasurableSet.univ).union
            (MeasurableSet.univ.prod (measurableSet_singleton _))).nullMeasurableSet]
        refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
        rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
        simp
      exact le_antisymm ((measure_mono hsub_sdiff).trans (le_of_eq hvol_rhs)) bot_le
    have hae_not : ∀ᵐ x ∂volume, x ∉ dyadicBox k \ R := by
      rw [ae_iff]
      have hset : {a : E2 | ¬ a ∉ dyadicBox k \ R} = dyadicBox k \ R := by
        ext a; simp
      rw [hset]
      exact hmeas0
    filter_upwards [hae_not] with x hx_not hx_diff
    rcases hdiff_sub hx_diff with hnot | hbd
    · rw [dyadicBump_zero_of_not_mem k hnot, zero_pow two_ne_zero]
    · exact absurd hbd hx_not
  have heq : ∫ x in Ω, (dyadicBump k x) ^ 2 = ∫ x in R, (dyadicBump k x) ^ 2 :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ω.nullMeasurableSet hR_sub hzero_diff
  rw [heq]
  have hint_R : IntegrableOn (fun x => (dyadicBump k x) ^ 2) R volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      (hR_sub.trans (Ω_subset_ball.trans Metric.ball_subset_closedBall))
  have hle_const : ∫ x in R, (dyadicBump k x) ^ 2 ≤ ∫ _x in R, ((2 : ℝ) ^ k) ^ 2 := by
    refine setIntegral_mono_on hint_R (integrableOn_const
      (lt_of_le_of_lt (measure_mono hR_sub) measure_Ω_lt_top).ne) hR_meas (fun x _ => ?_)
    have hbd : dyadicBump k x ≤ (2 : ℝ) ^ k := by
      unfold dyadicBump
      calc (2 : ℝ) ^ k * bump1D _ * bump1D _
          ≤ (2 : ℝ) ^ k * 1 * 1 := by
            gcongr
            · exact bump1D_nonneg _
            · exact bump1D_le_one _
            · exact bump1D_le_one _
        _ = (2 : ℝ) ^ k := by ring
    exact pow_le_pow_left₀ (dyadicBump_nonneg k x) hbd 2
  refine hle_const.trans ?_
  have hint_c : IntegrableOn (fun _ : E2 => ((2 : ℝ) ^ k) ^ 2) R volume :=
    integrableOn_const (lt_of_le_of_lt (measure_mono hR_sub) measure_Ω_lt_top).ne
  rw [integral_rect_e2 (by linarith) (by linarith) hint_c]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hcalc : (dyadicA k + dyadicS k - dyadicA k) * ((dyadicS k / 2 - -dyadicS k / 2) * ((2 : ℝ) ^ k) ^ 2) = 1 / 4 := by
    have h1 : dyadicA k + dyadicS k - dyadicA k = dyadicS k := by ring
    have h2 : dyadicS k / 2 - -dyadicS k / 2 = dyadicS k := by ring
    rw [h1, h2]
    unfold dyadicS
    rw [pow_succ, inv_pow]
    have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hpos]
    ring
  linarith

private lemma integral_u00_mul_dyadicBump_ge {k : ℕ} (hk : 3 ≤ k) :
    (1 / 40 : ℝ) ≤ ∫ x in Ω, partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x := by
  have hS : 0 < dyadicS k := dyadicS_pos k
  set R' := e2ToR2 ⁻¹' (Ioc (dyadicA k + dyadicS k / 4) (dyadicA k + 3 * dyadicS k / 4) ×ˢ
    Ioc (-dyadicS k / 4) (dyadicS k / 4))
  have hR'_meas : MeasurableSet R' := e2ToR2.measurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hR'_sub_box : R' ⊆ dyadicBox k := by
    intro x hx
    simp only [R', dyadicBox, mem_preimage, e2ToR2_apply, mem_prod, mem_Ioc, mem_Icc] at hx ⊢
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hR'_sub_Ω : R' ⊆ Ω := hR'_sub_box.trans (dyadicBox_subset_Ω hk)
  have hnonneg : ∀ x ∈ Ω, 0 ≤ partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x := by
    intro x hx
    by_cases hb : x ∈ dyadicBox k
    · have houter := dyadicBox_subset_outer hk hb
      rw [partialDeriv_00_u_outer houter.1 houter.2]
      have h2x0 : 0 < 2 - x 0 := by
        have := (le_abs_self (x 0)).trans (abs_coord_le_norm x 0)
        linarith [houter.2]
      exact mul_nonneg (div_nonneg h2x0.le (by positivity)) (dyadicBump_nonneg k x)
    · rw [dyadicBump_zero_of_not_mem k hb, mul_zero]
  have hint_Ω : IntegrableOn (fun x => partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x) Ω volume := by
    have hcont : Continuous (fun x => partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · have hc : ContDiffAt ℝ (⊤ : ℕ∞) (partialDeriv 0 (partialDeriv 0 u)) x := by
          have hf := (contDiffAt_gradU (i := 0) hx.2).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).contDiff.contDiffAt.comp x hf
        exact hc.continuousAt.mul (contDiff_dyadicBump k).continuous.continuousAt
      · have hnot : x ∉ tsupport (dyadicBump k) := fun hm => hx ((isTestFunction_dyadicBump hk).2.2 hm)
        have hev : (fun y => partialDeriv 0 (partialDeriv 0 u) y * dyadicBump k y) =ᶠ[𝓝 x]
            (fun _ : E2 => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          simp [(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds]
        exact (continuousAt_const : ContinuousAt (fun _ : E2 => (0 : ℝ)) x).congr hev.symm
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      (Ω_subset_ball.trans Metric.ball_subset_closedBall)
  have hge1 : ∫ x in R', partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x ≤
      ∫ x in Ω, partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x :=
    setIntegral_mono_set hint_Ω (ae_restrict_of_forall_mem measurableSet_Ω hnonneg)
      (Eventually.of_forall hR'_sub_Ω)
  have hge2 : ∫ _x in R', ((2 / 5 : ℝ) * (2 : ℝ) ^ (2 * k)) ≤
      ∫ x in R', partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x := by
    refine setIntegral_mono_on
      (integrableOn_const (lt_of_le_of_lt (measure_mono hR'_sub_Ω) measure_Ω_lt_top).ne)
      (hint_Ω.mono_set hR'_sub_Ω) hR'_meas (fun x hx => ?_)
    have hb : x ∈ dyadicBox k := hR'_sub_box hx
    have houter := dyadicBox_subset_outer hk hb
    rw [partialDeriv_00_u_outer houter.1 houter.2]
    simp only [R', mem_preimage, e2ToR2_apply, mem_prod, mem_Ioc] at hx
    simp only [dyadicBox, mem_preimage, e2ToR2_apply, mem_prod, mem_Icc] at hb
    have hb1 : bump1D ((x 0 - dyadicA k) / dyadicS k) = 1 :=
      bump1D_one_of_mem ((le_div_iff₀ hS).mpr (by linarith [hx.1.1]))
        ((div_le_iff₀ hS).mpr (by linarith [hx.1.2]))
    have hb2 : bump1D ((x 1 + dyadicS k / 2) / dyadicS k) = 1 :=
      bump1D_one_of_mem ((le_div_iff₀ hS).mpr (by linarith [hx.2.1]))
        ((div_le_iff₀ hS).mpr (by linarith [hx.2.2]))
    have hψ : dyadicBump k x = (2 : ℝ) ^ k := by simp [dyadicBump, hb1, hb2]
    rw [hψ]
    have hdx_lo : dyadicS k ≤ 2 - x 0 := by
      have := hb.1.2; rw [dyadicA_add_S] at this; unfold dyadicS; linarith
    have hdx_hi : 2 - x 0 ≤ 2 * dyadicS k := by
      have := hb.1.1; unfold dyadicA dyadicS at *; rw [pow_succ] at *; linarith
    have hy_sq : (x 1) ^ 2 ≤ (dyadicS k) ^ 2 := by
      have h1 : -dyadicS k / 2 ≤ x 1 := hb.2.1
      have h2 : x 1 ≤ dyadicS k / 2 := hb.2.2
      nlinarith
    have hden_pos : 0 < (2 - x 0) ^ 2 + (x 1) ^ 2 := by nlinarith
    have hden_le : (2 - x 0) ^ 2 + (x 1) ^ 2 ≤ 5 * (dyadicS k) ^ 2 := by nlinarith
    have hfrac : (1 / (5 * dyadicS k)) ≤ (2 - x 0) / ((2 - x 0) ^ 2 + (x 1) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith
    have hinvS : 1 / (5 * dyadicS k) = (2 / 5 : ℝ) * (2 : ℝ) ^ k := by
      unfold dyadicS; rw [pow_succ, inv_pow]
      have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hpos]
    rw [hinvS] at hfrac
    have hpow2 : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [two_mul, pow_add]
    rw [hpow2]
    have := mul_le_mul_of_nonneg_right hfrac (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    linarith
  have hval : ∫ _x in R', ((2 / 5 : ℝ) * (2 : ℝ) ^ (2 * k)) = 1 / 40 := by
    have hint_c : IntegrableOn (fun _ : E2 => (2 / 5 : ℝ) * (2 : ℝ) ^ (2 * k)) R' volume :=
      integrableOn_const (lt_of_le_of_lt (measure_mono hR'_sub_Ω) measure_Ω_lt_top).ne
    rw [integral_rect_e2 (by linarith) (by linarith) hint_c]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have h1 : dyadicA k + 3 * dyadicS k / 4 - (dyadicA k + dyadicS k / 4) = dyadicS k / 2 := by ring
    have h2 : dyadicS k / 4 - -dyadicS k / 4 = dyadicS k / 2 := by ring
    rw [h1, h2]
    unfold dyadicS
    rw [pow_succ, inv_pow, two_mul, pow_add]
    have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hpos]
    ring
  linarith

private lemma not_inH2_u : ¬ InH2 Ω u := by
  intro ⟨_, g_w, h_w, hg_w, hh_w⟩
  have hh00_L2 : MemLp (h_w 0 0) 2 (volume.restrict Ω) := (hh_w 0 0).1
  have hh00_sq : Integrable (fun x => (h_w 0 0 x) ^ 2) (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq hh00_L2.aestronglyMeasurable).mp hh00_L2
  have hpair_eq : ∀ φ : E2 → ℝ, IsTestFunction Ω φ →
      ∫ x in Ω, h_w 0 0 x * φ x = ∫ x in Ω, partialDeriv 0 (partialDeriv 0 u) x * φ x := by
    intro φ hφ
    have h1 := (hh_w 0 0).2 φ hφ
    have h2 := (hg_w 0).2 (partialDeriv 0 φ) (isTestFunction_partialDeriv hφ)
    have h3 := hasWeakPartialDeriv_u 0 (partialDeriv 0 φ) (isTestFunction_partialDeriv hφ)
    have h4 := ibp_partialDeriv_test (f := gradU 0) (i := 0)
      (fun x hx => (contDiffAt_gradU hx.2).differentiableAt (by simp))
      (fun x hx => (contDiffAt_gradU hx.2).continuousAt.continuousWithinAt)
      (fun x hx => by
        have hc : ContDiffAt ℝ (⊤ : ℕ∞) (partialDeriv 0 (gradU 0)) x := by
          have hf := (contDiffAt_gradU (i := 0) hx.2).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).contDiff.contDiffAt.comp x hf
        exact hc.continuousAt.continuousWithinAt)
      hφ
    change ∫ x in Ω, gradU 0 x * partialDeriv 0 φ x =
      - ∫ x in Ω, partialDeriv 0 (partialDeriv 0 u) x * φ x at h4
    linarith
  set C := ∫ x in Ω, (h_w 0 0 x) ^ 2
  have hC_nn : 0 ≤ C := integral_nonneg (fun x => sq_nonneg _)
  have hgrowth : ∀ N : ℕ, 3 ≤ N → ((N - 3 : ℕ) : ℝ) / 40 ≤ Real.sqrt C * Real.sqrt ((N : ℝ) / 4) := by
    intro N hN
    set S := Finset.Ico 3 N
    set φN : E2 → ℝ := fun x => ∑ k ∈ S, dyadicBump k x
    have hφN_test : IsTestFunction Ω φN := by
      refine ⟨ContDiff.sum (fun k _ => contDiff_dyadicBump k), ?_, ?_⟩
      · have hcomp : ∀ k ∈ S, HasCompactSupport (dyadicBump k) :=
          fun k hk => (isTestFunction_dyadicBump (Finset.mem_Ico.mp hk).1).2.1
        have hsub : Function.support φN ⊆ ⋃ k ∈ S, tsupport (dyadicBump k) := by
          intro x hx
          by_contra hnot
          simp only [mem_iUnion, not_exists] at hnot
          have h0 : φN x = 0 := Finset.sum_eq_zero (fun k hk => by
            exact (notMem_tsupport_iff_eventuallyEq.mp (hnot k hk)).eq_of_nhds)
          exact hx h0
        exact HasCompactSupport.of_support_subset_isCompact
          (S.isCompact_biUnion (fun k hk => hcomp k hk)) hsub
      · have hcl : IsClosed (⋃ k ∈ S, tsupport (dyadicBump k)) :=
          S.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closure)
        have hsub : Function.support φN ⊆ ⋃ k ∈ S, tsupport (dyadicBump k) := by
          intro x hx
          by_contra hnot
          simp only [mem_iUnion, not_exists] at hnot
          have h0 : φN x = 0 := Finset.sum_eq_zero (fun k hk => by
            exact (notMem_tsupport_iff_eventuallyEq.mp (hnot k hk)).eq_of_nhds)
          exact hx h0
        exact (closure_minimal hsub hcl).trans
          (iUnion₂_subset (fun k hk => (isTestFunction_dyadicBump (Finset.mem_Ico.mp hk).1).2.2))
    have hφN_L2 : MemLp φN 2 (volume.restrict Ω) := by
      rw [memLp_two_iff_integrable_sq hφN_test.1.continuous.aestronglyMeasurable]
      exact ((hφN_test.1.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 2)).mono_set (Ω_subset_ball.trans Metric.ball_subset_closedBall)
    have hlo : ((N - 3 : ℕ) : ℝ) / 40 ≤ ∫ x in Ω, h_w 0 0 x * φN x := by
      rw [hpair_eq φN hφN_test]
      have hsum_eq : (fun x => partialDeriv 0 (partialDeriv 0 u) x * φN x) =
          fun x => ∑ k ∈ S, partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x := by
        ext x; simp [φN, Finset.mul_sum]
      rw [hsum_eq, integral_finsetSum]
      · have hterm : ∀ k ∈ S, (1 / 40 : ℝ) ≤ ∫ x in Ω, partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x :=
          fun k hk => integral_u00_mul_dyadicBump_ge (Finset.mem_Ico.mp hk).1
        have hsum_ge := Finset.sum_le_sum hterm
        simp only [Finset.sum_const, Nat.card_Ico, S, nsmul_eq_mul] at hsum_ge
        linarith
      · intro k hk
        have hk3 := (Finset.mem_Ico.mp hk).1
        have hcont : Continuous (fun x => partialDeriv 0 (partialDeriv 0 u) x * dyadicBump k x) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ Ω
          · have hc : ContDiffAt ℝ (⊤ : ℕ∞) (partialDeriv 0 (partialDeriv 0 u)) x := by
              have hf := (contDiffAt_gradU (i := 0) hx.2).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
              exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).contDiff.contDiffAt.comp x hf
            exact hc.continuousAt.mul (contDiff_dyadicBump k).continuous.continuousAt
          · have hnot : x ∉ tsupport (dyadicBump k) := fun hm => hx ((isTestFunction_dyadicBump hk3).2.2 hm)
            have hev : (fun y => partialDeriv 0 (partialDeriv 0 u) y * dyadicBump k y) =ᶠ[𝓝 x]
                (fun _ : E2 => (0 : ℝ)) := by
              filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
              simp [(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds]
            exact (continuousAt_const : ContinuousAt (fun _ : E2 => (0 : ℝ)) x).congr hev.symm
        exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
          (Ω_subset_ball.trans Metric.ball_subset_closedBall)
    have hhi : ∫ x in Ω, (φN x) ^ 2 ≤ (N : ℝ) / 4 := by
      have hsq_eq : (fun x => (φN x) ^ 2) = fun x => ∑ k ∈ S, (dyadicBump k x) ^ 2 := by
        ext x
        simp only [φN, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.sum_eq_single k]
        · intro m _ hmk; exact dyadicBump_disjoint hmk x
        · intro hnot; exact absurd hk hnot
      rw [hsq_eq, integral_finsetSum]
      · have hterm : ∀ k ∈ S, ∫ x in Ω, (dyadicBump k x) ^ 2 ≤ 1 / 4 :=
          fun k hk => integral_dyadicBump_sq_le (Finset.mem_Ico.mp hk).1
        have hsum_le := Finset.sum_le_sum hterm
        simp only [Finset.sum_const, Nat.card_Ico, S, nsmul_eq_mul] at hsum_le
        have hleN : ((N - 3 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 3)
        linarith
      · intro k _
        exact (((contDiff_dyadicBump k).continuous.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 2)).mono_set (Ω_subset_ball.trans Metric.ball_subset_closedBall)
    have hcs := cauchy_schwarz_integral hh00_sq
      ((memLp_two_iff_integrable_sq hφN_L2.aestronglyMeasurable).mp hφN_L2)
      (memLp_two_mul_integrable hh00_L2 hφN_L2)
    have hcs' : ∫ x in Ω, h_w 0 0 x * φN x ≤ Real.sqrt C * Real.sqrt ((N : ℝ) / 4) :=
      (le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhi) (Real.sqrt_nonneg _)))
    exact hlo.trans hcs'
  set N := Nat.ceil (1600 * C) + 10
  have hN3 : 3 ≤ N := by omega
  have hN_ge : 1600 * C + 10 ≤ (N : ℝ) := by
    have h1 : 1600 * C ≤ (Nat.ceil (1600 * C) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (Nat.ceil (1600 * C) : ℝ) + 10 := by simp [N]
    linarith
  have h := hgrowth N hN3
  have hsub_cast : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := Nat.cast_sub hN3
  rw [hsub_cast] at h
  have hsq : (((N : ℝ) - 3) / 40) ^ 2 ≤ C * ((N : ℝ) / 4) := by
    have h1 := pow_le_pow_left₀ (by linarith) h 2
    rw [mul_pow, Real.sq_sqrt hC_nn, Real.sq_sqrt (by positivity)] at h1
    exact h1
  nlinarith

end OMA.P_mo_443944

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443944.main) := by
  intro hmain
  have hH2 := hmain 2 le_rfl 1 2 zero_lt_one (by norm_num)
    OMA.P_mo_443944.fData OMA.P_mo_443944.gData
    OMA.P_mo_443944.memLp_fData OMA.P_mo_443944.memLp_gData
    OMA.P_mo_443944.u OMA.P_mo_443944.gradU OMA.P_mo_443944.traceU
    OMA.P_mo_443944.isWeakSolution_u
    ⟨OMA.P_mo_443944.lapU, OMA.P_mo_443944.memLp_lapU, OMA.P_mo_443944.hasWeakLaplacian_u⟩
  exact OMA.P_mo_443944.not_inH2_u hH2
