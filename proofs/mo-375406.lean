import OMAStatements.S_mo_375406

namespace OMA.Wave375406

noncomputable section

open OMA.S_mo_375406
open Filter Set MeasureTheory SchwartzMap Distribution
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace

private theorem mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

private theorem cos_half_formula (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

private theorem cos_prod_mem_Icc (a b : ℝ) : Real.cos a * Real.cos b ∈ Set.Icc (-1) 1 := by
  apply abs_le.mp
  rw [abs_mul]
  exact mul_le_one₀ (Real.abs_cos_le_one a) (abs_nonneg _) (Real.abs_cos_le_one b)

/-- The angle whose cosine is the product of the two component cosines. -/
private def angle (a b h : ℝ) : ℝ := Real.arccos (Real.cos (h * a) * Real.cos (h * b))

private theorem cos_angle (a b h : ℝ) :
    Real.cos (angle a b h) = Real.cos (h * a) * Real.cos (h * b) :=
  Real.cos_arccos (cos_prod_mem_Icc ..).1 (cos_prod_mem_Icc ..).2

private theorem angle_identity (a b h : ℝ) (hh : 0 < h) :
    angle a b h / h * Real.sinc (angle a b h / 2) =
      Real.sqrt ((a * Real.sinc (h * a / 2)) ^ 2 +
        Real.cos (h * a) * (b * Real.sinc (h * b / 2)) ^ 2) := by
  have hs (c : ℝ) : c * Real.sinc (h * c / 2) = 2 * Real.sin (h * c / 2) / h := by
    rw [← mul_sinc_eq_sin]
    field_simp
  have hL : angle a b h / h * Real.sinc (angle a b h / 2) =
      2 * Real.sin (angle a b h / 2) / h := by
    rw [← mul_sinc_eq_sin]
    ring
  have hsin : 0 ≤ Real.sin (angle a b h / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (Real.arccos_nonneg _) (by norm_num)
    · have hθ : angle a b h ≤ Real.pi := Real.arccos_le_pi _
      linarith [Real.pi_pos]
  rw [hL, hs, hs, ← Real.sqrt_sq
    (div_nonneg (mul_nonneg (by norm_num) hsin) hh.le)]
  congr 1
  have e₁ := cos_half_formula (h * a)
  have e₂ := cos_half_formula (h * b)
  have e₃ := cos_half_formula (angle a b h)
  rw [cos_angle] at e₃
  have e := congrArg (Real.cos (h * a) * ·) e₂
  field_simp
  nlinarith

private theorem tendsto_angle_div (a b : ℝ) :
    Tendsto (fun h : ℝ => angle a b h / h) (𝓝[>] 0) (𝓝 (Real.sqrt (a ^ 2 + b ^ 2))) := by
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto (fun h : ℝ => h * a) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.mul_const a
  have hb : Tendsto (fun h : ℝ => h * b) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.mul_const b
  have hc : Tendsto (fun h : ℝ => Real.cos (h * a)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp ha
  have hd : Tendsto (fun h : ℝ => Real.cos (h * b)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hb
  have he : Tendsto (fun h => angle a b h) (𝓝[>] 0) (𝓝 0) := by
    simpa [angle, Function.comp_def, ← funext (fun _ => rfl)] using
      (Real.continuous_arccos.tendsto (1 * 1)).comp (hc.mul hd)
  have sinc_half {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun h => Real.sinc (g h / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hg' : Tendsto (fun h => g h / 2) (𝓝[>] 0) (𝓝 0) := by simpa using hg.div_const 2
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp hg'
  have hsa := ((sinc_half ha).const_mul a).pow 2
  have hsb := ((sinc_half hb).const_mul b).pow 2
  have hc' := (Real.continuous_sqrt.tendsto _).comp (hsa.add (hc.mul hsb))
  have hse := sinc_half he
  have hv : ∀ᶠ h in 𝓝[>] (0 : ℝ), Real.sinc (angle a b h / 2) ≠ 0 :=
    hse.eventually (eventually_ne_nhds (by norm_num))
  have H := hc'.div hse one_ne_zero
  simp only [mul_one, one_mul, div_one] at H
  refine H.congr' ?_
  filter_upwards [hv, self_mem_nhdsWithin] with h hv hp
  dsimp [Function.comp_def]
  rw [← angle_identity a b h hp, mul_div_cancel_right₀ _ hv]

private def approxCos (r a b : ℝ) (j : ℕ) : ℝ :=
  Real.cos ((j + 1 : ℕ) * angle a b (r / (j + 1 : ℕ)))

private theorem tendsto_approxCos (r a b : ℝ) (hr : 0 ≤ r) :
    Tendsto (approxCos r a b) atTop (𝓝 (Real.cos (r * Real.sqrt (a ^ 2 + b ^ 2)))) := by
  rcases hr.eq_or_lt with rfl | hr
  · have H : approxCos 0 a b = fun _ => (1 : ℝ) := by
      funext j
      simp [approxCos, angle]
    simp [H]
  have hn : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun j : ℕ => r / ((j + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun _ => div_pos hr (by positivity)⟩
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hn).const_mul r
  have ha := ((tendsto_angle_div a b).comp hi).const_mul r
  refine (Real.continuous_cos.tendsto _).comp (ha.congr' (Eventually.of_forall fun j => ?_))
  change r * (angle a b (r / (↑(j + 1) : ℝ)) / (r / (↑(j + 1) : ℝ))) =
    (↑(j + 1) : ℝ) * angle a b (r / (↑(j + 1) : ℝ))
  rw [div_div_eq_mul_div]
  field_simp [hr.ne']


private def crossCos (s : ℝ) (a : ℝ) : ℝ := Real.cos (2 * Real.pi * a * s)

private theorem crossCos_mul (s h a : ℝ) :
    2 * crossCos s a * crossCos h a = crossCos (s + h) a + crossCos (s - h) a := by
  unfold crossCos
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
  ring

private theorem angle_cos_eq (a b h : ℝ) :
    Real.cos (angle (2 * Real.pi * a) b h) = crossCos h a * Real.cos (h * b) := by
  rw [cos_angle, crossCos, mul_comm h]

private theorem integrable_real_mul {g : ℝ → ℂ} (hg : Integrable g)
    {f : ℝ → ℝ} (hf : Continuous f) (hB : ∀ a, |f a| ≤ 1) :
    Integrable (fun a => (f a : ℂ) * g a) := by
  apply hg.norm.mono ((Complex.continuous_ofReal.comp hf).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact Eventually.of_forall fun a => by
    change ‖(f a : ℂ) * g a‖ ≤ ‖‖g a‖‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hB _)

/-- Each cosine recurrence step increases the possible longitudinal shift by at most `h`. -/
private theorem integral_discrete_zero {g : ℝ → ℂ} (hg : Integrable g)
    (r b h : ℝ) (hh : 0 ≤ h)
    (hz : ∀ s : ℝ, |s| ≤ r → ∫ a, (crossCos s a : ℂ) * g a = 0) :
    ∀ (j : ℕ) (s : ℝ), |s| + j * h ≤ r →
      ∫ a, ((crossCos s a * Real.cos (j * angle (2 * Real.pi * a) b h) : ℝ) : ℂ) * g a = 0 := by
  have int (j : ℕ) (s : ℝ) : Integrable
      (fun a => ((crossCos s a * Real.cos (j * angle (2 * Real.pi * a) b h) : ℝ) : ℂ) * g a) :=
    integrable_real_mul hg (by unfold crossCos angle; fun_prop) (by
      intro a
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
  have shifts (j : ℕ) (s : ℝ) (hs : |s| + (j + 1) * h ≤ r) :
      |s + h| + j * h ≤ r ∧ |s - h| + j * h ≤ r := by
    have h₁ := abs_add_le s h
    have h₂ : |s - h| ≤ |s| + |h| := by simpa [sub_eq_add_neg] using abs_add_le s (-h)
    rw [abs_of_nonneg hh] at h₁ h₂
    constructor <;> nlinarith
  refine Nat.twoStepInduction ?_ ?_ ?_
  · intro s hs
    simpa using hz s (by simpa using hs)
  · intro s hs
    obtain ⟨hp, hm⟩ := shifts 0 s (by simpa using hs)
    have h₁ := int 0 (s + h)
    have h₂ := int 0 (s - h)
    simp at h₁ h₂
    have hEq (a : ℝ) :
        ((crossCos s a * Real.cos ((1 : ℕ) * angle (2 * Real.pi * a) b h) : ℝ) : ℂ) * g a =
          (↑(Real.cos (h * b) / 2) : ℂ) *
          ((crossCos (s + h) a : ℂ) * g a + (crossCos (s - h) a : ℂ) * g a) := by
      simp only [Nat.cast_one, one_mul, angle_cos_eq, ← add_mul, ← Complex.ofReal_add,
        ← mul_assoc, ← Complex.ofReal_mul, ← crossCos_mul]
      congr 2
      ring
    simp_rw [hEq]
    rw [integral_const_mul, integral_add h₁ h₂,
      hz _ (by simpa using hp), hz _ (by simpa using hm)]
    ring
  · intro j hj hj' s hs
    have hs' : |s| + ((j + 1 : ℕ) + 1 : ℝ) * h ≤ r := by push_cast at hs ⊢; linarith
    obtain ⟨hp, hm⟩ := shifts (j + 1) s (by exact_mod_cast hs')
    have hrj : |s| + (j : ℝ) * h ≤ r := by
      push_cast at hs'
      nlinarith
    let F (j : ℕ) (s a : ℝ) : ℂ :=
      ((crossCos s a * Real.cos (j * angle (2 * Real.pi * a) b h) : ℝ) : ℂ) * g a
    have hEq (a : ℝ) : F (j + 2) s a =
        (Real.cos (h * b) : ℂ) * (F (j + 1) (s + h) a + F (j + 1) (s - h) a) - F j s a := by
      let θ := angle (2 * Real.pi * a) b h
      have h_rec :
          Real.cos ((↑(j + 2) : ℝ) * θ) =
            2 * Real.cos θ * Real.cos ((↑(j + 1) : ℝ) * θ) - Real.cos (j * θ) := by
        rw [show (↑(j + 2) : ℝ) * θ = (↑(j + 1) : ℝ) * θ + θ by push_cast; ring,
            show (j : ℝ) * θ = (↑(j + 1) : ℝ) * θ - θ by push_cast; ring,
            Real.cos_add, Real.cos_sub]
        ring
      simp only [F, ← add_mul, ← sub_mul, ← mul_assoc, ← Complex.ofReal_add,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← add_mul, ← crossCos_mul]
      have hθ : Real.cos θ = crossCos h a * Real.cos (h * b) := angle_cos_eq ..
      rw [h_rec, hθ]
      congr 2
      ring
    change ∫ a, F (j + 2) s a = 0
    simp_rw [hEq]
    have hplus : Integrable (fun a => F (j + 1) (s + h) a + F (j + 1) (s - h) a) :=
      (int (j + 1) (s + h)).add (int (j + 1) (s - h))
    rw [integral_sub (hplus.const_mul _) (int j s), integral_const_mul,
      integral_add (int (j + 1) (s + h)) (int (j + 1) (s - h)),
      hj' _ hp, hj' _ hm, hj _ hrj]
    ring

private theorem integral_cos_zero {g : ℝ → ℂ} (hg : Integrable g) (r b : ℝ) (hr : 0 ≤ r)
    (hz : ∀ s : ℝ, |s| ≤ r → ∫ a, (crossCos s a : ℂ) * g a = 0) :
    ∫ a, (Real.cos (r * Real.sqrt ((2 * Real.pi * a) ^ 2 + b ^ 2)) : ℂ) * g a = 0 := by
  let F (j : ℕ) (a : ℝ) : ℂ := (approxCos r (2 * Real.pi * a) b j : ℂ) * g a
  have hF (j : ℕ) : (∫ a, F j a) = 0 := by
    have h₀ : 0 ≤ r / (↑(j + 1) : ℝ) := div_nonneg hr (by positivity)
    have hle : |(0 : ℝ)| + (↑(j + 1) : ℝ) * (r / (↑(j + 1) : ℝ)) ≤ r := by
      rw [abs_zero, zero_add, mul_div_cancel₀ _ (by positivity : (↑(j + 1) : ℝ) ≠ 0)]
    simpa [F, approxCos, crossCos] using
      integral_discrete_zero hg r b _ h₀ hz (j + 1) 0 hle
  have ht := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun a => (Real.cos (r * Real.sqrt ((2 * Real.pi * a) ^ 2 + b ^ 2)) : ℂ) * g a)
    (fun a => ‖g a‖) (fun j => ?_) hg.norm (fun j => ?_) ?_
  · simp_rw [hF] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · exact ((show Continuous (fun a : ℝ => (approxCos r (2 * Real.pi * a) b j : ℂ)) by
      unfold approxCos angle
      fun_prop).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact Eventually.of_forall fun a => by
      change ‖(approxCos r (2 * Real.pi * a) b j : ℂ) * g a‖ ≤ ‖g a‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · exact Eventually.of_forall fun a => by
      exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_approxCos r _ b hr)).mul_const _


private def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private theorem norm_phase (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

private theorem phase_mul_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : Integrable g μ) {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun a => phase (f a) * g a) μ := by
  refine hg.norm.mono' ((continuous_phase.measurable.comp hf).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
  simp [norm_phase]

private theorem integral_crossCos_zero {g : ℝ → ℂ} (hg : Integrable g) (s : ℝ)
    (hp : 𝓕 g s = 0) (hm : 𝓕 g (-s) = 0) :
    ∫ a, (crossCos s a : ℂ) * g a = 0 := by
  rw [Real.fourier_real_eq_integral_exp_smul] at hp hm
  let A (a : ℝ) : ℂ := phase (-2 * Real.pi * a * s) * g a
  let B (a : ℝ) : ℂ := phase (-2 * Real.pi * a * (-s)) * g a
  have hA : Integrable A := phase_mul_integrable hg (by fun_prop)
  have hB : Integrable B := phase_mul_integrable hg (by fun_prop)
  have hEq (a : ℝ) : (crossCos s a : ℂ) * g a = (2 : ℂ)⁻¹ * (A a + B a) := by
    rw [← add_mul, ← mul_assoc]
    congr 1
    unfold crossCos phase
    rw [Complex.ofReal_cos, Complex.cos, div_eq_inv_mul]
    congr 1
    have ep : (↑(2 * Real.pi * a * s) : ℂ) * Complex.I =
        (↑(-2 * Real.pi * a * (-s)) : ℂ) * Complex.I := by push_cast; ring
    have en : -(↑(2 * Real.pi * a * s) : ℂ) * Complex.I =
        (↑(-2 * Real.pi * a * s) : ℂ) * Complex.I := by push_cast; ring
    rw [ep, en, add_comm]
  simp_rw [hEq]
  rw [integral_const_mul, integral_add hA hB]
  change (2 : ℂ)⁻¹ * ((∫ a, _) + (∫ a, _)) = 0
  rw [show (∫ a, A a) = 0 from hp, show (∫ a, B a) = 0 from hm]
  simp

section SpatialProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]

private abbrev SpatialProduct (W : Type*) := WithLp 2 (ℝ × W)

private def secondaryInverse (φ : 𝓢(SpatialProduct W, ℂ)) (y : W) (s : ℝ) : ℂ :=
  ∫ z : W, phase (2 * Real.pi * inner ℝ z y) * φ (WithLp.toLp 2 (s, z))

private def spatialInverse (φ : 𝓢(SpatialProduct W, ℂ)) (a : ℝ) (y : W) : ℂ :=
  𝓕⁻ φ (WithLp.toLp 2 (a, y))

private theorem product_test_integrable (φ : 𝓢(SpatialProduct W, ℂ)) :
    Integrable (fun q : ℝ × W => φ (WithLp.toLp 2 q))
      ((volume : Measure ℝ).prod (volume : Measure W)) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_toLp ℝ W).integrable_comp_of_integrable φ.integrable

private theorem secondaryInverse_integrable (φ : 𝓢(SpatialProduct W, ℂ)) (y : W) :
    Integrable (secondaryInverse φ y) := by
  have h : Integrable (fun q : ℝ × W =>
      phase (2 * Real.pi * inner ℝ q.2 y) * φ (WithLp.toLp 2 q))
      ((volume : Measure ℝ).prod (volume : Measure W)) :=
    phase_mul_integrable (product_test_integrable φ) (by fun_prop)
  exact h.integral_prod_left

omit [SecondCountableTopology W] in
private theorem secondaryInverse_continuous (φ : 𝓢(SpatialProduct W, ℂ)) (y : W) :
    Continuous (secondaryInverse φ y) := by
  obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure W))
  classical
  let P := (2 : ℝ) ^ k * (Finset.Iic (k, 0)).sup
    (fun ij => SchwartzMap.seminorm ℂ ij.1 ij.2) φ
  have hP : 0 ≤ P := by positivity
  have hcont := φ.continuous
  apply continuous_of_dominated (bound := fun z => P * (1 + ‖z‖) ^ (-(k : ℝ)))
  · intro s
    exact (show Continuous (fun z : W =>
      phase (2 * Real.pi * inner ℝ z y) * φ (WithLp.toLp 2 (s, z))) by
        exact (continuous_phase.comp (by fun_prop)).mul
          (hcont.comp ((WithLp.prod_continuous_toLp 2 ℝ W).comp (by fun_prop)))).aestronglyMeasurable
  · intro s
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, norm_phase, one_mul, Real.rpow_neg (by positivity), Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hr : ‖z‖ ≤ ‖(WithLp.toLp 2 (s, z) : SpatialProduct W)‖ :=
      WithLp.norm_snd_le ℝ (WithLp.toLp 2 (s, z))
    calc
      _ ≤ ‖φ (WithLp.toLp 2 (s, z))‖ * (1 + ‖(WithLp.toLp 2 (s, z) : SpatialProduct W)‖) ^ k := by
        gcongr
      _ ≤ P := by
        rw [mul_comm]
        exact (by
          simpa only [P, norm_iteratedFDeriv_zero] using one_add_le_sup_seminorm_apply
            (m := (k, 0)) (k := k) (n := 0) le_rfl le_rfl φ (WithLp.toLp 2 (s, z)))
  · exact hk.const_mul P
  · refine Eventually.of_forall fun z => continuous_const.mul ?_
    exact hcont.comp ((WithLp.prod_continuous_toLp 2 ℝ W).comp (by fun_prop))

private theorem spatialInverse_eq (φ : 𝓢(SpatialProduct W, ℂ)) (a : ℝ) (y : W) :
    spatialInverse φ a y = 𝓕⁻ (secondaryInverse φ y) a := by
  rw [spatialInverse, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.fourierInv_eq']
  let e := MeasurableEquiv.toLp 2 (ℝ × W)
  rw [← (WithLp.volume_preserving_toLp ℝ W).integral_comp e.measurableEmbedding]
  rw [Measure.volume_eq_prod ℝ W]
  let f (q : ℝ × W) : ℂ :=
    phase (2 * Real.pi * q.1 * a + 2 * Real.pi * inner ℝ q.2 y) * φ (WithLp.toLp 2 q)
  have h : Integrable f ((volume : Measure ℝ).prod (volume : Measure W)) :=
    phase_mul_integrable (product_test_integrable φ) (by fun_prop)
  have he : (fun q : ℝ × W =>
      Complex.exp (↑(2 * Real.pi * inner ℝ (WithLp.toLp 2 q) (WithLp.toLp 2 (a, y))) * Complex.I) •
        φ (WithLp.toLp 2 q)) = f := by
    funext q
    rw [WithLp.prod_inner_apply]
    change Complex.exp (↑(2 * Real.pi * (inner ℝ q.1 a + inner ℝ q.2 y)) * Complex.I) *
        φ (WithLp.toLp 2 q) = _
    rw [Real.inner_apply]
    unfold f phase
    congr 2
    push_cast
    ring
  rw [he, integral_prod _ h]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  change (∫ z : W, phase (2 * Real.pi * s * a + 2 * Real.pi * inner ℝ z y) *
    φ (WithLp.toLp 2 (s, z))) = phase (2 * Real.pi * inner ℝ s a) * secondaryInverse φ y s
  rw [Real.inner_apply]
  simp only [phase_add, mul_assoc, integral_const_mul, secondaryInverse]

/-- Fourier inversion along the distinguished axis detects the required vanishing. -/
private theorem integral_spatialCos_zero (φ : 𝓢(SpatialProduct W, ℂ)) (r : ℝ) (hr : 0 ≤ r)
    (hφ : ∀ (s : ℝ) (z : W), |s| ≤ r → φ (WithLp.toLp 2 (s, z)) = 0) :
    ∫ ξ : SpatialProduct W, (Real.cos (r * (2 * Real.pi * ‖ξ‖)) : ℂ) * 𝓕⁻ φ ξ = 0 := by
  let e := MeasurableEquiv.toLp 2 (ℝ × W)
  rw [← (WithLp.volume_preserving_toLp ℝ W).integral_comp e.measurableEmbedding, Measure.volume_eq_prod ℝ W]
  let H (q : ℝ × W) : ℂ :=
    (Real.cos (r * (2 * Real.pi * ‖(WithLp.toLp 2 q : SpatialProduct W)‖)) : ℂ) *
      spatialInverse φ q.1 q.2
  have hI : Integrable (Function.uncurry (spatialInverse φ))
      ((volume : Measure ℝ).prod (volume : Measure W)) := product_test_integrable (𝓕⁻ φ)
  have hg : Integrable H ((volume : Measure ℝ).prod (volume : Measure W)) := by
    have hc : Continuous (fun q : ℝ × W =>
        (Real.cos (r * (2 * Real.pi * ‖(WithLp.toLp 2 q : SpatialProduct W)‖)) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (((WithLp.prod_continuous_toLp 2 ℝ W).norm.const_mul _).const_mul _))
    refine hI.norm.mono' (hc.aestronglyMeasurable.mul hI.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  change (∫ q, H q ∂(volume : Measure ℝ).prod (volume : Measure W)) = 0
  rw [integral_prod_symm _ hg]
  apply integral_eq_zero_of_ae
  filter_upwards [hI.prod_left_ae] with y hy
  let g (a : ℝ) := spatialInverse φ a y
  have hy' : Integrable g := hy
  let f := secondaryInverse φ y
  have hInv : 𝓕⁻ f = g := funext fun a => (spatialInverse_eq φ a y).symm
  have hF : 𝓕 f = g ∘ Neg.neg := by
    funext a
    rw [Function.comp_apply, ← hInv, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hF' : Integrable (𝓕 f) := by
    rw [hF]
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hy'
  have hine : 𝓕 g = f := hInv ▸
    (secondaryInverse_continuous φ y).fourier_fourierInv_eq (secondaryInverse_integrable φ y) hF'
  have hf0 (s : ℝ) (hs : |s| ≤ r) : 𝓕 g s = 0 := by
    rw [hine]
    unfold f secondaryInverse
    simp_rw [hφ s _ hs, mul_zero, integral_zero]
  have he : ∀ a : ℝ, 2 * Real.pi * ‖(WithLp.toLp 2 (a, y) : SpatialProduct W)‖ =
      Real.sqrt ((2 * Real.pi * a) ^ 2 + (2 * Real.pi * ‖y‖) ^ 2) := by
    intro a
    have hN := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, y))
    calc
      _ = Real.sqrt ((2 * Real.pi * ‖(WithLp.toLp 2 (a, y) : SpatialProduct W)‖) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ = _ := by
        congr 1
        rw [mul_pow, hN]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
        ring
  simp only [H, he]
  exact integral_cos_zero hy' r (2 * Real.pi * ‖y‖) hr
    (fun s hs => integral_crossCos_zero hy' s (hf0 s hs) (hf0 (-s) (by simpa using hs)))

end SpatialProduct


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] in
private theorem slice_apply (f : 𝓢(ℝ × V, ℂ)) (t : ℝ) (x : V) :
    slice t f x = f (t, x) := rfl

private theorem wave_apply (f : 𝓢(ℝ × V, ℂ)) :
    wave f = ∫ (t : ℝ), ∫ (ξ : V), multiplier t ξ * 𝓕⁻ (slice t f) ξ := rfl

private theorem integral_cos_direction_zero (φ : 𝓢(V, ℂ)) (r : ℝ) (hr : 0 ≤ r)
    (v : V) (hv : ‖v‖ = 1)
    (hφ : ∀ x, inner ℝ v x ≤ r → φ x = 0) :
    ∫ ξ : V, (Real.cos (r * (2 * Real.pi * ‖ξ‖)) : ℂ) * 𝓕⁻ φ ξ = 0 := by
  let f := LinearIsometry.toSpanSingleton ℝ V hv
  let K := LinearMap.range f.toLinearMap
  let e : SpatialProduct (↥Kᗮ) ≃ₗᵢ[ℝ] V :=
    (f.equivRange.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ (↥Kᗮ))).trans
      K.orthogonalDecomposition.symm
  have hvK : v ∈ K := ⟨1, by simp [f]⟩
  have he (s : ℝ) (z : ↥Kᗮ) : e (WithLp.toLp 2 (s, z)) = s • v + (z : V) := by
    change K.orthogonalDecomposition.symm (WithLp.toLp 2 (f.equivRange s, z)) = _
    rw [Submodule.orthogonalDecomposition_symm_apply]
    change f s + (z : V) = _
    rw [show f s = s • v from LinearIsometry.toSpanSingleton_apply hv s]
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv φ
  have hψ (x : SpatialProduct (↥Kᗮ)) : ψ x = φ (e x) := by simp [ψ]
  have hF (x : SpatialProduct (↥Kᗮ)) : 𝓕⁻ ψ x = 𝓕⁻ φ (e x) := by
    simpa [SchwartzMap.fourierInv_coe, ψ] using Real.fourierInv_comp_linearIsometry e (φ : V → ℂ) x
  rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  simp_rw [e.norm_map, ← hF]
  apply integral_spatialCos_zero ψ r hr
  intro s z hs
  rw [hψ, he]
  apply hφ
  calc
    inner ℝ v (s • v + (z : V)) = s := by
      have horth : inner ℝ v (z : V) = 0 := Submodule.inner_right_of_mem_orthogonal hvK z.property
      simp [inner_add_right, inner_smul_right, horth, hv]
    _ ≤ r := (le_abs_self s).trans hs

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] in
private theorem multiplier_eq_integral (t : ℝ) (ht : 0 ≤ t) (ξ : V) :
    multiplier t ξ = ∫ s in 0..t, (Real.cos (s * (2 * Real.pi * ‖ξ‖)) : ℂ) := by
  let freq := 2 * Real.pi * ‖ξ‖
  change ((max t 0 * Real.sinc (max t 0 * freq) : ℝ) : ℂ) =
    ∫ s in 0..t, (Real.cos (s * freq) : ℂ)
  rw [max_eq_left ht]
  by_cases hz : freq = 0
  · simp [hz]
  have he (s : ℝ) : (Real.cos (s * freq) : ℂ) = Complex.cos ((freq : ℂ) * (s : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, mul_comm]
  simp_rw [he]
  rw [integral_cos_mul_complex (show (freq : ℂ) ≠ 0 by exact_mod_cast hz)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.sin_zero, zero_div, sub_zero,
    ← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_div]
  congr 1
  apply (eq_div_iff hz).mpr
  rw [show t * Real.sinc (t * freq) * freq = (t * freq) * Real.sinc (t * freq) by ring,
    mul_sinc_eq_sin, mul_comm freq t]

private theorem integral_multiplier_direction_zero (φ : 𝓢(V, ℂ)) (t : ℝ) (ht : 0 ≤ t)
    (v : V) (hv : ‖v‖ = 1) (hφ : ∀ x, inner ℝ v x ≤ t → φ x = 0) :
    ∫ ξ : V, multiplier t ξ * 𝓕⁻ φ ξ = 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let F (q : ℝ × V) : ℂ :=
    (Real.cos (q.1 * (2 * Real.pi * ‖q.2‖)) : ℂ) * 𝓕⁻ φ q.2
  have hF : Integrable F (μ.prod (volume : Measure V)) := by
    have htest : Integrable (fun x : V => ‖𝓕⁻ φ x‖) := (𝓕⁻ φ).integrable.norm
    have hbound := (integrable_const (μ := μ) (1 : ℝ)).mul_prod htest
    have hcont : Continuous F :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_fst.mul (continuous_snd.norm.const_mul _)))).mul
          ((𝓕⁻ φ).continuous.comp continuous_snd)
    refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [one_mul, F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  simp_rw [multiplier_eq_integral t ht, intervalIntegral.integral_of_le ht, ← integral_mul_const]
  change (∫ ξ : V, ∫ s, F (s, ξ) ∂μ) = 0
  rw [← integral_prod_symm _ hF, integral_prod _ hF]
  apply integral_eq_zero_of_ae
  have ha : ∀ᵐ s ∂μ, s ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  filter_upwards [ha] with s hs
  exact integral_cos_direction_zero φ s hs.1.le v hv (fun x hx => hφ x (hx.trans hs.2))

private theorem wave_vanishes_past :
    IsVanishingOn (wave : 𝓢'(ℝ × V, ℂ)) {q : ℝ × V | q.1 < 0} := by
  intro φ hφ
  rw [wave_apply]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : t < 0
  · simp [multiplier, max_eq_right ht.le]
  · have hs : slice t φ = 0 := by
      ext x
      rw [slice_apply]
      exact image_eq_zero_of_notMem_tsupport (fun h => ht (hφ h))
    change (∫ ξ : V, multiplier t ξ * 𝓕⁻ (slice t φ) ξ) = 0
    rw [hs]
    simp

private theorem wave_vanishes_direction (v : V) (hv : ‖v‖ = 1) :
    IsVanishingOn (wave : 𝓢'(ℝ × V, ℂ)) {q : ℝ × V | q.1 < inner ℝ v q.2} := by
  intro φ hφ
  rw [wave_apply]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : t < 0
  · simp [multiplier, max_eq_right ht.le]
  · apply integral_multiplier_direction_zero (slice t φ) t (le_of_not_gt ht) v hv
    intro x hx
    rw [slice_apply]
    exact image_eq_zero_of_notMem_tsupport (fun h => not_lt_of_ge hx (hφ h))

private theorem wave_support :
    dsupport (wave : 𝓢'(ℝ × V, ℂ)) ⊆ {q : ℝ × V | ‖q.2‖ ≤ q.1} := by
  rintro ⟨t, x⟩ htx
  by_contra h
  have hlt : t < ‖x‖ := lt_of_not_ge h
  apply (notMem_dsupport_iff (t, x)).mpr _ htx
  by_cases ht : t < 0
  · exact ⟨{q : ℝ × V | q.1 < 0}, wave_vanishes_past, isOpen_lt continuous_fst continuous_const, ht⟩
  · have hx : 0 < ‖x‖ := (le_of_not_gt ht).trans_lt hlt
    let v : V := ‖x‖⁻¹ • x
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hx.ne']
    have hinner : inner ℝ v x = ‖x‖ := by
      simp [v, real_inner_smul_left, pow_two, hx.ne']
    refine ⟨{q : ℝ × V | q.1 < inner ℝ v q.2}, wave_vanishes_direction v hv,
      isOpen_lt continuous_fst (continuous_const.inner continuous_snd), ?_⟩
    change t < inner ℝ v x
    rwa [hinner]


end

end OMA.Wave375406

theorem OMA.solution : type_of% @OMA.S_mo_375406.main := by
  intro n
  exact OMA.Wave375406.wave_support
