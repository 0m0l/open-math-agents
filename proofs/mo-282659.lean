import OMAStatements.S_mo_282659

/-!
Expected L1 risk of the box-kernel density estimator on [0, 1]:
bias-variance decomposition via Fubini swapping and Cauchy-Schwarz,
a universal (2nh)^(-1/2) integrated standard deviation bound,
exact boundary bias h/2 for uniform and Lipschitz densities,
and a second-order symmetric difference bound M h^2 / 6 for C^2 densities.
-/

namespace Mo282659Proof

open MeasureTheory ProbabilityTheory
open OMA.S_mo_282659
open scoped BigOperators

private noncomputable def ν (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict OMA.S_mo_282659.unitInterval).withDensity fun x => ENNReal.ofReal (f x)

private noncomputable def μhat (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) * f y

private lemma measurableSet_unitInterval : MeasurableSet OMA.S_mo_282659.unitInterval :=
  measurableSet_Icc

private lemma isProbabilityMeasure_unitVolume :
    IsProbabilityMeasure (volume.restrict OMA.S_mo_282659.unitInterval) := by
  constructor
  rw [Measure.restrict_apply_univ, OMA.S_mo_282659.unitInterval, Real.volume_Icc]
  norm_num

private lemma isProbabilityMeasure_density {f : ℝ → ℝ} (hf : IsDensity f) :
    IsProbabilityMeasure (ν f) := by
  constructor
  rw [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hae : ∀ᵐ x ∂(volume.restrict OMA.S_mo_282659.unitInterval), 0 ≤ f x :=
    ae_restrict_of_forall_mem measurableSet_unitInterval hf.2.1
  rw [← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 hae, hf.2.2.2, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_samples {f : ℝ → ℝ} (hf : IsDensity f) (n : ℕ) :
    IsProbabilityMeasure (samples f n) := by
  unfold samples
  letI : IsProbabilityMeasure ((volume.restrict OMA.S_mo_282659.unitInterval).withDensity
      fun x => ENNReal.ofReal (f x)) := isProbabilityMeasure_density hf
  exact Measure.pi.instIsProbabilityMeasure _

private lemma measurable_box (h : ℝ) : Measurable (box h) := by
  have hclosed : IsClosed {x : ℝ | |x| ≤ h} := isClosed_le continuous_abs continuous_const
  exact Measurable.ite hclosed.measurableSet measurable_const measurable_const

private lemma box_nonneg {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ box h x := by
  unfold box
  split_ifs
  · positivity
  · exact le_rfl

private lemma box_le {h : ℝ} (hh : 0 < h) (x : ℝ) : box h x ≤ (2 * h)⁻¹ := by
  unfold box
  split_ifs
  · exact le_rfl
  · positivity

private lemma box_sq (h x : ℝ) : (box h x) ^ 2 = (2 * h)⁻¹ * box h x := by
  unfold box
  split_ifs <;> ring

private lemma box_sub_eq_indicator (h x y : ℝ) :
    box h (x - y) = (Set.Icc (x - h) (x + h)).indicator (fun _ => (2 * h)⁻¹) y := by
  unfold box
  by_cases hxy : |x - y| ≤ h
  · have hm : y ∈ Set.Icc (x - h) (x + h) := by
      rw [abs_le] at hxy
      exact ⟨by linarith, by linarith⟩
    rw [if_pos hxy, Set.indicator_of_mem hm]
  · have hm : y ∉ Set.Icc (x - h) (x + h) := by
      intro hy
      apply hxy
      rw [abs_le]
      exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    rw [if_neg hxy, Set.indicator_of_notMem hm]

private lemma integrableOn_box {h : ℝ} (hh : 0 < h) (x : ℝ) :
    IntegrableOn (fun y => box h (x - y)) OMA.S_mo_282659.unitInterval := by
  have := isProbabilityMeasure_unitVolume
  refine Integrable.of_bound ((measurable_box h).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (2 * h)⁻¹ (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (box_nonneg hh _)]
  exact box_le hh _

private lemma integral_box_le_one {h : ℝ} (hh : 0 < h) (y : ℝ) :
    ∫ x in OMA.S_mo_282659.unitInterval, box h (x - y) ≤ 1 := by
  have heq : ∀ x, box h (x - y) = (Set.Icc (y - h) (y + h)).indicator (fun _ => (2 * h)⁻¹) x := by
    intro x
    unfold box
    rw [abs_sub_comm]
    by_cases hxy : |y - x| ≤ h
    · have hm1 : x ∈ Set.Icc (y - h) (y + h) := by
        rw [abs_le] at hxy
        exact ⟨by linarith, by linarith⟩
      rw [if_pos hxy, Set.indicator_of_mem hm1]
    · have hm1 : x ∉ Set.Icc (y - h) (y + h) := by
        intro hx; apply hxy; rw [abs_le]; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      rw [if_neg hxy, Set.indicator_of_notMem hm1]
  have h1 : ∫ x in OMA.S_mo_282659.unitInterval, box h (x - y) ≤ ∫ x in Set.Icc (y - h) (y + h), (2 * h)⁻¹ := by
    calc ∫ x in OMA.S_mo_282659.unitInterval, box h (x - y)
        ≤ ∫ x, (Set.Icc (y - h) (y + h)).indicator (fun _ => (2 * h)⁻¹) x := by
          simp_rw [heq]
          refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun x => ?_)
          · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
          · exact Set.indicator_nonneg (fun _ _ => by positivity) _
      _ = ∫ x in Set.Icc (y - h) (y + h), (2 * h)⁻¹ :=
          integral_indicator measurableSet_Icc
  refine le_trans h1 ?_
  rw [setIntegral_const, Real.volume_real_Icc]
  have hlen : y + h - (y - h) = 2 * h := by ring
  rw [hlen, max_eq_left (by positivity), smul_eq_mul, mul_comm, inv_mul_cancel₀ (by positivity)]

private lemma integral_box_sub_le_one {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) ≤ 1 := by
  have heq : ∀ y, box h (x - y) = box h (y - x) := fun y => by unfold box; rw [abs_sub_comm]
  simp_rw [heq]
  exact integral_box_le_one hh x

private lemma integral_density {f g : ℝ → ℝ} (hf : IsDensity f) (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ x, |g x| ≤ C) :
    ∫ y, g y ∂(ν f) = ∫ y in OMA.S_mo_282659.unitInterval, f y * g y := by
  letI := isProbabilityMeasure_unitVolume
  letI := isProbabilityMeasure_density hf
  have hm : Measurable (fun x => ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hf.1
  have hlt : ∀ᵐ x ∂(volume.restrict OMA.S_mo_282659.unitInterval), ENNReal.ofReal (f x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hg_int : Integrable g (ν f) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hg_bdd x)
  unfold ν at hg_int ⊢
  refine (integral_withDensity_eq_integral_toReal_smul hm hlt g).trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_unitInterval] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hf.2.1 x hx)]

private lemma integrable_density_of_bdd {f g : ℝ → ℝ} (hf : IsDensity f) (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ x, |g x| ≤ C) :
    Integrable g (ν f) := by
  letI := isProbabilityMeasure_density hf
  exact Integrable.of_bound hg_meas.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hg_bdd x)

private lemma integral_samples_eval {f g : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (i : Fin n)
    (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ x, |g x| ≤ C) :
    ∫ z, g (z i) ∂(samples f n) = ∫ y, g y ∂(ν f) := by
  letI := isProbabilityMeasure_density hf
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν f) i
  change ∫ z, g (z i) ∂(Measure.pi fun _ => ν f) = ∫ y, g y ∂(ν f)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable]

private lemma integral_samples_eval_mul {f g₁ g₂ : ℝ → ℝ} (hf : IsDensity f) {n : ℕ}
    {i j : Fin n} (hij : i ≠ j)
    (hg₁_meas : Measurable g₁) {C₁ : ℝ} (hg₁_bdd : ∀ x, |g₁ x| ≤ C₁)
    (hg₂_meas : Measurable g₂) {C₂ : ℝ} (hg₂_bdd : ∀ x, |g₂ x| ≤ C₂) :
    ∫ z, g₁ (z i) * g₂ (z j) ∂(samples f n) =
      (∫ y, g₁ y ∂(ν f)) * (∫ y, g₂ y ∂(ν f)) := by
  letI := isProbabilityMeasure_density hf
  letI := isProbabilityMeasure_samples hf n
  have hindep : IndepFun (fun z : Fin n → ℝ => z i) (fun z : Fin n → ℝ => z j) (samples f n) :=
    (iIndepFun_pi (μ := fun _ : Fin n => ν f) (X := fun _ x => x)
      (fun _ => aemeasurable_id)).indepFun hij
  have hindep_g : IndepFun (fun z : Fin n → ℝ => g₁ (z i)) (fun z : Fin n → ℝ => g₂ (z j))
      (samples f n) :=
    hindep.comp hg₁_meas hg₂_meas
  have h1 : Integrable (fun z : Fin n → ℝ => g₁ (z i)) (samples f n) :=
    Integrable.of_bound (hg₁_meas.comp (measurable_pi_apply i)).aestronglyMeasurable C₁
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hg₁_bdd (z i))
  have h2 : Integrable (fun z : Fin n → ℝ => g₂ (z j)) (samples f n) :=
    Integrable.of_bound (hg₂_meas.comp (measurable_pi_apply j)).aestronglyMeasurable C₂
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hg₂_bdd (z j))
  change ∫ z, ((fun z : Fin n → ℝ => g₁ (z i)) * (fun z : Fin n → ℝ => g₂ (z j))) z ∂(samples f n) =
    (∫ y, g₁ y ∂(ν f)) * (∫ y, g₂ y ∂(ν f))
  rw [hindep_g.integral_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable,
    integral_samples_eval hf i hg₁_meas hg₁_bdd,
    integral_samples_eval hf j hg₂_meas hg₂_bdd]

private lemma measurable_box_sub (h x : ℝ) : Measurable (fun y => box h (x - y)) :=
  (measurable_box h).comp (measurable_const.sub measurable_id)

private lemma measurable_estimator {n : ℕ} (h : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × ℝ => estimator h p.1 p.2) := by
  unfold estimator
  refine Measurable.div_const (Finset.measurable_sum Finset.univ fun i _ => ?_) _
  exact (measurable_box h).comp (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst))

private lemma abs_estimator_le {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (z : Fin n → ℝ) (x : ℝ) : |estimator h z x| ≤ (2 * h)⁻¹ := by
  unfold estimator
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  calc |∑ i : Fin n, box h (x - z i)|
      ≤ ∑ i : Fin n, |box h (x - z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (2 * h)⁻¹ := Finset.sum_le_sum fun i _ => by
        rw [abs_of_nonneg (box_nonneg hh _)]
        exact box_le hh _
    _ = (2 * h)⁻¹ * n := by simp [mul_comm]

private lemma μhat_eq_integral_density {f : ℝ → ℝ} (hf : IsDensity f) {h : ℝ} (hh : 0 < h)
    (x : ℝ) :
    ∫ y, box h (x - y) ∂(ν f) = μhat f h x := by
  rw [integral_density (g := fun y => box h (x - y)) hf (measurable_box_sub h x)
    (fun y => by rw [abs_of_nonneg (box_nonneg hh _)]; exact box_le hh _)]
  refine setIntegral_congr_fun measurableSet_unitInterval fun y _ => ?_
  rw [mul_comm]

private lemma integral_estimator {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∫ z, estimator h z x ∂(samples f n) = μhat f h x := by
  have := isProbabilityMeasure_samples hf n
  unfold estimator
  rw [integral_div]
  have hint : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => box h (x - z i)) (samples f n) :=
    fun i => Integrable.of_bound
      ((measurable_box h).comp (measurable_const.sub (measurable_pi_apply i))).aestronglyMeasurable
      (2 * h)⁻¹ (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (box_nonneg hh _)]
        exact box_le hh _)
  rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
  have hterm : ∀ i : Fin n, ∫ z : Fin n → ℝ, box h (x - z i) ∂(samples f n) = μhat f h x := by
    intro i
    rw [integral_samples_eval (g := fun y => box h (x - y)) hf i (measurable_box_sub h x)
      (fun y => by rw [abs_of_nonneg (box_nonneg hh _)]; exact box_le hh _)]
    exact μhat_eq_integral_density hf hh x
  simp_rw [hterm]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [hn0]

private lemma integrable_prod_estimator_sub {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n)
    {h : ℝ} (hh : 0 < h) :
    Integrable (Function.uncurry fun (z : Fin n → ℝ) (x : ℝ) => |estimator h z x - f x|)
      ((samples f n).prod (volume.restrict OMA.S_mo_282659.unitInterval)) := by
  have := isProbabilityMeasure_samples hf n
  have := isProbabilityMeasure_unitVolume
  have hmeas : Measurable (Function.uncurry fun (z : Fin n → ℝ) (x : ℝ) => |estimator h z x - f x|) :=
    continuous_abs.measurable.comp ((measurable_estimator h).sub (hf.1.comp measurable_snd))
  have hdom : Integrable (fun p : (Fin n → ℝ) × ℝ => (2 * h)⁻¹ + |f p.2|)
      ((samples f n).prod (volume.restrict OMA.S_mo_282659.unitInterval)) := by
    refine (integrable_const _).add ?_
    exact hf.2.2.1.abs.comp_snd (μ := samples f n)
  refine hdom.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨z, x⟩ => ?_)
  dsimp only [Function.uncurry]
  have hnn : 0 ≤ (2 * h)⁻¹ + |f x| := add_nonneg (inv_nonneg.mpr (by linarith)) (abs_nonneg _)
  calc ‖|estimator h z x - f x|‖
      = |estimator h z x - f x| := Real.norm_of_nonneg (abs_nonneg _)
    _ ≤ |estimator h z x| + |f x| := abs_sub _ _
    _ ≤ (2 * h)⁻¹ + |f x| := add_le_add (abs_estimator_le hn hh z x) le_rfl
    _ = ‖(2 * h)⁻¹ + |f x|‖ := (Real.norm_of_nonneg hnn).symm

private lemma risk_eq_swap {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n)
    {h : ℝ} (hh : 0 < h) :
    risk f n h = ∫ x in OMA.S_mo_282659.unitInterval, ∫ z, |estimator h z x - f x| ∂(samples f n) := by
  have := isProbabilityMeasure_samples hf n
  have := isProbabilityMeasure_unitVolume
  exact integral_integral_swap (integrable_prod_estimator_sub hf hn hh)

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) (hg2 : Integrable (fun ω => (g ω) ^ 2) μ) :
    ∫ ω, |g ω| ∂μ ≤ Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  set I2 := ∫ ω, (g ω) ^ 2 ∂μ
  have hI2_nonneg : 0 ≤ I2 := integral_nonneg fun ω => sq_nonneg (g ω)
  set c := Real.sqrt I2
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg I2
  have hc_sq : c ^ 2 = I2 := Real.sq_sqrt hI2_nonneg
  by_cases hc0 : c = 0
  · have hI2_0 : I2 = 0 := by rw [← hc_sq, hc0]; ring
    have hae : ∀ᵐ ω ∂μ, (g ω) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg (g ω)) hg2).mp hI2_0
    have hae_abs : ∀ᵐ ω ∂μ, |g ω| = 0 := hae.mono fun ω hω => by
      simp [sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae hae_abs, integral_zero, hc0]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    have hpt : ∀ ω, 2 * c * |g ω| ≤ c ^ 2 + (g ω) ^ 2 := fun ω => by
      nlinarith [sq_nonneg (c - |g ω|), sq_abs (g ω)]
    have hint_le : ∫ ω, (2 * c * |g ω|) ∂μ ≤ ∫ ω, (c ^ 2 + (g ω) ^ 2) ∂μ :=
      integral_mono ((hg.abs).const_mul (2 * c)) ((integrable_const _).add hg2) hpt
    rw [integral_const_mul, integral_add (integrable_const _) hg2, integral_const,
      probReal_univ, one_smul] at hint_le
    change 2 * c * ∫ ω, |g ω| ∂μ ≤ c ^ 2 + I2 at hint_le
    rw [← hc_sq] at hint_le
    nlinarith

private lemma measurable_μhat {f : ℝ → ℝ} (hf : IsDensity f) (h : ℝ) :
    Measurable (μhat f h) := by
  have hm : Measurable (Function.uncurry fun x y : ℝ => box h (x - y) * f y) :=
    ((measurable_box h).comp (measurable_fst.sub measurable_snd)).mul (hf.1.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma μhat_nonneg {f : ℝ → ℝ} (hf : IsDensity f) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ μhat f h x := by
  refine setIntegral_nonneg measurableSet_unitInterval fun y hy => ?_
  exact mul_nonneg (box_nonneg hh _) (hf.2.1 y hy)

private lemma μhat_le {f : ℝ → ℝ} (hf : IsDensity f) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    μhat f h x ≤ (2 * h)⁻¹ := by
  have h1 : ∀ y ∈ OMA.S_mo_282659.unitInterval, box h (x - y) * f y ≤ (2 * h)⁻¹ * f y := fun y hy =>
    mul_le_mul_of_nonneg_right (box_le hh _) (hf.2.1 y hy)
  have hle : ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) * f y ≤ ∫ y in OMA.S_mo_282659.unitInterval, (2 * h)⁻¹ * f y := by
    refine setIntegral_mono_on ?_ (hf.2.2.1.const_mul _) measurableSet_unitInterval h1
    refine hf.2.2.1.abs.const_mul (2 * h)⁻¹ |>.mono ?_ ?_
    · exact (((measurable_box h).comp (measurable_const.sub measurable_id)).mul hf.1).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_unitInterval] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (box_nonneg hh _) (hf.2.1 y hy)),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      exact mul_le_mul (box_le hh _) (le_abs_self _) (hf.2.1 y hy) (by positivity)
  rw [integral_const_mul, hf.2.2.2, mul_one] at hle
  exact hle

private lemma integral_μhat_le_one {f : ℝ → ℝ} (hf : IsDensity f) {h : ℝ} (hh : 0 < h) :
    ∫ x in OMA.S_mo_282659.unitInterval, μhat f h x ≤ 1 := by
  have := isProbabilityMeasure_unitVolume
  have hprod : Integrable (Function.uncurry fun x y : ℝ => box h (x - y) * f y)
      ((volume.restrict OMA.S_mo_282659.unitInterval).prod (volume.restrict OMA.S_mo_282659.unitInterval)) := by
    have hm : Measurable (Function.uncurry fun x y : ℝ => box h (x - y) * f y) :=
      ((measurable_box h).comp (measurable_fst.sub measurable_snd)).mul (hf.1.comp measurable_snd)
    have hdom : Integrable (fun p : ℝ × ℝ => (2 * h)⁻¹ * |f p.2|)
        ((volume.restrict OMA.S_mo_282659.unitInterval).prod (volume.restrict OMA.S_mo_282659.unitInterval)) :=
      (hf.2.2.1.abs.const_mul (2 * h)⁻¹).comp_snd (μ := volume.restrict OMA.S_mo_282659.unitInterval)
    have h2h : 0 ≤ (2 * h)⁻¹ := inv_nonneg.mpr (by linarith)
    refine hdom.mono hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
    dsimp only [Function.uncurry]
    calc ‖box h (x - y) * f y‖
        = box h (x - y) * |f y| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (box_nonneg hh _)]
      _ ≤ (2 * h)⁻¹ * |f y| := mul_le_mul_of_nonneg_right (box_le hh _) (abs_nonneg _)
      _ = ‖(2 * h)⁻¹ * |f y|‖ := (Real.norm_of_nonneg (mul_nonneg h2h (abs_nonneg _))).symm
  have hswap : ∫ x in OMA.S_mo_282659.unitInterval, μhat f h x =
      ∫ y in OMA.S_mo_282659.unitInterval, f y * (∫ x in OMA.S_mo_282659.unitInterval, box h (x - y)) := by
    unfold μhat
    rw [integral_integral_swap hprod]
    refine setIntegral_congr_fun measurableSet_unitInterval fun y _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_unitInterval fun x _ => by ring
  rw [hswap]
  have hle : ∫ y in OMA.S_mo_282659.unitInterval, f y * (∫ x in OMA.S_mo_282659.unitInterval, box h (x - y)) ≤
      ∫ y in OMA.S_mo_282659.unitInterval, f y := by
    refine setIntegral_mono_on ?_ hf.2.2.1 measurableSet_unitInterval fun y hy => ?_
    · refine hf.2.2.1.abs.mono ?_ ?_
      · exact (hf.1.mul (((measurable_box h).comp
          (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_left'.measurable)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_unitInterval] with y hy
        calc ‖f y * ∫ x in OMA.S_mo_282659.unitInterval, box h (x - y)‖
            = f y * ∫ x in OMA.S_mo_282659.unitInterval, box h (x - y) :=
              Real.norm_of_nonneg (mul_nonneg (hf.2.1 y hy)
                (setIntegral_nonneg measurableSet_unitInterval fun x _ => box_nonneg hh _))
          _ ≤ f y * 1 := mul_le_mul_of_nonneg_left (integral_box_le_one hh y) (hf.2.1 y hy)
          _ = |f y| := by rw [mul_one, abs_of_nonneg (hf.2.1 y hy)]
          _ = ‖|f y|‖ := (Real.norm_of_nonneg (abs_nonneg _)).symm
    · calc f y * ∫ x in OMA.S_mo_282659.unitInterval, box h (x - y) ≤ f y * 1 :=
            mul_le_mul_of_nonneg_left (integral_box_le_one hh y) (hf.2.1 y hy)
        _ = f y := mul_one _
  exact le_trans hle (le_of_eq hf.2.2.2)

private lemma pointwise_variance_bound {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n)
    {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∫ z, (estimator h z x - μhat f h x) ^ 2 ∂(samples f n) ≤
      (2 * (n : ℝ) * h)⁻¹ * μhat f h x := by
  have := isProbabilityMeasure_density hf
  have := isProbabilityMeasure_samples hf n
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun i z => box h (x - z i) - μhat f h x
  have hY_meas : Measurable (fun y : ℝ => box h (x - y) - μhat f h x) :=
    ((measurable_box h).comp (measurable_const.sub measurable_id)).sub measurable_const
  have hY_bdd : ∀ y, |box h (x - y) - μhat f h x| ≤ (2 * h)⁻¹ + (2 * h)⁻¹ := fun y =>
    le_trans (abs_sub _ _) (add_le_add (by rw [abs_of_nonneg (box_nonneg hh _)]; exact box_le hh _)
      (by rw [abs_of_nonneg (μhat_nonneg hf hh x)]; exact μhat_le hf hh x))
  have hY_mean : ∫ y, (box h (x - y) - μhat f h x) ∂(ν f) = 0 := by
    have hbox_int := integrable_density_of_bdd (g := fun y => box h (x - y)) hf
      (measurable_box_sub h x)
      (fun y => by rw [abs_of_nonneg (box_nonneg hh _)]; exact box_le hh _)
    rw [integral_sub hbox_int (integrable_const _), μhat_eq_integral_density hf hh x,
      integral_const, probReal_univ, one_smul, sub_self]
  have hY_int : ∀ i j : Fin n, Integrable (fun z => Y i z * Y j z) (samples f n) := by
    intro i j
    refine Integrable.of_bound
      ((hY_meas.comp (measurable_pi_apply i)).mul
        (hY_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
      (((2 * h)⁻¹ + (2 * h)⁻¹) * ((2 * h)⁻¹ + (2 * h)⁻¹))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hY_bdd _) (hY_bdd _) (abs_nonneg _) (by positivity)
  have hexp : ∀ z : Fin n → ℝ,
      (estimator h z x - μhat f h x) ^ 2 =
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, Y i z * Y j z := by
    intro z
    have hsum : estimator h z x - μhat f h x = (∑ i : Fin n, Y i z) / (n : ℝ) := by
      unfold estimator
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    rw [hsum, div_pow, sq, Finset.sum_mul_sum, div_eq_mul_inv, mul_comm]
  simp_rw [hexp]
  rw [integral_const_mul]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hY_int i j))]
  have hterm : ∀ i : Fin n,
      ∫ z, (∑ j : Fin n, Y i z * Y j z) ∂(samples f n) =
        ∫ y, (box h (x - y) - μhat f h x) ^ 2 ∂(ν f) := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ => hY_int i j)]
    have hij : ∀ j : Fin n,
        ∫ z, Y i z * Y j z ∂(samples f n) =
          if j = i then ∫ y, (box h (x - y) - μhat f h x) ^ 2 ∂(ν f) else 0 := by
      intro j
      split_ifs with hji
      · subst j
        simp_rw [Y, ← sq]
        exact integral_samples_eval (g := fun y => (box h (x - y) - μhat f h x) ^ 2) hf i
          (hY_meas.pow_const 2)
          (fun y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd y) 2)
      · rw [integral_samples_eval_mul hf (Ne.symm hji) hY_meas hY_bdd hY_meas hY_bdd,
          hY_mean, mul_zero]
    simp [hij]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hvar_le : ∫ y, (box h (x - y) - μhat f h x) ^ 2 ∂(ν f) ≤ (2 * h)⁻¹ * μhat f h x := by
    have hbox_int := integrable_density_of_bdd (g := fun y => box h (x - y)) hf
      (measurable_box_sub h x)
      (fun y => by rw [abs_of_nonneg (box_nonneg hh _)]; exact box_le hh _)
    have hbox2_int := integrable_density_of_bdd (g := fun y => (box h (x - y)) ^ 2) hf
      ((measurable_box_sub h x).pow_const 2)
      (fun y => by rw [abs_pow, abs_of_nonneg (box_nonneg hh _)]; exact pow_le_pow_left₀ (box_nonneg hh _) (box_le hh _) 2)
    have hident : ∀ y, (box h (x - y) - μhat f h x) ^ 2 =
        (box h (x - y)) ^ 2 - 2 * μhat f h x * box h (x - y) + (μhat f h x) ^ 2 := fun y => by ring
    simp_rw [hident]
    rw [integral_add (f := fun y => (box h (x - y)) ^ 2 - 2 * μhat f h x * box h (x - y))
        (g := fun _ => (μhat f h x) ^ 2) ((hbox2_int).sub (hbox_int.const_mul _)) (integrable_const _),
      integral_sub (f := fun y => (box h (x - y)) ^ 2) (g := fun y => 2 * μhat f h x * box h (x - y))
        hbox2_int (hbox_int.const_mul _),
      integral_const_mul, μhat_eq_integral_density hf hh x,
      integral_const, probReal_univ, one_smul]
    simp_rw [box_sq]
    rw [integral_const_mul, μhat_eq_integral_density hf hh x]
    nlinarith [sq_nonneg (μhat f h x)]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∫ y, (box h (x - y) - μhat f h x) ^ 2 ∂(ν f))
      ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ((2 * h)⁻¹ * μhat f h x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar_le hn0.le) (by positivity)
    _ = (2 * (n : ℝ) * h)⁻¹ * μhat f h x := by
        field_simp

private lemma risk_le_bias_add_var {f : ℝ → ℝ} (hf : IsDensity f) {n : ℕ} (hn : 0 < n)
    {h : ℝ} (hh : 0 < h) :
    risk f n h ≤ (∫ x in OMA.S_mo_282659.unitInterval, |μhat f h x - f x|) + (Real.sqrt (2 * (n : ℝ) * h))⁻¹ := by
  have := isProbabilityMeasure_samples hf n
  have := isProbabilityMeasure_unitVolume
  rw [risk_eq_swap hf hn hh]
  have hpt : ∀ x, ∫ z, |estimator h z x - f x| ∂(samples f n) ≤
      |μhat f h x - f x| + ∫ z, |estimator h z x - μhat f h x| ∂(samples f n) := by
    intro x
    have hint1 : Integrable (fun _ : Fin n → ℝ => |μhat f h x - f x|) (samples f n) :=
      integrable_const _
    have hint2 : Integrable (fun z : Fin n → ℝ => |estimator h z x - μhat f h x|) (samples f n) := by
      refine Integrable.of_bound
        ((continuous_abs.measurable.comp ((measurable_estimator h).comp (measurable_id.prodMk measurable_const) |>.sub measurable_const)).aestronglyMeasurable)
        ((2 * h)⁻¹ + (2 * h)⁻¹) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact le_trans (abs_sub _ _) (add_le_add (abs_estimator_le hn hh z x)
        (by rw [abs_of_nonneg (μhat_nonneg hf hh x)]; exact μhat_le hf hh x))
    calc ∫ z, |estimator h z x - f x| ∂(samples f n)
        ≤ ∫ z, (|μhat f h x - f x| + |estimator h z x - μhat f h x|) ∂(samples f n) := by
          refine integral_mono ?_ (hint1.add hint2) fun z => ?_
          · refine Integrable.of_bound
              ((continuous_abs.measurable.comp ((measurable_estimator h).comp (measurable_id.prodMk measurable_const) |>.sub measurable_const)).aestronglyMeasurable)
              ((2 * h)⁻¹ + |f x|) (Filter.Eventually.of_forall fun z => ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact le_trans (abs_sub _ _) (add_le_add (abs_estimator_le hn hh z x) le_rfl)
          · calc |estimator h z x - f x|
                = |(μhat f h x - f x) + (estimator h z x - μhat f h x)| := by ring_nf
              _ ≤ |μhat f h x - f x| + |estimator h z x - μhat f h x| := abs_add_le _ _
      _ = |μhat f h x - f x| + ∫ z, |estimator h z x - μhat f h x| ∂(samples f n) := by
          rw [integral_add hint1 hint2, integral_const, probReal_univ, one_smul]
  let g_var : ℝ → ℝ := fun x => Real.sqrt ((2 * (n : ℝ) * h)⁻¹ * μhat f h x)
  have hvar_x : ∀ x, ∫ z, |estimator h z x - μhat f h x| ∂(samples f n) ≤ g_var x := by
    intro x
    have hm_est : Measurable (fun z : Fin n → ℝ => estimator h z x - μhat f h x) :=
      ((measurable_estimator h).comp (measurable_id.prodMk measurable_const)).sub measurable_const
    have hint1 : Integrable (fun z : Fin n → ℝ => estimator h z x - μhat f h x) (samples f n) :=
      Integrable.of_bound hm_est.aestronglyMeasurable ((2 * h)⁻¹ + (2 * h)⁻¹)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]
          exact le_trans (abs_sub _ _) (add_le_add (abs_estimator_le hn hh z x)
            (by rw [abs_of_nonneg (μhat_nonneg hf hh x)]; exact μhat_le hf hh x)))
    have hint2 : Integrable (fun z : Fin n → ℝ => (estimator h z x - μhat f h x) ^ 2) (samples f n) :=
      Integrable.of_bound (hm_est.pow_const 2).aestronglyMeasurable (((2 * h)⁻¹ + (2 * h)⁻¹) ^ 2)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (abs_sub _ _)
            (add_le_add (abs_estimator_le hn hh z x)
              (by rw [abs_of_nonneg (μhat_nonneg hf hh x)]; exact μhat_le hf hh x))) 2)
    exact le_trans (integral_abs_le_sqrt_integral_sq hint1 hint2)
      (Real.sqrt_le_sqrt (pointwise_variance_bound hf hn hh x))
  have hint_lhs : Integrable (fun x => ∫ z, |estimator h z x - f x| ∂(samples f n))
      (volume.restrict OMA.S_mo_282659.unitInterval) :=
    (integrable_prod_estimator_sub hf hn hh).integral_prod_right
  have hint_bias : Integrable (fun x => |μhat f h x - f x|) (volume.restrict OMA.S_mo_282659.unitInterval) := by
    have hm : Measurable (fun x => |μhat f h x - f x|) :=
      continuous_abs.measurable.comp ((measurable_μhat hf h).sub hf.1)
    refine ((integrable_const (2 * h)⁻¹).add hf.2.2.1.abs).mono hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hnn : 0 ≤ (2 * h)⁻¹ + |f x| := add_nonneg (inv_nonneg.mpr (by linarith)) (abs_nonneg _)
    calc ‖|μhat f h x - f x|‖
        = |μhat f h x - f x| := Real.norm_of_nonneg (abs_nonneg _)
      _ ≤ |μhat f h x| + |f x| := abs_sub _ _
      _ ≤ (2 * h)⁻¹ + |f x| := add_le_add
          (by rw [abs_of_nonneg (μhat_nonneg hf hh x)]; exact μhat_le hf hh x) le_rfl
      _ = ‖(2 * h)⁻¹ + |f x|‖ := (Real.norm_of_nonneg hnn).symm
  have hg_var_meas : Measurable g_var :=
    Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_μhat hf h))
  have hg_var_bdd : ∀ x, |g_var x| ≤ Real.sqrt ((2 * (n : ℝ) * h)⁻¹ * (2 * h)⁻¹) := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (μhat_le hf hh x) (by positivity))
  have hint_g_var : Integrable g_var (volume.restrict OMA.S_mo_282659.unitInterval) :=
    Integrable.of_bound hg_var_meas.aestronglyMeasurable _ (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hg_var_bdd x)
  have hint_g_var2 : Integrable (fun x => (g_var x) ^ 2) (volume.restrict OMA.S_mo_282659.unitInterval) :=
    Integrable.of_bound (hg_var_meas.pow_const 2).aestronglyMeasurable
      ((Real.sqrt ((2 * (n : ℝ) * h)⁻¹ * (2 * h)⁻¹)) ^ 2) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_var_bdd x) 2)
  have h1 : ∫ x in OMA.S_mo_282659.unitInterval, ∫ z, |estimator h z x - f x| ∂(samples f n) ≤
      ∫ x in OMA.S_mo_282659.unitInterval, (|μhat f h x - f x| + g_var x) :=
    integral_mono hint_lhs (hint_bias.add hint_g_var) fun x =>
      le_trans (hpt x) (add_le_add le_rfl (hvar_x x))
  rw [integral_add hint_bias hint_g_var] at h1
  have h2 : ∫ x in OMA.S_mo_282659.unitInterval, g_var x ≤ (Real.sqrt (2 * (n : ℝ) * h))⁻¹ := by
    have hcs := integral_abs_le_sqrt_integral_sq hint_g_var hint_g_var2
    have hsq_eq : ∀ x, |g_var x| = g_var x := fun x => abs_of_nonneg (Real.sqrt_nonneg _)
    simp_rw [hsq_eq] at hcs
    have hsq2 : ∀ x, (g_var x) ^ 2 = (2 * (n : ℝ) * h)⁻¹ * μhat f h x := fun x =>
      Real.sq_sqrt (mul_nonneg (by positivity) (μhat_nonneg hf hh x))
    simp_rw [hsq2, integral_const_mul] at hcs
    have hle : Real.sqrt ((2 * (n : ℝ) * h)⁻¹ * ∫ x in OMA.S_mo_282659.unitInterval, μhat f h x) ≤
        Real.sqrt ((2 * (n : ℝ) * h)⁻¹ * 1) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_μhat_le_one hf hh) (by positivity))
    rw [mul_one, Real.sqrt_inv] at hle
    exact le_trans hcs hle
  linarith

private lemma integral_box_unitInterval {h : ℝ} (hh : 0 < h) (x : ℝ) (hx : x ∈ OMA.S_mo_282659.unitInterval) :
    ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) = (min 1 (x + h) - max 0 (x - h)) / (2 * h) := by
  have heq : ∀ y, box h (x - y) = (Set.Icc (x - h) (x + h)).indicator (fun _ => (2 * h)⁻¹) y :=
    box_sub_eq_indicator h x
  simp_rw [heq]
  have hle : max 0 (x - h) ≤ min 1 (x + h) := by
    rw [le_min_iff, max_le_iff, max_le_iff]
    exact ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hvol : volume (OMA.S_mo_282659.unitInterval ∩ Set.Icc (x - h) (x + h)) =
      ENNReal.ofReal (min 1 (x + h) - max 0 (x - h)) := by
    rw [OMA.S_mo_282659.unitInterval, Set.Icc_inter_Icc, Real.volume_Icc]
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
    hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma integral_one_sub_box_unitInterval {h : ℝ} (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    ∫ x in OMA.S_mo_282659.unitInterval, (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) = h / 2 := by
  have hIcc : ∫ x in OMA.S_mo_282659.unitInterval, (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) =
      ∫ x in (0 : ℝ)..1, (1 - (min 1 (x + h) - max 0 (x - h)) / (2 * h)) := by
    rw [OMA.S_mo_282659.unitInterval, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    change 1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) = _
    rw [integral_box_unitInterval hh x ⟨hx.1.le, hx.2⟩]
  rw [hIcc]
  let g : ℝ → ℝ := fun x => 1 - (min 1 (x + h) - max 0 (x - h)) / (2 * h)
  have hg_cont : Continuous g := by
    refine continuous_const.sub (Continuous.div_const ?_ _)
    exact (continuous_const.min (continuous_id.add continuous_const)).sub
      (continuous_const.max (continuous_id.sub continuous_const))
  have hi1 : IntervalIntegrable g volume 0 h := hg_cont.intervalIntegrable 0 h
  have hi2 : IntervalIntegrable g volume h (1 - h) := hg_cont.intervalIntegrable h (1 - h)
  have hi3 : IntervalIntegrable g volume (1 - h) 1 := hg_cont.intervalIntegrable (1 - h) 1
  have hi12 : IntervalIntegrable g volume 0 (1 - h) := hi1.trans hi2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi12 hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hpart1 : ∫ x in (0 : ℝ)..h, g x = h / 4 := by
    have hcongr : ∫ x in (0 : ℝ)..h, g x = ∫ x in (0 : ℝ)..h, ((h - x) / (2 * h)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hh.le] at hx
      have h1 : min 1 (x + h) = x + h := min_eq_right (by linarith [hx.2, hh2])
      have h2 : max 0 (x - h) = 0 := max_eq_left (by linarith [hx.2])
      dsimp [g]
      rw [h1, h2]
      field_simp
      ring
    rw [hcongr]
    simp_rw [div_eq_mul_inv, sub_mul]
    rw [intervalIntegral.integral_sub (f := fun _ => h * (2 * h)⁻¹)
      (g := fun x => x * (2 * h)⁻¹)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      integral_id, sub_zero, smul_eq_mul]
    field_simp
    ring
  have hpart2 : ∫ x in h..(1 - h), g x = 0 := by
    have hcongr : ∫ x in h..(1 - h), g x = ∫ _x in h..(1 - h), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      have h1 : min 1 (x + h) = x + h := min_eq_right (by linarith [hx.2])
      have h2 : max 0 (x - h) = x - h := max_eq_right (by linarith [hx.1])
      dsimp [g]
      rw [h1, h2]
      field_simp
      ring
    rw [hcongr, intervalIntegral.integral_zero]
  have hpart3 : ∫ x in (1 - h)..1, g x = h / 4 := by
    have hcongr : ∫ x in (1 - h)..1, g x = ∫ x in (1 - h)..1, ((x - (1 - h)) / (2 * h)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      have h1 : min 1 (x + h) = 1 := min_eq_left (by linarith [hx.1])
      have h2 : max 0 (x - h) = x - h := max_eq_right (by linarith [hx.1, hh2])
      dsimp [g]
      rw [h1, h2]
      field_simp
      ring
    rw [hcongr]
    simp_rw [div_eq_mul_inv]
    have hsub_int : ∫ x in (1 - h)..1, (x - (1 - h)) * (2 * h)⁻¹ =
        ∫ x in (1 - h)..1, (x * (2 * h)⁻¹ - (1 - h) * (2 * h)⁻¹) := by
      refine intervalIntegral.integral_congr fun x _ => sub_mul _ _ _
    rw [hsub_int, intervalIntegral.integral_sub (f := fun x => x * (2 * h)⁻¹)
      (g := fun _ => (1 - h) * (2 * h)⁻¹)
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp
    ring
  rw [hpart1, hpart2, hpart3]
  ring

private lemma isDensity_one : IsDensity (fun _ : ℝ => 1) := by
  refine ⟨measurable_const, fun _ _ => zero_le_one, integrableOn_const (by rw [OMA.S_mo_282659.unitInterval, Real.volume_Icc]; simp), ?_⟩
  rw [setIntegral_const, OMA.S_mo_282659.unitInterval, Real.volume_real_Icc]
  norm_num

private lemma measurable_integral_box (h : ℝ) :
    Measurable (fun x => ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) :=
  ((measurable_box h).comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

private lemma part3_lower (n : ℕ) (h : ℝ) (hn : 0 < n) (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    h / 2 ≤ risk (fun _ => 1) n h := by
  have := isProbabilityMeasure_samples isDensity_one n
  have := isProbabilityMeasure_unitVolume
  rw [risk_eq_swap isDensity_one hn hh]
  have hbias : ∀ x ∈ OMA.S_mo_282659.unitInterval, 1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) ≤
      ∫ z, |estimator h z x - 1| ∂(samples (fun _ => 1) n) := by
    intro x _
    have hint_est : Integrable (fun z : Fin n → ℝ => estimator h z x)
        (samples (fun _ => 1) n) :=
      Integrable.of_bound
        ((measurable_estimator h).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (2 * h)⁻¹ (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]
          exact abs_estimator_le hn hh z x)
    have hmean : ∫ z, (estimator h z x - 1) ∂(samples (fun _ => 1) n) =
        (∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) - 1 := by
      rw [integral_sub hint_est (integrable_const _),
        integral_estimator isDensity_one hn hh x, integral_const, probReal_univ, one_smul]
      simp [μhat]
    have hle1 : ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) ≤ 1 := integral_box_sub_le_one hh x
    calc 1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)
        = |∫ z, (estimator h z x - 1) ∂(samples (fun _ => 1) n)| := by
          rw [hmean, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
      _ ≤ ∫ z, |estimator h z x - 1| ∂(samples (fun _ => 1) n) :=
          abs_integral_le_integral_abs
  have hleft_int : IntegrableOn (fun x => 1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) OMA.S_mo_282659.unitInterval := by
    refine (integrable_const _).sub ?_
    exact Integrable.of_bound (measurable_integral_box h).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_unitInterval fun y _ => box_nonneg hh _)]
      exact integral_box_sub_le_one hh x)
  have hmono : ∫ x in OMA.S_mo_282659.unitInterval, (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) ≤
      ∫ x in OMA.S_mo_282659.unitInterval, ∫ z, |estimator h z x - 1| ∂(samples (fun _ => 1) n) :=
    setIntegral_mono_on hleft_int
      (integrable_prod_estimator_sub isDensity_one hn hh).integral_prod_right
      measurableSet_unitInterval hbias
  rw [integral_one_sub_box_unitInterval hh hh2] at hmono
  exact hmono

private lemma integral_abs_sub_box {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∫ y in (x - h)..(x + h), |y - x| = h ^ 2 := by
  have hshift : ∫ y in (x - h)..(x + h), |y - x| = ∫ u in (-h)..h, |u| := by
    have h1 := intervalIntegral.integral_comp_sub_right (fun u => |u|) x (a := x - h) (b := x + h)
    simpa [sub_sub_cancel_left, add_sub_cancel_left] using h1
  rw [hshift]
  have hi1 : IntervalIntegrable (fun u : ℝ => |u|) volume (-h) 0 :=
    continuous_abs.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u : ℝ => |u|) volume 0 h :=
    continuous_abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hp1 : ∫ u in (-h)..0, |u| = h ^ 2 / 2 := by
    have hc : ∫ u in (-h)..0, |u| = ∫ u in (-h)..0, -u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact abs_of_nonpos hu.2
    rw [hc, intervalIntegral.integral_neg, integral_id]
    ring
  have hp2 : ∫ u in (0 : ℝ)..h, |u| = h ^ 2 / 2 := by
    have hc : ∫ u in (0 : ℝ)..h, |u| = ∫ u in (0 : ℝ)..h, u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hh.le] at hu
      exact abs_of_nonneg hu.1
    rw [hc, integral_id]
    ring
  rw [hp1, hp2]
  ring

private lemma part1_lipschitz (f : ℝ → ℝ) (n : ℕ) (h L M : ℝ)
    (hf : IsDensity f) (hn : 0 < n) (hh : 0 < h) (hh2 : h ≤ 1 / 2)
    (hL : 0 ≤ L) (hM : ∀ x ∈ OMA.S_mo_282659.unitInterval, f x ≤ M)
    (hLip : ∀ x ∈ OMA.S_mo_282659.unitInterval, ∀ y ∈ OMA.S_mo_282659.unitInterval, |f x - f y| ≤ L * |x - y|) :
    risk f n h ≤ (L + M) * h / 2 + (Real.sqrt (2 * (n : ℝ) * h))⁻¹ := by
  have := isProbabilityMeasure_unitVolume
  refine le_trans (risk_le_bias_add_var hf hn hh) (add_le_add ?_ le_rfl)
  have hpt : ∀ x ∈ OMA.S_mo_282659.unitInterval,
      |μhat f h x - f x| ≤ L * h / 2 + M * (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) := by
    intro x hx
    have hdecomp : μhat f h x - f x =
        (∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) * (f y - f x)) -
          f x * (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) := by
      have h1 : IntegrableOn (fun y => box h (x - y) * f y) OMA.S_mo_282659.unitInterval := by
        refine (hf.2.2.1.abs.const_mul (2 * h)⁻¹).mono ?_ ?_
        · exact (((measurable_box h).comp (measurable_const.sub measurable_id)).mul hf.1).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_unitInterval] with y hy
          have h2h : 0 ≤ (2 * h)⁻¹ := inv_nonneg.mpr (by linarith)
          calc ‖box h (x - y) * f y‖
              = box h (x - y) * |f y| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (box_nonneg hh _)]
            _ ≤ (2 * h)⁻¹ * |f y| := mul_le_mul_of_nonneg_right (box_le hh _) (abs_nonneg _)
            _ = ‖(2 * h)⁻¹ * |f y|‖ := (Real.norm_of_nonneg (mul_nonneg h2h (abs_nonneg _))).symm
      have h2 : IntegrableOn (fun y => box h (x - y) * f x) OMA.S_mo_282659.unitInterval :=
        (integrableOn_box hh x).mul_const (f x)
      unfold μhat
      simp_rw [mul_sub]
      rw [integral_sub h1 h2, integral_mul_const]
      ring
    have hterm1 : |∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) * (f y - f x)| ≤ L * h / 2 := by
      have hbox_abs : ∫ y in OMA.S_mo_282659.unitInterval, |box h (x - y) * (f y - f x)| ≤
          ∫ y in Set.Icc (x - h) (x + h), (2 * h)⁻¹ * (L * |y - x|) := by
        have hdom_Icc : IntegrableOn (fun y => (2 * h)⁻¹ * (L * |y - x|)) (Set.Icc (x - h) (x + h)) := by
          rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
          exact (continuous_const.mul (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _
        calc ∫ y in OMA.S_mo_282659.unitInterval, |box h (x - y) * (f y - f x)|
            ≤ ∫ y in OMA.S_mo_282659.unitInterval, (Set.Icc (x - h) (x + h)).indicator (fun y => (2 * h)⁻¹ * (L * |y - x|)) y := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_unitInterval fun y hy => ?_
              · have h1 : IntegrableOn (fun y => box h (x - y) * (f y - f x)) OMA.S_mo_282659.unitInterval := by
                  refine ((hf.2.2.1.abs.const_mul (2 * h)⁻¹).add ((integrableOn_box hh x).mul_const |f x|)).mono ?_ ?_
                  · exact (((measurable_box h).comp (measurable_const.sub measurable_id)).mul (hf.1.sub measurable_const)).aestronglyMeasurable
                  · filter_upwards [ae_restrict_mem measurableSet_unitInterval] with y _
                    have h2h : 0 ≤ (2 * h)⁻¹ := inv_nonneg.mpr (by linarith)
                    have hnn : 0 ≤ (2 * h)⁻¹ * |f y| + box h (x - y) * |f x| :=
                      add_nonneg (mul_nonneg h2h (abs_nonneg _)) (mul_nonneg (box_nonneg hh _) (abs_nonneg _))
                    calc ‖box h (x - y) * (f y - f x)‖
                        = box h (x - y) * |f y - f x| := by
                          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (box_nonneg hh _)]
                      _ ≤ box h (x - y) * (|f y| + |f x|) :=
                          mul_le_mul_of_nonneg_left (abs_sub _ _) (box_nonneg hh _)
                      _ ≤ (2 * h)⁻¹ * |f y| + box h (x - y) * |f x| := by
                          rw [mul_add]
                          exact add_le_add (mul_le_mul_of_nonneg_right (box_le hh _) (abs_nonneg _)) le_rfl
                      _ = ‖(2 * h)⁻¹ * |f y| + box h (x - y) * |f x|‖ := (Real.norm_of_nonneg hnn).symm
                exact h1.abs
              · exact (hdom_Icc.integrable_indicator measurableSet_Icc).restrict
              · rw [box_sub_eq_indicator]
                by_cases hm : y ∈ Set.Icc (x - h) (x + h)
                · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, abs_mul,
                    abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hLip x hx y hy) (by positivity)
                · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul, abs_zero]
          _ ≤ ∫ y, (Set.Icc (x - h) (x + h)).indicator (fun y => (2 * h)⁻¹ * (L * |y - x|)) y := by
              refine setIntegral_le_integral (hdom_Icc.integrable_indicator measurableSet_Icc)
                (Filter.Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => by positivity) y)
          _ = ∫ y in Set.Icc (x - h) (x + h), (2 * h)⁻¹ * (L * |y - x|) :=
              integral_indicator measurableSet_Icc
      refine le_trans abs_integral_le_integral_abs (le_trans hbox_abs ?_)
      rw [integral_const_mul, integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), integral_abs_sub_box hh x]
      exact le_of_eq (by field_simp)
    have hterm2 : |f x * (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y))| ≤
        M * (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)) := by
      have h1 : 0 ≤ 1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y) :=
        sub_nonneg.mpr (integral_box_sub_le_one hh x)
      rw [abs_mul, abs_of_nonneg (hf.2.1 x hx), abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_right (hM x hx) h1
    rw [hdecomp]
    exact le_trans (abs_sub _ _) (add_le_add hterm1 hterm2)
  have hint_l : IntegrableOn (fun x => |μhat f h x - f x|) OMA.S_mo_282659.unitInterval := by
    have hm : Measurable (fun x => |μhat f h x - f x|) :=
      continuous_abs.measurable.comp ((measurable_μhat hf h).sub hf.1)
    refine ((integrable_const (2 * h)⁻¹).add hf.2.2.1.abs).mono hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hnn : 0 ≤ (2 * h)⁻¹ + |f x| := add_nonneg (inv_nonneg.mpr (by linarith)) (abs_nonneg _)
    calc ‖|μhat f h x - f x|‖
        = |μhat f h x - f x| := Real.norm_of_nonneg (abs_nonneg _)
      _ ≤ |μhat f h x| + |f x| := abs_sub _ _
      _ ≤ (2 * h)⁻¹ + |f x| := add_le_add
          (by rw [abs_of_nonneg (μhat_nonneg hf hh x)]; exact μhat_le hf hh x) le_rfl
      _ = ‖(2 * h)⁻¹ + |f x|‖ := (Real.norm_of_nonneg hnn).symm
  have hint_sub : Integrable (fun x => 1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y))
      (volume.restrict OMA.S_mo_282659.unitInterval) := by
    refine (integrable_const _).sub ?_
    exact Integrable.of_bound (measurable_integral_box h).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_unitInterval fun y _ => box_nonneg hh _)]
      exact integral_box_sub_le_one hh x)
  have hint_r : IntegrableOn (fun x => L * h / 2 + M * (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y))) OMA.S_mo_282659.unitInterval :=
    (integrable_const _).add (hint_sub.const_mul M)
  calc ∫ x in OMA.S_mo_282659.unitInterval, |μhat f h x - f x|
      ≤ ∫ x in OMA.S_mo_282659.unitInterval, (L * h / 2 + M * (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y))) :=
        setIntegral_mono_on hint_l hint_r measurableSet_unitInterval hpt
    _ = L * h / 2 + M * (h / 2) := by
        rw [integral_add (f := fun _ => L * h / 2)
            (g := fun x => M * (1 - ∫ y in OMA.S_mo_282659.unitInterval, box h (x - y)))
            (integrable_const _) (hint_sub.const_mul M),
          setIntegral_const, OMA.S_mo_282659.unitInterval, Real.volume_real_Icc,
          integral_const_mul, ← OMA.S_mo_282659.unitInterval, integral_one_sub_box_unitInterval hh hh2]
        norm_num
    _ = (L + M) * h / 2 := by ring

private lemma abs_symm_diff_le {f : ℝ → ℝ} {M : ℝ} (hf2 : ContDiff ℝ 2 f)
    (hM : ∀ x, |deriv (deriv f) x| ≤ M) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |f (x + u) + f (x - u) - 2 * f x| ≤ M * u ^ 2 := by
  have hdiff1 : Differentiable ℝ f := hf2.differentiable (by decide)
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf2).2.2
  have hdiff2 : Differentiable ℝ (deriv f) := hf1.differentiable (by decide)
  let g : ℝ → ℝ := fun s => f (x + s) + f (x - s) - 2 * f x
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hderiv : ∀ s, HasDerivAt g (deriv f (x + s) - deriv f (x - s)) s := fun s => by
    have h1 : HasDerivAt (fun t => f (x + t)) (deriv f (x + s)) s := by
      have ha : HasDerivAt (fun t => x + t) 1 s := (hasDerivAt_id s).const_add x
      have hc : HasDerivAt (fun t => f (x + t)) (deriv f (x + s) * 1) s :=
        (hdiff1 (x + s)).hasDerivAt.comp s ha
      rwa [mul_one] at hc
    have h2 : HasDerivAt (fun t => f (x - t)) (-deriv f (x - s)) s := by
      have ha : HasDerivAt (fun t => x - t) (-1) s := (hasDerivAt_id s).const_sub x
      have hc : HasDerivAt (fun t => f (x - t)) (deriv f (x - s) * -1) s :=
        (hdiff1 (x - s)).hasDerivAt.comp s ha
      rwa [mul_neg_one] at hc
    simpa [g, sub_eq_add_neg] using (h1.add h2).sub_const (2 * f x)
  have hcont_g' : Continuous (fun s => deriv f (x + s) - deriv f (x - s)) :=
    (hdiff2.continuous.comp (continuous_const.add continuous_id)).sub
      (hdiff2.continuous.comp (continuous_const.sub continuous_id))
  have hftc : g u = ∫ s in (0 : ℝ)..u, (deriv f (x + s) - deriv f (x - s)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont_g'.intervalIntegrable 0 u)
    rw [hg0, sub_zero] at h
    exact h.symm
  have hbound : ∀ s ∈ Set.Icc 0 u, |deriv f (x + s) - deriv f (x - s)| ≤ 2 * M * s := by
    intro s hs
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv f) (s := Set.univ) (C := M)
      (fun y _ => (hdiff2 y).hasDerivAt.hasDerivWithinAt)
      (fun y _ => by simpa [Real.norm_eq_abs] using hM y)
      convex_univ (Set.mem_univ (x - s)) (Set.mem_univ (x + s))
    have hlen : ‖(x + s) - (x - s)‖ = 2 * s := by
      rw [Real.norm_eq_abs]
      have : (x + s) - (x - s) = 2 * s := by ring
      rw [this, abs_of_nonneg (by linarith [hs.1])]
    rw [Real.norm_eq_abs, hlen] at hlip
    linarith
  have hint_bnd : ∫ s in (0 : ℝ)..u, |deriv f (x + s) - deriv f (x - s)| ≤
      ∫ s in (0 : ℝ)..u, (2 * M * s) := by
    refine intervalIntegral.integral_mono_on hu
      (continuous_abs.comp hcont_g' |>.intervalIntegrable 0 u)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 u) hbound
  have hcalc : ∫ s in (0 : ℝ)..u, (2 * M * s) = M * u ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hle : |g u| ≤ ∫ s in (0 : ℝ)..u, |deriv f (x + s) - deriv f (x - s)| := by
    rw [hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hu
  exact le_trans hle (le_trans hint_bnd (le_of_eq hcalc))

private lemma part2_smooth (f : ℝ → ℝ) (n : ℕ) (h M : ℝ)
    (hf : IsDensity f) (hn : 0 < n) (hh : 0 < h)
    (hf2 : ContDiff ℝ 2 f) (hsupp : ∀ x ∉ OMA.S_mo_282659.unitInterval, f x = 0)
    (hM : ∀ x, |deriv (deriv f) x| ≤ M) :
    risk f n h ≤ M * h ^ 2 / 6 + (Real.sqrt (2 * (n : ℝ) * h))⁻¹ := by
  have := isProbabilityMeasure_unitVolume
  refine le_trans (risk_le_bias_add_var hf hn hh) (add_le_add ?_ le_rfl)
  have hcont_f : Continuous f := hf2.continuous
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hpt : ∀ x : ℝ, |μhat f h x - f x| ≤ M * h ^ 2 / 6 := by
    intro x
    have hμ_eq : μhat f h x = (2 * h)⁻¹ * ∫ u in (0 : ℝ)..h, (f (x + u) + f (x - u)) := by
      have h1 : μhat f h x = ∫ y, box h (x - y) * f y := by
        unfold μhat
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        rw [hsupp y hy, mul_zero]
      have h2 : ∫ y, box h (x - y) * f y = ∫ y in Set.Icc (x - h) (x + h), (2 * h)⁻¹ * f y := by
        have hind : ∀ y, box h (x - y) * f y =
            (Set.Icc (x - h) (x + h)).indicator (fun y => (2 * h)⁻¹ * f y) y := fun y => by
          rw [box_sub_eq_indicator]
          by_cases hm : y ∈ Set.Icc (x - h) (x + h)
          · simp [hm]
          · simp [hm]
        simp_rw [hind]
        exact integral_indicator measurableSet_Icc
      have h3 : ∫ y in Set.Icc (x - h) (x + h), (2 * h)⁻¹ * f y =
          (2 * h)⁻¹ * ∫ u in (-h)..h, f (x + u) := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith)]
        congr 1
        have hshift := intervalIntegral.integral_comp_add_left f x (a := -h) (b := h)
        simpa [add_comm, sub_eq_add_neg] using hshift.symm
      have h4 : ∫ u in (-h)..h, f (x + u) = ∫ u in (0 : ℝ)..h, (f (x + u) + f (x - u)) := by
        have hi1 : IntervalIntegrable (fun u => f (x + u)) volume (-h) 0 :=
          (hcont_f.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun u => f (x + u)) volume 0 h :=
          (hcont_f.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hrefl : ∫ u in (-h)..0, f (x + u) = ∫ u in (0 : ℝ)..h, f (x - u) := by
          have hc := intervalIntegral.integral_comp_neg (fun u => f (x + u)) (a := 0) (b := h)
          simpa [neg_zero, sub_eq_add_neg] using hc.symm
        rw [hrefl, add_comm]
        exact (intervalIntegral.integral_add hi2
          ((hcont_f.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
      rw [h1, h2, h3, h4]
    have hfx_eq : f x = (2 * h)⁻¹ * ∫ _u in (0 : ℝ)..h, (2 * f x) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp
    have hdiff_eq : μhat f h x - f x =
        (2 * h)⁻¹ * ∫ u in (0 : ℝ)..h, (f (x + u) + f (x - u) - 2 * f x) := by
      rw [hμ_eq]
      nth_rw 1 [hfx_eq]
      rw [← mul_sub]
      congr 1
      exact (intervalIntegral.integral_sub
        (((hcont_f.comp (continuous_const.add continuous_id)).add
          (hcont_f.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 h)
        (intervalIntegrable_const (μ := volume))).symm
    have hcont_sd : Continuous (fun u => f (x + u) + f (x - u) - 2 * f x) :=
      ((hcont_f.comp (continuous_const.add continuous_id)).add
        (hcont_f.comp (continuous_const.sub continuous_id))).sub continuous_const
    have hint_abs : ∫ u in (0 : ℝ)..h, |f (x + u) + f (x - u) - 2 * f x| ≤
        ∫ u in (0 : ℝ)..h, (M * u ^ 2) :=
      intervalIntegral.integral_mono_on hh.le
        (continuous_abs.comp hcont_sd |>.intervalIntegrable 0 h)
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 h)
        (fun u hu => abs_symm_diff_le hf2 hM x hu.1)
    have hcalc : ∫ u in (0 : ℝ)..h, (M * u ^ 2) = M * h ^ 3 / 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * h)⁻¹ * |∫ u in (0 : ℝ)..h, (f (x + u) + f (x - u) - 2 * f x)|
        ≤ (2 * h)⁻¹ * ∫ u in (0 : ℝ)..h, |f (x + u) + f (x - u) - 2 * f x| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hh.le) (by positivity)
      _ ≤ (2 * h)⁻¹ * (M * h ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left (le_trans hint_abs (le_of_eq hcalc)) (by positivity)
      _ = M * h ^ 2 / 6 := by
          field_simp
          ring
  have hint_l : IntegrableOn (fun x => |μhat f h x - f x|) OMA.S_mo_282659.unitInterval := by
    have hm : Measurable (fun x => |μhat f h x - f x|) :=
      continuous_abs.measurable.comp ((measurable_μhat hf h).sub hf.1)
    exact Integrable.of_bound hm.aestronglyMeasurable (M * h ^ 2 / 6)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact hpt x)
  calc ∫ x in OMA.S_mo_282659.unitInterval, |μhat f h x - f x|
      ≤ ∫ _x in OMA.S_mo_282659.unitInterval, (M * h ^ 2 / 6) :=
        setIntegral_mono_on hint_l (integrable_const _)
          measurableSet_unitInterval (fun x _ => hpt x)
    _ = M * h ^ 2 / 6 := by
        rw [setIntegral_const, OMA.S_mo_282659.unitInterval, Real.volume_real_Icc]
        norm_num

theorem solution : type_of% @OMA.S_mo_282659.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f n h L M hf hn hh hh2 hL hM hLip
    exact part1_lipschitz f n h L M hf hn hh hh2 hL hM hLip
  · intro f n h M hf hn hh _ hf2 hsupp hM
    exact part2_smooth f n h M hf hn hh hf2 hsupp hM
  · intro n h hn hh hh2
    exact part3_lower n h hn hh hh2

end Mo282659Proof

theorem OMA.solution : type_of% @OMA.S_mo_282659.main :=
  Mo282659Proof.solution
