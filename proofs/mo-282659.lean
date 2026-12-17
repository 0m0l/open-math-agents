import OMAStatements.S_mo_282659

/-!
# Expected L1 loss of a box-kernel density estimator on the unit interval (MO 282659)

We verify all three bounds for the box-kernel density estimator on `[0, 1]`.
First, for any probability density `f` supported on `[0, 1]`, the centered empirical estimator has
mean `g x = ∫ z in [0, 1], f z * box h (x - z)` and independent summands over the product
sampling measure. Using two applications of Cauchy–Schwarz, pairwise independence via the two-point
coordinate marginals, and Tonelli's theorem, the stochastic `L¹` term
`𝔼 ∫₀¹ |f̂(x) - g(x)| dx` is bounded above by `(2 * n * h)⁻¹/²`.

For the bias term `∫₀¹ |g(x) - f(x)| dx`:
1. When `f` is `L`-Lipschitz and bounded by `M` on `[0, 1]`, splitting `g x - f x` into the
   modulus-of-continuity term and the boundary coverage deficit `f x * (1 - ∫₀¹ box h (x - z) dz)`
   yields `L * h / 2 + M * h / 2`.
2. When `f` is `C²` on `ℝ`, vanishes outside `[0, 1]`, and satisfies `|f''| ≤ M`, integrating the
   second-order Taylor remainder `|f(x + u) - f(x) - u f'(x)| ≤ M u² / 2` over `[-h, h]` yields
   `M * h² / 6`.
3. For the uniform density `f ≡ 1`, Jensen's inequality gives
   `risk (fun _ => 1) n h ≥ ∫₀¹ (1 - ∫₀¹ box h (x - z) dz) dx = h / 2`.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.P_mo_282659

private noncomputable def μf (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict OMA.S_mo_282659.unitInterval).withDensity fun x => ENNReal.ofReal (f x)

private lemma measurableSet_unitInterval : MeasurableSet OMA.S_mo_282659.unitInterval :=
  measurableSet_Icc

private lemma volume_unitInterval : volume OMA.S_mo_282659.unitInterval = 1 := by
  simp [OMA.S_mo_282659.unitInterval, Real.volume_Icc]

private lemma unitInterval_ne_top : volume OMA.S_mo_282659.unitInterval ≠ ⊤ := by
  rw [volume_unitInterval]
  simp

private lemma volume_real_unitInterval : volume.real OMA.S_mo_282659.unitInterval = 1 := by
  simp [volume_unitInterval, measureReal_def]

private lemma isProbabilityMeasure_unitInterval :
    IsProbabilityMeasure (volume.restrict OMA.S_mo_282659.unitInterval) :=
  ⟨by simp [volume_unitInterval]⟩

private lemma isProbabilityMeasure_μf {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f) :
    IsProbabilityMeasure (μf f) := by
  refine ⟨?_⟩
  rw [μf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hae : ∀ᵐ x ∂(volume.restrict OMA.S_mo_282659.unitInterval), 0 ≤ f x :=
    ae_restrict_of_forall_mem measurableSet_unitInterval hf.2.1
  rw [← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 hae, hf.2.2.2, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_samples {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f)
    (n : ℕ) : IsProbabilityMeasure (OMA.S_mo_282659.samples f n) := by
  have := isProbabilityMeasure_μf hf
  change IsProbabilityMeasure (Measure.pi fun _ : Fin n => μf f)
  infer_instance

private lemma measurable_box (h : ℝ) : Measurable (OMA.S_mo_282659.box h) := by
  unfold OMA.S_mo_282659.box
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

private lemma box_nonneg {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ OMA.S_mo_282659.box h x := by
  unfold OMA.S_mo_282659.box
  split_ifs <;> positivity

private lemma box_le {h : ℝ} (hh : 0 < h) (x : ℝ) : OMA.S_mo_282659.box h x ≤ (2 * h)⁻¹ := by
  unfold OMA.S_mo_282659.box
  split_ifs
  · exact le_rfl
  · positivity

private lemma norm_box_le {h : ℝ} (hh : 0 < h) (x : ℝ) : ‖OMA.S_mo_282659.box h x‖ ≤ (2 * h)⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (box_nonneg hh x)]
  exact box_le hh x

private lemma box_eq_indicator {h : ℝ} (x : ℝ) :
    OMA.S_mo_282659.box h x = Set.indicator (Set.Icc (-h) h) (fun _ => (2 * h)⁻¹) x := by
  simp [OMA.S_mo_282659.box, Set.indicator, abs_le]

private lemma box_sub_eq_indicator (h x z : ℝ) :
    OMA.S_mo_282659.box h (x - z) =
      Set.indicator (Set.Icc (x - h) (x + h)) (fun _ => (2 * h)⁻¹) z := by
  unfold OMA.S_mo_282659.box
  simp only [Set.indicator, Set.mem_Icc, abs_le]
  split_ifs with h1 h2
  · rfl
  · exfalso; exact h2 ⟨by linarith, by linarith⟩
  · exfalso; exact h1 ⟨by linarith, by linarith⟩
  · rfl

private lemma measurable_estimator {n : ℕ} (h : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × ℝ => OMA.S_mo_282659.estimator h p.1 p.2) := by
  unfold OMA.S_mo_282659.estimator
  refine Measurable.div_const ?_ _
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_box h).comp (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst))

private lemma norm_estimator_le {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (z : Fin n → ℝ) (x : ℝ) : ‖OMA.S_mo_282659.estimator h z x‖ ≤ (2 * h)⁻¹ := by
  unfold OMA.S_mo_282659.estimator
  rw [Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => box_nonneg hh (x - z i)),
    abs_of_nonneg (Nat.cast_nonneg n)]
  have hsum : ∑ i : Fin n, OMA.S_mo_282659.box h (x - z i) ≤ (n : ℝ) * (2 * h)⁻¹ := by
    calc
      ∑ i : Fin n, OMA.S_mo_282659.box h (x - z i)
          ≤ ∑ _ : Fin n, (2 * h)⁻¹ := Finset.sum_le_sum fun i _ => box_le hh (x - z i)
      _ = (n : ℝ) * (2 * h)⁻¹ := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_div_of_nonneg_right hsum hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])

private lemma integral_μf {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f) (g : ℝ → ℝ) :
    ∫ z, g z ∂(μf f) = ∫ z in OMA.S_mo_282659.unitInterval, f z * g z := by
  rw [μf, integral_withDensity_eq_integral_toReal_smul hf.1.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  refine ae_restrict_of_forall_mem measurableSet_unitInterval fun z hz => ?_
  simp [ENNReal.toReal_ofReal (hf.2.1 z hz), smul_eq_mul]

private lemma map_eval_samples {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f)
    {n : ℕ} (i : Fin n) :
    (OMA.S_mo_282659.samples f n).map (fun z => z i) = μf f := by
  have := isProbabilityMeasure_μf hf
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have hpre : (fun z : Fin n → ℝ => z i) ⁻¹' s =
      Set.univ.pi (Function.update (fun _ => Set.univ) i s) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hz k
      by_cases hki : k = i
      · subst hki; simpa
      · simp [hki]
    · intro hz
      simpa using hz i
  have hpi : OMA.S_mo_282659.samples f n = Measure.pi (fun _ : Fin n => μf f) := rfl
  rw [hpre, hpi, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hki
    simp [hki, measure_univ]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma map_pair_samples {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (OMA.S_mo_282659.samples f n).map (fun z => (z i, z j)) = (μf f).prod (μf f) := by
  have := isProbabilityMeasure_μf hf
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  have hpre : (fun z : Fin n → ℝ => (z i, z j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (Function.update (Function.update (fun _ => Set.univ) i s) j t) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨hi, hj⟩ k
      by_cases hkj : k = j
      · subst hkj; simpa
      · by_cases hki : k = i
        · subst hki; simpa [hkj]
        · simp [hkj, hki]
    · intro hz
      exact ⟨by simpa [hij] using hz i, by simpa using hz j⟩
  have hpi : OMA.S_mo_282659.samples f n = Measure.pi (fun _ : Fin n => μf f) := rfl
  rw [hpre, hpi, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hi : Function.update (Function.update (fun _ : Fin n => Set.univ) i s) j t i = s := by
    simp [hij]
  have hj : Function.update (Function.update (fun _ : Fin n => Set.univ) i s) j t j = t := by
    simp
  have hrest : ∀ k ∈ (Finset.univ.erase i).erase j,
      μf f (Function.update (Function.update (fun _ : Fin n => Set.univ) i s) j t k) = 1 := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hkj, hki, measure_univ]
  rw [hi, hj, Finset.prod_eq_one hrest, mul_one]

private lemma cauchy_schwarz_prob {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {u : α → ℝ} (hu_meas : AEMeasurable u ν)
    (hu_bdd : ∃ C : ℝ, ∀ y, ‖u y‖ ≤ C) :
    (∫ y, |u y| ∂ν) ^ 2 ≤ ∫ y, (u y) ^ 2 ∂ν := by
  obtain ⟨C, hC⟩ := hu_bdd
  have h_abs_int : Integrable (fun y => |u y|) ν :=
    Integrable.of_bound hu_meas.aestronglyMeasurable.norm C
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
  have h_sq_int : Integrable (fun y => (u y) ^ 2) ν :=
    Integrable.of_bound (hu_meas.aestronglyMeasurable.pow 2) (C ^ 2)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_sq]
        have hy : |u y| ≤ C := by simpa [Real.norm_eq_abs] using hC y
        nlinarith [abs_nonneg (u y), sq_abs (u y)])
  let m : ℝ := ∫ y, |u y| ∂ν
  have hnonneg : 0 ≤ ∫ y, ((u y) ^ 2 - 2 * m * |u y| + m ^ 2) ∂ν := by
    refine integral_nonneg fun y => ?_
    rw [Pi.zero_apply]
    have hsq : 0 ≤ (|u y| - m) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (u y)]
  have hint_sub : Integrable (fun y => (u y) ^ 2 - 2 * m * |u y|) ν :=
    h_sq_int.sub (h_abs_int.const_mul (2 * m))
  have hsplit : ∫ y, ((u y) ^ 2 - 2 * m * |u y| + m ^ 2) ∂ν =
      (∫ y, (u y) ^ 2 ∂ν) - 2 * m * m + m ^ 2 := by
    have h1 : ∫ y, ((u y) ^ 2 - 2 * m * |u y| + m ^ 2) ∂ν =
        (∫ y, ((u y) ^ 2 - 2 * m * |u y|) ∂ν) + ∫ _, m ^ 2 ∂ν :=
      integral_add hint_sub (integrable_const (m ^ 2))
    have h2 : ∫ y, ((u y) ^ 2 - 2 * m * |u y|) ∂ν =
        (∫ y, (u y) ^ 2 ∂ν) - ∫ y, (2 * m * |u y|) ∂ν :=
      integral_sub h_sq_int (h_abs_int.const_mul (2 * m))
    have huniv : ν.real Set.univ = 1 := by simp [measureReal_def]
    rw [h1, h2, integral_const_mul, integral_const, smul_eq_mul, huniv, one_mul]
  rw [hsplit] at hnonneg
  linarith

private lemma integral_box_univ {h : ℝ} (hh : 0 < h) (z : ℝ) :
    ∫ x : ℝ, OMA.S_mo_282659.box h (x - z) = 1 := by
  rw [integral_sub_right_eq_self (OMA.S_mo_282659.box h) z]
  have hfun : OMA.S_mo_282659.box h =
      Set.indicator (Set.Icc (-h) h) (fun _ => (2 * h)⁻¹) :=
    funext box_eq_indicator
  rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  field_simp [hh.ne']
  ring

private lemma integral_box_sq_univ {h : ℝ} (hh : 0 < h) (z : ℝ) :
    ∫ x : ℝ, (OMA.S_mo_282659.box h (x - z)) ^ 2 = (2 * h)⁻¹ := by
  rw [integral_sub_right_eq_self (fun x => (OMA.S_mo_282659.box h x) ^ 2) z]
  have hfun : (fun x => (OMA.S_mo_282659.box h x) ^ 2) =
      Set.indicator (Set.Icc (-h) h) (fun _ => ((2 * h)⁻¹) ^ 2) := by
    ext x
    simp [box_eq_indicator, Set.indicator]
  rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  field_simp [hh.ne']
  ring

private noncomputable def kernelMean (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  ∫ z, OMA.S_mo_282659.box h (x - z) ∂(μf f)

private lemma measurable_kernelMean {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f) (h : ℝ) :
    Measurable (kernelMean f h) := by
  have := isProbabilityMeasure_μf hf
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => OMA.S_mo_282659.box h (p.1 - p.2)) :=
    ((measurable_box h).comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact hm.integral_prod_right.measurable

private lemma norm_kernelMean_le {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f)
    {h : ℝ} (hh : 0 < h) (x : ℝ) : ‖kernelMean f h x‖ ≤ (2 * h)⁻¹ := by
  have := isProbabilityMeasure_μf hf
  calc
    ‖kernelMean f h x‖ ≤ ∫ z, ‖OMA.S_mo_282659.box h (x - z)‖ ∂(μf f) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (2 * h)⁻¹ ∂(μf f) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun z => norm_box_le hh (x - z))
    _ = (2 * h)⁻¹ := by simp

private lemma stochastic_l1_bound {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f)
    {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    ∫ z, (∫ x in OMA.S_mo_282659.unitInterval,
        |OMA.S_mo_282659.estimator h z x - kernelMean f h x|) ∂(OMA.S_mo_282659.samples f n) ≤
      (Real.sqrt (2 * (n : ℝ) * h))⁻¹ := by
  have := isProbabilityMeasure_μf hf
  have := isProbabilityMeasure_samples hf n
  let ν : Measure ℝ := volume.restrict OMA.S_mo_282659.unitInterval
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_unitInterval
  let g := kernelMean f h
  let F : (Fin n → ℝ) → ℝ → ℝ := fun z x => |OMA.S_mo_282659.estimator h z x - g x|
  have hF_meas : Measurable (Function.uncurry F) :=
    ((measurable_estimator h).sub ((measurable_kernelMean hf h).comp measurable_snd)).abs
  have hF_bdd : ∀ p : (Fin n → ℝ) × ℝ, ‖Function.uncurry F p‖ ≤ h⁻¹ := by
    intro ⟨z, x⟩
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_abs]
    calc
      |OMA.S_mo_282659.estimator h z x - g x|
          ≤ ‖OMA.S_mo_282659.estimator h z x‖ + ‖g x‖ := by
            simpa [Real.norm_eq_abs] using norm_sub_le (OMA.S_mo_282659.estimator h z x) (g x)
      _ ≤ (2 * h)⁻¹ + (2 * h)⁻¹ := add_le_add (norm_estimator_le hn hh z x) (norm_kernelMean_le hf hh x)
      _ = h⁻¹ := by field_simp [hh.ne']; ring
  have hF_int : Integrable (Function.uncurry F) ((OMA.S_mo_282659.samples f n).prod ν) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (h⁻¹) (Filter.Eventually.of_forall hF_bdd)
  have hswap : (∫ z, (∫ x, F z x ∂ν) ∂(OMA.S_mo_282659.samples f n)) =
      ∫ x, (∫ z, F z x ∂(OMA.S_mo_282659.samples f n)) ∂ν :=
    integral_integral_swap hF_int
  have hswap_eq : (∫ z, (∫ x in OMA.S_mo_282659.unitInterval,
      |OMA.S_mo_282659.estimator h z x - g x|) ∂(OMA.S_mo_282659.samples f n)) =
      ∫ x in OMA.S_mo_282659.unitInterval,
        ∫ z, |OMA.S_mo_282659.estimator h z x - g x| ∂(OMA.S_mo_282659.samples f n) := hswap
  rw [hswap_eq]
  let V : ℝ → ℝ := fun x =>
    ∫ z, (OMA.S_mo_282659.estimator h z x - g x) ^ 2 ∂(OMA.S_mo_282659.samples f n)
  have hV_step : ∀ x : ℝ,
      (∫ z, |OMA.S_mo_282659.estimator h z x - g x| ∂(OMA.S_mo_282659.samples f n)) ^ 2 ≤ V x := by
    intro x
    refine cauchy_schwarz_prob (OMA.S_mo_282659.samples f n) ?_ ⟨h⁻¹, fun z => ?_⟩
    · exact (((measurable_estimator h).comp (measurable_id.prodMk measurable_const)).sub
        measurable_const).aemeasurable
    · simpa [F, Real.norm_eq_abs] using hF_bdd (z, x)
  have hV_nonneg : ∀ x : ℝ, 0 ≤ V x := fun x => integral_nonneg fun z => sq_nonneg _
  have h_pt_sqrt : ∀ x : ℝ,
      ∫ z, |OMA.S_mo_282659.estimator h z x - g x| ∂(OMA.S_mo_282659.samples f n) ≤ Real.sqrt (V x) := by
    intro x
    calc
      ∫ z, |OMA.S_mo_282659.estimator h z x - g x| ∂(OMA.S_mo_282659.samples f n)
          ≤ Real.sqrt ((∫ z, |OMA.S_mo_282659.estimator h z x - g x| ∂(OMA.S_mo_282659.samples f n)) ^ 2) :=
            Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (V x) := Real.sqrt_le_sqrt (hV_step x)
  have hV_meas : Measurable V := by
    have hm : StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        (OMA.S_mo_282659.estimator h p.2 p.1 - g p.1) ^ 2) :=
      ((((measurable_estimator h).comp (measurable_snd.prodMk measurable_fst)).sub
        ((measurable_kernelMean hf h).comp measurable_fst)).pow_const 2).stronglyMeasurable
    exact hm.integral_prod_right.measurable
  have hV_sqrt_bdd : ∀ x : ℝ, ‖Real.sqrt (V x)‖ ≤ h⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      V x ≤ ∫ _ : Fin n → ℝ, (h⁻¹) ^ 2 ∂(OMA.S_mo_282659.samples f n) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun z => ?_)
          have hbx : |OMA.S_mo_282659.estimator h z x - g x| ≤ h⁻¹ := by
            simpa [F, Real.norm_eq_abs] using hF_bdd (z, x)
          nlinarith [abs_nonneg (OMA.S_mo_282659.estimator h z x - g x),
            sq_abs (OMA.S_mo_282659.estimator h z x - g x)]
      _ = (h⁻¹) ^ 2 := by simp
  let I₁ : ℝ := ∫ x in OMA.S_mo_282659.unitInterval,
    ∫ z, |OMA.S_mo_282659.estimator h z x - g x| ∂(OMA.S_mo_282659.samples f n)
  have hI₁_le_sqrt : I₁ ≤ ∫ x in OMA.S_mo_282659.unitInterval, Real.sqrt (V x) := by
    refine integral_mono_of_nonneg ?_ ?_ (Filter.Eventually.of_forall h_pt_sqrt)
    · exact Filter.Eventually.of_forall fun x => integral_nonneg fun z => abs_nonneg _
    · exact Integrable.of_bound hV_meas.sqrt.aestronglyMeasurable (h⁻¹)
        (Filter.Eventually.of_forall hV_sqrt_bdd)
  have hV_int_step : (∫ x in OMA.S_mo_282659.unitInterval, Real.sqrt (V x)) ^ 2 ≤
      ∫ x in OMA.S_mo_282659.unitInterval, V x := by
    have hcs := cauchy_schwarz_prob ν hV_meas.sqrt.aemeasurable ⟨h⁻¹, hV_sqrt_bdd⟩
    simpa [ν, Real.sq_sqrt (hV_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] using hcs
  have hV_eval : ∀ x : ℝ, V x ≤ (n : ℝ)⁻¹ * ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) := by
    intro x
    let Y : Fin n → ℝ → ℝ := fun _ u => OMA.S_mo_282659.box h (x - u) - g x
    have hY_meas : ∀ i : Fin n, Measurable (Y i) := fun i =>
      ((measurable_box h).comp (measurable_const.sub measurable_id)).sub measurable_const
    have hY_bdd : ∀ i u, |Y i u| ≤ h⁻¹ := by
      intro i u
      calc
        |OMA.S_mo_282659.box h (x - u) - g x|
            ≤ ‖OMA.S_mo_282659.box h (x - u)‖ + ‖g x‖ := by
              simpa [Real.norm_eq_abs] using norm_sub_le (OMA.S_mo_282659.box h (x - u)) (g x)
        _ ≤ (2 * h)⁻¹ + (2 * h)⁻¹ := add_le_add (norm_box_le hh (x - u)) (norm_kernelMean_le hf hh x)
        _ = h⁻¹ := by field_simp [hh.ne']; ring
    have hY_mean : ∀ i, ∫ u, Y i u ∂(μf f) = 0 := by
      intro i
      have hbi : Integrable (fun u => OMA.S_mo_282659.box h (x - u)) (μf f) :=
        Integrable.of_bound ((measurable_box h).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
          ((2 * h)⁻¹) (Filter.Eventually.of_forall fun u => norm_box_le hh (x - u))
      rw [integral_sub hbi (integrable_const (g x)), integral_const]
      simp [g, kernelMean]
    have hYY_int : ∀ i j : Fin n,
        Integrable (fun z : Fin n → ℝ => Y i (z i) * Y j (z j)) (OMA.S_mo_282659.samples f n) :=
      fun i j => Integrable.of_bound
        (((hY_meas i).comp (measurable_pi_apply i)).mul
          ((hY_meas j).comp (measurable_pi_apply j))).aestronglyMeasurable
        ((h⁻¹) ^ 2) (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hY_bdd i (z i)) (hY_bdd j (z j)) (abs_nonneg _) (by positivity))
    have hcross : ∀ i j : Fin n, i ≠ j →
        ∫ z : Fin n → ℝ, Y i (z i) * Y j (z j) ∂(OMA.S_mo_282659.samples f n) = 0 := by
      intro i j hij
      have hmap : ∫ z : Fin n → ℝ, Y i (z i) * Y j (z j) ∂(OMA.S_mo_282659.samples f n) =
          ∫ p : ℝ × ℝ, Y i p.1 * Y j p.2 ∂((OMA.S_mo_282659.samples f n).map (fun z => (z i, z j))) := by
        rw [integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable]
        exact (((hY_meas i).comp measurable_fst).mul ((hY_meas j).comp measurable_snd)).aestronglyMeasurable
      rw [hmap, map_pair_samples hf hij]
      have hprod_int : Integrable (fun p : ℝ × ℝ => Y i p.1 * Y j p.2) ((μf f).prod (μf f)) :=
        Integrable.of_bound (((hY_meas i).comp measurable_fst).mul
          ((hY_meas j).comp measurable_snd)).aestronglyMeasurable
          ((h⁻¹) ^ 2) (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_mul, sq]
            exact mul_le_mul (hY_bdd i p.1) (hY_bdd j p.2) (abs_nonneg _) (by positivity))
      rw [integral_prod _ hprod_int]
      simp_rw [integral_const_mul]
      rw [integral_mul_const, hY_mean i, zero_mul]
    have hdiag : ∀ i : Fin n,
        ∫ z : Fin n → ℝ, Y i (z i) * Y i (z i) ∂(OMA.S_mo_282659.samples f n) ≤
          ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) := by
      intro i
      have hmap : ∫ z : Fin n → ℝ, Y i (z i) * Y i (z i) ∂(OMA.S_mo_282659.samples f n) =
          ∫ u, (Y i u) ^ 2 ∂((OMA.S_mo_282659.samples f n).map (fun z => z i)) := by
        rw [integral_map (measurable_pi_apply i).aemeasurable]
        · simp [sq]
        · exact ((hY_meas i).pow_const 2).aestronglyMeasurable
      rw [hmap, map_eval_samples hf i]
      have hbx_sq : Integrable (fun u => (OMA.S_mo_282659.box h (x - u)) ^ 2) (μf f) :=
        Integrable.of_bound (((measurable_box h).comp (measurable_const.sub measurable_id)).pow_const 2).aestronglyMeasurable
          (((2 * h)⁻¹) ^ 2) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_sq]
            have hb := norm_box_le hh (x - u)
            rw [Real.norm_eq_abs] at hb
            nlinarith [abs_nonneg (OMA.S_mo_282659.box h (x - u)), sq_abs (OMA.S_mo_282659.box h (x - u))])
      have hbx : Integrable (fun u => OMA.S_mo_282659.box h (x - u)) (μf f) :=
        Integrable.of_bound ((measurable_box h).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
          ((2 * h)⁻¹) (Filter.Eventually.of_forall fun u => norm_box_le hh (x - u))
      have hexp : ∀ u, (Y i u) ^ 2 =
          (OMA.S_mo_282659.box h (x - u)) ^ 2 - 2 * g x * OMA.S_mo_282659.box h (x - u) + (g x) ^ 2 := by
        intro u; simp [Y]; ring
      simp_rw [hexp]
      have hsub_int : Integrable (fun u =>
          OMA.S_mo_282659.box h (x - u) ^ 2 - 2 * g x * OMA.S_mo_282659.box h (x - u)) (μf f) :=
        hbx_sq.sub (hbx.const_mul (2 * g x))
      have h1 : ∫ u, ((OMA.S_mo_282659.box h (x - u) ^ 2 -
          2 * g x * OMA.S_mo_282659.box h (x - u)) + (g x) ^ 2) ∂(μf f) =
          (∫ u, (OMA.S_mo_282659.box h (x - u) ^ 2 -
            2 * g x * OMA.S_mo_282659.box h (x - u)) ∂(μf f)) + ∫ _, (g x) ^ 2 ∂(μf f) :=
        integral_add hsub_int (integrable_const ((g x) ^ 2))
      have h2 : ∫ u, (OMA.S_mo_282659.box h (x - u) ^ 2 -
          2 * g x * OMA.S_mo_282659.box h (x - u)) ∂(μf f) =
          (∫ u, OMA.S_mo_282659.box h (x - u) ^ 2 ∂(μf f)) -
            ∫ u, (2 * g x * OMA.S_mo_282659.box h (x - u)) ∂(μf f) :=
        integral_sub hbx_sq (hbx.const_mul (2 * g x))
      have huniv : (μf f).real Set.univ = 1 := by simp [measureReal_def]
      have hgx : ∫ u, OMA.S_mo_282659.box h (x - u) ∂(μf f) = g x := rfl
      rw [h1, h2, integral_const_mul, integral_const, smul_eq_mul, huniv, one_mul, hgx]
      nlinarith [sq_nonneg (g x)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hV_eq : V x = ((n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ z : Fin n → ℝ, Y i (z i) * Y j (z j) ∂(OMA.S_mo_282659.samples f n) := by
      have hsub : ∀ z : Fin n → ℝ, OMA.S_mo_282659.estimator h z x - g x =
          (n : ℝ)⁻¹ * ∑ i : Fin n, Y i (z i) := by
        intro z
        unfold OMA.S_mo_282659.estimator
        simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hn_pos.ne']
      calc
        V x = ∫ z, ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i (z i)) ^ 2 ∂(OMA.S_mo_282659.samples f n) := by
            dsimp [V]; simp_rw [hsub]
        _ = ∫ z, ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, Y i (z i) * Y j (z j))
              ∂(OMA.S_mo_282659.samples f n) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [mul_pow, inv_pow, sq (∑ i : Fin n, Y i (z i)), Finset.sum_mul_sum]
        _ = ((n : ℝ) ^ 2)⁻¹ *
              ∫ z, (∑ i : Fin n, ∑ j : Fin n, Y i (z i) * Y j (z j)) ∂(OMA.S_mo_282659.samples f n) :=
            integral_const_mul _ _
        _ = ((n : ℝ) ^ 2)⁻¹ *
              ∑ i : Fin n, ∫ z, (∑ j : Fin n, Y i (z i) * Y j (z j)) ∂(OMA.S_mo_282659.samples f n) := by
            rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hYY_int i j]
        _ = ((n : ℝ) ^ 2)⁻¹ *
              ∑ i : Fin n, ∑ j : Fin n, ∫ z, Y i (z i) * Y j (z j) ∂(OMA.S_mo_282659.samples f n) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            exact integral_finsetSum _ fun j _ => hYY_int i j
    rw [hV_eq]
    have hsum_le : ∑ i : Fin n, ∑ j : Fin n,
        ∫ z : Fin n → ℝ, Y i (z i) * Y j (z j) ∂(OMA.S_mo_282659.samples f n) ≤
        (n : ℝ) * ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) := by
      have hcollapse : ∀ i : Fin n,
          (∑ j : Fin n, ∫ z : Fin n → ℝ, Y i (z i) * Y j (z j) ∂(OMA.S_mo_282659.samples f n)) ≤
            ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) := by
        intro i
        rw [Finset.sum_eq_single i]
        · exact hdiag i
        · intro j _ hji; exact hcross i j hji.symm
        · intro hi; exact absurd (Finset.mem_univ i) hi
      calc
        ∑ i : Fin n, ∑ j : Fin n, ∫ z : Fin n → ℝ, Y i (z i) * Y j (z j) ∂(OMA.S_mo_282659.samples f n)
            ≤ ∑ _ : Fin n, ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) :=
              Finset.sum_le_sum fun i _ => hcollapse i
        _ = (n : ℝ) * ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) := by simp
    calc
      ((n : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, ∫ z : Fin n → ℝ, Y i (z i) * Y j (z j) ∂(OMA.S_mo_282659.samples f n)
          ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (n : ℝ)⁻¹ * ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) := by
            field_simp [hn_pos.ne']
  have h_int_V_le : ∫ x in OMA.S_mo_282659.unitInterval, V x ≤ (2 * (n : ℝ) * h)⁻¹ := by
    let B₂ : ℝ × ℝ → ℝ := fun p => (OMA.S_mo_282659.box h (p.1 - p.2)) ^ 2
    have hB₂_int : Integrable B₂ (ν.prod (μf f)) :=
      Integrable.of_bound
        (((measurable_box h).comp (measurable_fst.sub measurable_snd)).pow_const 2).aestronglyMeasurable
        (((2 * h)⁻¹) ^ 2) (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_sq]
          have hb := norm_box_le hh (p.1 - p.2)
          rw [Real.norm_eq_abs] at hb
          nlinarith [abs_nonneg (OMA.S_mo_282659.box h (p.1 - p.2)),
            sq_abs (OMA.S_mo_282659.box h (p.1 - p.2))])
    have hV_int : Integrable (fun x => (n : ℝ)⁻¹ * ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f)) ν :=
      (hB₂_int.integral_prod_left).const_mul _
    have h_swapped : ∫ x in OMA.S_mo_282659.unitInterval,
        ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) =
        ∫ u, (∫ x in OMA.S_mo_282659.unitInterval, (OMA.S_mo_282659.box h (x - u)) ^ 2) ∂(μf f) :=
      integral_integral_swap hB₂_int
    have h_inner_le : ∀ u : ℝ,
        ∫ x in OMA.S_mo_282659.unitInterval, (OMA.S_mo_282659.box h (x - u)) ^ 2 ≤ (2 * h)⁻¹ := by
      intro u
      have h_univ_int : Integrable (fun x : ℝ => (OMA.S_mo_282659.box h (x - u)) ^ 2) volume := by
        have hfun : (fun x : ℝ => (OMA.S_mo_282659.box h (x - u)) ^ 2) =
            Set.indicator (Set.Icc (u - h) (u + h)) (fun _ => ((2 * h)⁻¹) ^ 2) := by
          ext x
          have hsym : OMA.S_mo_282659.box h (x - u) = OMA.S_mo_282659.box h (u - x) := by
            simp [OMA.S_mo_282659.box, abs_sub_comm]
          rw [hsym, box_sub_eq_indicator]
          simp [Set.indicator]
        rw [hfun]
        exact (integrable_indicator_iff measurableSet_Icc).mpr
          ((continuous_const : Continuous fun _ : ℝ => ((2 * h)⁻¹) ^ 2).integrableOn_Icc (μ := volume))
      calc
        ∫ x in OMA.S_mo_282659.unitInterval, (OMA.S_mo_282659.box h (x - u)) ^ 2
            ≤ ∫ x : ℝ, (OMA.S_mo_282659.box h (x - u)) ^ 2 :=
              setIntegral_le_integral h_univ_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ = (2 * h)⁻¹ := integral_box_sq_univ hh u
    have h_outer : ∫ x in OMA.S_mo_282659.unitInterval,
        (n : ℝ)⁻¹ * ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) ≤ (2 * (n : ℝ) * h)⁻¹ := by
      rw [integral_const_mul, h_swapped]
      have h_le_u : ∫ u, (∫ x in OMA.S_mo_282659.unitInterval, (OMA.S_mo_282659.box h (x - u)) ^ 2) ∂(μf f) ≤
          (2 * h)⁻¹ := by
        calc
          ∫ u, (∫ x in OMA.S_mo_282659.unitInterval, (OMA.S_mo_282659.box h (x - u)) ^ 2) ∂(μf f)
              ≤ ∫ _ : ℝ, (2 * h)⁻¹ ∂(μf f) := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
                  integral_nonneg fun _ => sq_nonneg _) (integrable_const _)
                  (Filter.Eventually.of_forall h_inner_le)
          _ = (2 * h)⁻¹ := by simp
      calc
        (n : ℝ)⁻¹ * ∫ u, (∫ x in OMA.S_mo_282659.unitInterval, (OMA.S_mo_282659.box h (x - u)) ^ 2) ∂(μf f)
            ≤ (n : ℝ)⁻¹ * (2 * h)⁻¹ := mul_le_mul_of_nonneg_left h_le_u (by positivity)
        _ = (2 * (n : ℝ) * h)⁻¹ := by ring
    calc
      ∫ x in OMA.S_mo_282659.unitInterval, V x
          ≤ ∫ x in OMA.S_mo_282659.unitInterval,
              (n : ℝ)⁻¹ * ∫ u, (OMA.S_mo_282659.box h (x - u)) ^ 2 ∂(μf f) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall hV_nonneg) hV_int
              (Filter.Eventually.of_forall hV_eval)
      _ ≤ (2 * (n : ℝ) * h)⁻¹ := h_outer
  have hI₁_nonneg : 0 ≤ I₁ :=
    integral_nonneg fun x => integral_nonneg fun z => abs_nonneg _
  have h_final_sq : I₁ ^ 2 ≤ (2 * (n : ℝ) * h)⁻¹ := by
    calc
      I₁ ^ 2 ≤ (∫ x in OMA.S_mo_282659.unitInterval, Real.sqrt (V x)) ^ 2 :=
        pow_le_pow_left₀ hI₁_nonneg hI₁_le_sqrt 2
      _ ≤ ∫ x in OMA.S_mo_282659.unitInterval, V x := hV_int_step
      _ ≤ (2 * (n : ℝ) * h)⁻¹ := h_int_V_le
  calc
    I₁ ≤ Real.sqrt ((2 * (n : ℝ) * h)⁻¹) := Real.le_sqrt_of_sq_le h_final_sq
    _ = (Real.sqrt (2 * (n : ℝ) * h))⁻¹ := Real.sqrt_inv _

private noncomputable def cov (h x : ℝ) : ℝ :=
  ∫ z in OMA.S_mo_282659.unitInterval, OMA.S_mo_282659.box h (x - z)

private lemma cov_nonneg {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ cov h x :=
  integral_nonneg fun _ => box_nonneg hh _

private lemma cov_le_one {h : ℝ} (hh : 0 < h) (x : ℝ) : cov h x ≤ 1 := by
  have h_univ_int : Integrable (fun z : ℝ => OMA.S_mo_282659.box h (x - z)) volume := by
    have hfun : (fun z : ℝ => OMA.S_mo_282659.box h (x - z)) =
        Set.indicator (Set.Icc (x - h) (x + h)) (fun _ => (2 * h)⁻¹) :=
      funext (box_sub_eq_indicator h x)
    rw [hfun]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((continuous_const : Continuous fun _ : ℝ => (2 * h)⁻¹).integrableOn_Icc (μ := volume))
  have hsym : (∫ z : ℝ, OMA.S_mo_282659.box h (x - z)) = ∫ z : ℝ, OMA.S_mo_282659.box h (z - x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [OMA.S_mo_282659.box, abs_sub_comm])
  calc
    cov h x ≤ ∫ z : ℝ, OMA.S_mo_282659.box h (x - z) :=
      setIntegral_le_integral h_univ_int (Filter.Eventually.of_forall fun _ => box_nonneg hh _)
    _ = ∫ z : ℝ, OMA.S_mo_282659.box h (z - x) := hsym
    _ = 1 := integral_box_univ hh x

private lemma cov_eq_formula {h x : ℝ} :
    cov h x = max (min 1 (x + h) - max 0 (x - h)) 0 * (2 * h)⁻¹ := by
  have hbox : (fun z => OMA.S_mo_282659.box h (x - z)) =
      Set.indicator (Set.Icc (x - h) (x + h)) (fun _ => (2 * h)⁻¹) :=
    funext (box_sub_eq_indicator h x)
  have hinter : OMA.S_mo_282659.unitInterval ∩ Set.Icc (x - h) (x + h) =
      Set.Icc (max 0 (x - h)) (min 1 (x + h)) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Icc, OMA.S_mo_282659.unitInterval, max_le_iff, le_min_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩,
      fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
  rw [cov, hbox, setIntegral_indicator measurableSet_Icc, setIntegral_const,
    hinter, Real.volume_real_Icc, smul_eq_mul]

private lemma integral_one_sub_cov {h : ℝ} (hh : 0 < h) (hh_half : h ≤ 1 / 2) :
    ∫ x in OMA.S_mo_282659.unitInterval, (1 - cov h x) = h / 2 := by
  have hcov_fn : cov h = fun x => max (min 1 (x + h) - max 0 (x - h)) 0 * (2 * h)⁻¹ :=
    funext fun _ => cov_eq_formula
  have hcov_cont : Continuous (cov h) := by
    rw [hcov_fn]
    fun_prop
  have h_eq_iv : ∫ x in OMA.S_mo_282659.unitInterval, (1 - cov h x) =
      ∫ x in (0 : ℝ)..1, (1 - cov h x) := by
    rw [OMA.S_mo_282659.unitInterval, intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  rw [h_eq_iv]
  have hint_0h : IntervalIntegrable (fun x => 1 - cov h x) volume 0 h :=
    (continuous_const.sub hcov_cont).intervalIntegrable _ _
  have hint_h1h : IntervalIntegrable (fun x => 1 - cov h x) volume h (1 - h) :=
    (continuous_const.sub hcov_cont).intervalIntegrable _ _
  have hint_1h1 : IntervalIntegrable (fun x => 1 - cov h x) volume (1 - h) 1 :=
    (continuous_const.sub hcov_cont).intervalIntegrable _ _
  have hsplit : (∫ x in (0 : ℝ)..1, (1 - cov h x)) =
      (∫ x in (0 : ℝ)..h, (1 - cov h x)) +
      (∫ x in h..(1 - h), (1 - cov h x)) +
      (∫ x in (1 - h)..1, (1 - cov h x)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0h (hint_h1h.trans hint_1h1),
      ← intervalIntegral.integral_add_adjacent_intervals hint_h1h hint_1h1, add_assoc]
  rw [hsplit]
  have hp1 : (∫ x in (0 : ℝ)..h, (1 - cov h x)) = h / 4 := by
    have hcongr : ∫ x in (0 : ℝ)..h, (1 - cov h x) =
        ∫ x in (0 : ℝ)..h, ((h - x) / (2 * h)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hh.le] at hx
      rw [cov_eq_formula, min_eq_right (by linarith [hx.1, hx.2, hh_half])]
      rw [show max 0 (x - h) = 0 from max_eq_left (by linarith [hx.1, hx.2])]
      rw [max_eq_left (by linarith [hx.1, hh])]
      field_simp [hh.ne']
      ring
    rw [hcongr]
    let F : ℝ → ℝ := fun x => -((h - x) * (h - x)) / (4 * h)
    have hderiv : ∀ x ∈ Set.uIcc 0 h, HasDerivAt F ((h - x) / (2 * h)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => h - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub h
      have hd2 : HasDerivAt F (-((-1) * (h - x) + (h - x) * (-1)) / (4 * h)) x :=
        ((h1.mul h1).neg).div_const (4 * h)
      convert hd2 using 1
      field_simp [hh.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).div_const _).intervalIntegrable _ _)]
    dsimp [F]
    field_simp [hh.ne']
    ring
  have hp2 : (∫ x in h..(1 - h), (1 - cov h x)) = 0 := by
    have hcongr : ∫ x in h..(1 - h), (1 - cov h x) = ∫ _ in h..(1 - h), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [cov_eq_formula, min_eq_right (by linarith [hx.2])]
      rw [show max 0 (x - h) = x - h from max_eq_right (by linarith [hx.1])]
      rw [max_eq_left (by linarith [hh])]
      field_simp [hh.ne']
      ring
    rw [hcongr, intervalIntegral.integral_zero]
  have hp3 : (∫ x in (1 - h)..1, (1 - cov h x)) = h / 4 := by
    have hcongr : ∫ x in (1 - h)..1, (1 - cov h x) =
        ∫ x in (1 - h)..1, ((x - (1 - h)) / (2 * h)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [cov_eq_formula, min_eq_left (by linarith [hx.1, hx.2])]
      rw [show max 0 (x - h) = x - h from max_eq_right (by linarith [hx.1, hx.2, hh_half])]
      rw [max_eq_left (by linarith [hx.2, hh])]
      field_simp [hh.ne']
      ring
    rw [hcongr]
    let F : ℝ → ℝ := fun x => ((x - (1 - h)) * (x - (1 - h))) / (4 * h)
    have hderiv : ∀ x ∈ Set.uIcc (1 - h) 1, HasDerivAt F ((x - (1 - h)) / (2 * h)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t - (1 - h)) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (1 - h)
      have hd2 : HasDerivAt F ((1 * (x - (1 - h)) + (x - (1 - h)) * 1) / (4 * h)) x :=
        (h1.mul h1).div_const (4 * h)
      convert hd2 using 1
      field_simp [hh.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_id.sub continuous_const).div_const _).intervalIntegrable _ _)]
    dsimp [F]
    field_simp [hh.ne']
    ring
  rw [hp1, hp2, hp3]
  ring

private lemma risk_le_stochastic_plus_bias {f : ℝ → ℝ} (hf : OMA.S_mo_282659.IsDensity f)
    {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    OMA.S_mo_282659.risk f n h ≤
      (Real.sqrt (2 * (n : ℝ) * h))⁻¹ +
        ∫ x in OMA.S_mo_282659.unitInterval, |kernelMean f h x - f x| := by
  have := isProbabilityMeasure_μf hf
  have := isProbabilityMeasure_samples hf n
  have := isProbabilityMeasure_unitInterval
  have h_pt : ∀ z : Fin n → ℝ, ∀ x : ℝ,
      |OMA.S_mo_282659.estimator h z x - f x| ≤
        |OMA.S_mo_282659.estimator h z x - kernelMean f h x| + |kernelMean f h x - f x| := by
    intro z x
    simpa [sub_eq_add_neg] using abs_sub_le (OMA.S_mo_282659.estimator h z x) (kernelMean f h x) (f x)
  have hint_est : ∀ z : Fin n → ℝ,
      IntegrableOn (fun x => |OMA.S_mo_282659.estimator h z x - kernelMean f h x|)
        OMA.S_mo_282659.unitInterval := by
    intro z
    refine Integrable.of_bound
      ((((measurable_estimator h).comp (measurable_const.prodMk measurable_id)).sub
        (measurable_kernelMean hf h)).abs).aestronglyMeasurable
      (h⁻¹) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc
      |OMA.S_mo_282659.estimator h z x - kernelMean f h x|
          ≤ ‖OMA.S_mo_282659.estimator h z x‖ + ‖kernelMean f h x‖ := by
            simpa [Real.norm_eq_abs] using norm_sub_le (OMA.S_mo_282659.estimator h z x) (kernelMean f h x)
      _ ≤ (2 * h)⁻¹ + (2 * h)⁻¹ := add_le_add (norm_estimator_le hn hh z x) (norm_kernelMean_le hf hh x)
      _ = h⁻¹ := by field_simp [hh.ne']; ring
  have hint_bias : IntegrableOn (fun x => |kernelMean f h x - f x|) OMA.S_mo_282659.unitInterval :=
    ((Integrable.of_bound (measurable_kernelMean hf h).aestronglyMeasurable ((2 * h)⁻¹)
      (Filter.Eventually.of_forall (norm_kernelMean_le hf hh))).sub hf.2.2.1).abs
  have h_inner : ∀ z : Fin n → ℝ,
      ∫ x in OMA.S_mo_282659.unitInterval, |OMA.S_mo_282659.estimator h z x - f x| ≤
        (∫ x in OMA.S_mo_282659.unitInterval, |OMA.S_mo_282659.estimator h z x - kernelMean f h x|) +
          ∫ x in OMA.S_mo_282659.unitInterval, |kernelMean f h x - f x| := by
    intro z
    rw [← integral_add (hint_est z) hint_bias]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      ((hint_est z).add hint_bias) (Filter.Eventually.of_forall fun x => h_pt z x)
  have hint_stoch : Integrable (fun z : Fin n → ℝ =>
      ∫ x in OMA.S_mo_282659.unitInterval, |OMA.S_mo_282659.estimator h z x - kernelMean f h x|)
      (OMA.S_mo_282659.samples f n) := by
    have hm : StronglyMeasurable (fun p : (Fin n → ℝ) × ℝ =>
        |OMA.S_mo_282659.estimator h p.1 p.2 - kernelMean f h p.2|) :=
      (((measurable_estimator h).sub ((measurable_kernelMean hf h).comp measurable_snd)).abs).stronglyMeasurable
    refine Integrable.of_bound hm.integral_prod_right.aestronglyMeasurable (h⁻¹)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    calc
      ∫ x in OMA.S_mo_282659.unitInterval, |OMA.S_mo_282659.estimator h z x - kernelMean f h x|
          ≤ ∫ _ in OMA.S_mo_282659.unitInterval, h⁻¹ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun x => by
                calc
                  |OMA.S_mo_282659.estimator h z x - kernelMean f h x|
                      ≤ ‖OMA.S_mo_282659.estimator h z x‖ + ‖kernelMean f h x‖ := by
                        simpa [Real.norm_eq_abs] using
                          norm_sub_le (OMA.S_mo_282659.estimator h z x) (kernelMean f h x)
                  _ ≤ (2 * h)⁻¹ + (2 * h)⁻¹ :=
                        add_le_add (norm_estimator_le hn hh z x) (norm_kernelMean_le hf hh x)
                  _ = h⁻¹ := by field_simp [hh.ne']; ring)
      _ = h⁻¹ := by simp
  let B : ℝ := ∫ x in OMA.S_mo_282659.unitInterval, |kernelMean f h x - f x|
  have hsum_int : ∫ z, ((∫ x in OMA.S_mo_282659.unitInterval,
      |OMA.S_mo_282659.estimator h z x - kernelMean f h x|) + B) ∂(OMA.S_mo_282659.samples f n) =
      (∫ z, (∫ x in OMA.S_mo_282659.unitInterval,
        |OMA.S_mo_282659.estimator h z x - kernelMean f h x|) ∂(OMA.S_mo_282659.samples f n)) + B := by
    have h1 := integral_add hint_stoch (integrable_const B)
    rw [h1, integral_const]
    simp
  calc
    OMA.S_mo_282659.risk f n h
        ≤ ∫ z, ((∫ x in OMA.S_mo_282659.unitInterval,
            |OMA.S_mo_282659.estimator h z x - kernelMean f h x|) + B)
            ∂(OMA.S_mo_282659.samples f n) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
            (hint_stoch.add (integrable_const B)) (Filter.Eventually.of_forall h_inner)
    _ = (∫ z, (∫ x in OMA.S_mo_282659.unitInterval,
            |OMA.S_mo_282659.estimator h z x - kernelMean f h x|) ∂(OMA.S_mo_282659.samples f n)) + B :=
          hsum_int
    _ ≤ (Real.sqrt (2 * (n : ℝ) * h))⁻¹ + B :=
        add_le_add_left (stochastic_l1_bound hf hn hh) B

private lemma taylor_second_order {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ x : ℝ, |deriv (deriv f) x| ≤ M)
    (x u : ℝ) : |f (x + u) - f x - u * deriv f x| ≤ M * u ^ 2 / 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hf1 : ContDiff ℝ 1 (deriv f) := by
    simpa using (hf.iterate_deriv' 1 1)
  have hderiv1 : ∀ t : ℝ, HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    fun t => (hf1.differentiable (by norm_num) t).hasDerivAt
  have hderiv_f : ∀ t : ℝ, HasDerivAt f (deriv f t) t :=
    fun t => (hf.differentiable (by norm_num) t).hasDerivAt
  have hbound1 : ∀ t : ℝ, |deriv f (x + t) - deriv f x| ≤ M * |t| := by
    intro t
    have hftc : deriv f (x + t) - deriv f x = ∫ s in (0 : ℝ)..t, deriv (deriv f) (x + s) := by
      have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => deriv f (x + y)) (f' := fun s => deriv (deriv f) (x + s))
        (a := 0) (b := t)
        (fun s _ => by
          simpa only [Function.comp_def, Pi.add_apply, id_eq, mul_one, sub_zero] using
            ((hderiv1 (x + s)).comp s ((hasDerivAt_id s).const_add x)).sub_const (0 : ℝ))
        (((hf1.continuous_deriv (by norm_num)).comp
          (continuous_const.add continuous_id)).intervalIntegrable 0 t)).symm
      simpa using h
    rw [hftc]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M)
      (f := fun s => deriv (deriv f) (x + s)) (fun s _ => by simpa [Real.norm_eq_abs] using hM (x + s))
    simpa [Real.norm_eq_abs, sub_zero] using hnorm
  have hg_cont : Continuous (fun t => deriv f (x + t) - deriv f x) :=
    ((hf.continuous_deriv (by norm_num)).comp (continuous_const.add continuous_id)).sub continuous_const
  have hg_int : f (x + u) - f x - u * deriv f x = ∫ t in (0 : ℝ)..u, (deriv f (x + t) - deriv f x) := by
    have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := (fun y => f (x + y) - f x) - fun y => y * deriv f x)
      (f' := fun t => deriv f (x + t) - deriv f x)
      (a := 0) (b := u)
      (fun t _ => by
        simpa only [Function.comp_def, Pi.add_apply, id_eq, one_mul, mul_one] using
          (((hderiv_f (x + t)).comp t ((hasDerivAt_id t).const_add x)).sub_const (f x)).sub
            ((hasDerivAt_id t).mul_const (deriv f x)))
      (hg_cont.intervalIntegrable 0 u)).symm
    simpa using h
  rw [hg_int]
  rcases le_total 0 u with hu | hu
  · calc
      |∫ t in (0 : ℝ)..u, (deriv f (x + t) - deriv f x)|
          ≤ ∫ t in (0 : ℝ)..u, |deriv f (x + t) - deriv f x| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (a := 0) (b := u)
                (f := fun t => deriv f (x + t) - deriv f x) hu
      _ ≤ ∫ t in (0 : ℝ)..u, (M * t) := by
            refine intervalIntegral.integral_mono_on hu (hg_cont.abs.intervalIntegrable _ _)
              ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun t ht => ?_
            have := hbound1 t
            rwa [abs_of_nonneg ht.1] at this
      _ = M * u ^ 2 / 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]
            ring
  · have hswap : ∫ t in (0 : ℝ)..u, (deriv f (x + t) - deriv f x) =
        - ∫ t in u..0, (deriv f (x + t) - deriv f x) :=
      intervalIntegral.integral_symm u 0
    rw [hswap, abs_neg]
    calc
      |∫ t in u..0, (deriv f (x + t) - deriv f x)|
          ≤ ∫ t in u..0, |deriv f (x + t) - deriv f x| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (a := u) (b := 0)
                (f := fun t => deriv f (x + t) - deriv f x) hu
      _ ≤ ∫ t in u..0, (M * (-t)) := by
            refine intervalIntegral.integral_mono_on hu (hg_cont.abs.intervalIntegrable _ _)
              ((continuous_const.mul continuous_id.neg).intervalIntegrable _ _) fun t ht => ?_
            simpa [abs_of_nonpos ht.2] using hbound1 t
      _ = M * u ^ 2 / 2 := by
            rw [show (fun t : ℝ => M * (-t)) = fun t => (-M) * t by ext t; ring,
              intervalIntegral.integral_const_mul, integral_id]
            ring

end OMA.P_mo_282659

theorem OMA.solution : type_of% @OMA.S_mo_282659.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f n h L M hf hn hh hh_half hL hfM hLip
    have := OMA.P_mo_282659.isProbabilityMeasure_μf hf
    have := OMA.P_mo_282659.isProbabilityMeasure_unitInterval
    refine (OMA.P_mo_282659.risk_le_stochastic_plus_bias hf hn hh).trans ?_
    have hbias : ∫ x in OMA.S_mo_282659.unitInterval,
        |OMA.P_mo_282659.kernelMean f h x - f x| ≤ (L + M) * h / 2 := by
      have h_pt : ∀ x ∈ OMA.S_mo_282659.unitInterval,
          |OMA.P_mo_282659.kernelMean f h x - f x| ≤ L * h / 2 + M * (1 - OMA.P_mo_282659.cov h x) := by
        intro x hx
        have hkm : OMA.P_mo_282659.kernelMean f h x =
            ∫ z in OMA.S_mo_282659.unitInterval, f z * OMA.S_mo_282659.box h (x - z) :=
          OMA.P_mo_282659.integral_μf hf _
        have hint1 : IntegrableOn (fun z => f z * OMA.S_mo_282659.box h (x - z))
            OMA.S_mo_282659.unitInterval := by
          change Integrable (fun z => f z * OMA.S_mo_282659.box h (x - z))
            (volume.restrict OMA.S_mo_282659.unitInterval)
          simpa [mul_comm] using hf.2.2.1.bdd_mul ((OMA.P_mo_282659.measurable_box h).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => OMA.P_mo_282659.norm_box_le hh (x - z))
        have hint2 : IntegrableOn (fun z => f x * OMA.S_mo_282659.box h (x - z))
            OMA.S_mo_282659.unitInterval :=
          (Integrable.of_bound ((OMA.P_mo_282659.measurable_box h).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable ((2 * h)⁻¹)
            (Filter.Eventually.of_forall fun z => OMA.P_mo_282659.norm_box_le hh (x - z))).const_mul (f x)
        have hdiff : OMA.P_mo_282659.kernelMean f h x - f x =
            (∫ z in OMA.S_mo_282659.unitInterval, (f z - f x) * OMA.S_mo_282659.box h (x - z)) -
              f x * (1 - OMA.P_mo_282659.cov h x) := by
          rw [hkm]
          have hcov_mul : f x * OMA.P_mo_282659.cov h x =
              ∫ z in OMA.S_mo_282659.unitInterval, f x * OMA.S_mo_282659.box h (x - z) := by
            rw [OMA.P_mo_282659.cov, ← integral_const_mul]
          have hsub : ∫ z in OMA.S_mo_282659.unitInterval, (f z - f x) * OMA.S_mo_282659.box h (x - z) =
              (∫ z in OMA.S_mo_282659.unitInterval, f z * OMA.S_mo_282659.box h (x - z)) -
                ∫ z in OMA.S_mo_282659.unitInterval, f x * OMA.S_mo_282659.box h (x - z) := by
            rw [← integral_sub hint1 hint2]
            refine integral_congr_ae (ae_restrict_of_forall_mem OMA.P_mo_282659.measurableSet_unitInterval
              fun z _ => by simp only; ring)
          linarith
        rw [hdiff]
        have hcov_le := OMA.P_mo_282659.cov_le_one hh x
        have h_term2 : |f x * (1 - OMA.P_mo_282659.cov h x)| ≤ M * (1 - OMA.P_mo_282659.cov h x) := by
          rw [abs_of_nonneg (mul_nonneg (hf.2.1 x hx) (sub_nonneg.mpr hcov_le))]
          exact mul_le_mul_of_nonneg_right (hfM x hx) (sub_nonneg.mpr hcov_le)
        have h_term1_int : Integrable (fun z : ℝ => L * |x - z| * OMA.S_mo_282659.box h (x - z)) volume := by
          have hfun : (fun z : ℝ => L * |x - z| * OMA.S_mo_282659.box h (x - z)) =
              Set.indicator (Set.Icc (x - h) (x + h)) (fun z => L * |x - z| * (2 * h)⁻¹) := by
            ext z
            rw [OMA.P_mo_282659.box_sub_eq_indicator]
            simp only [Set.indicator]
            split_ifs <;> ring
          rw [hfun]
          exact (integrable_indicator_iff measurableSet_Icc).mpr
            (((continuous_const.mul (continuous_const.sub continuous_id).abs).mul continuous_const :
              Continuous fun z : ℝ => L * |x - z| * (2 * h)⁻¹).integrableOn_Icc (μ := volume))
        have hint_diff : IntegrableOn (fun z => (f z - f x) * OMA.S_mo_282659.box h (x - z))
            OMA.S_mo_282659.unitInterval := by
          have h_eq : (fun z => (f z - f x) * OMA.S_mo_282659.box h (x - z)) =
              (fun z => f z * OMA.S_mo_282659.box h (x - z) - f x * OMA.S_mo_282659.box h (x - z)) := by
            ext z; ring
          rw [h_eq]
          exact hint1.sub hint2
        have h_term1 : |∫ z in OMA.S_mo_282659.unitInterval, (f z - f x) * OMA.S_mo_282659.box h (x - z)| ≤
            L * h / 2 := by
          calc
            |∫ z in OMA.S_mo_282659.unitInterval, (f z - f x) * OMA.S_mo_282659.box h (x - z)|
                ≤ ∫ z in OMA.S_mo_282659.unitInterval,
                    |(f z - f x) * OMA.S_mo_282659.box h (x - z)| := by
                  simpa [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm (fun z => (f z - f x) * OMA.S_mo_282659.box h (x - z))
            _ ≤ ∫ z in OMA.S_mo_282659.unitInterval, L * |x - z| * OMA.S_mo_282659.box h (x - z) := by
                  refine setIntegral_mono_on hint_diff.abs h_term1_int.integrableOn
                    OMA.P_mo_282659.measurableSet_unitInterval fun z hz => ?_
                  rw [abs_mul, abs_of_nonneg (OMA.P_mo_282659.box_nonneg hh (x - z))]
                  refine mul_le_mul_of_nonneg_right ?_ (OMA.P_mo_282659.box_nonneg hh (x - z))
                  simpa [abs_sub_comm] using hLip z hz x hx
            _ ≤ ∫ z : ℝ, L * |x - z| * OMA.S_mo_282659.box h (x - z) :=
                  setIntegral_le_integral h_term1_int (Filter.Eventually.of_forall fun z =>
                    mul_nonneg (mul_nonneg hL (abs_nonneg _)) (OMA.P_mo_282659.box_nonneg hh _))
            _ = L * h / 2 := by
                  have hsym : (fun z : ℝ => L * |x - z| * OMA.S_mo_282659.box h (x - z)) =
                      fun z => L * |z - x| * OMA.S_mo_282659.box h (z - x) := by
                    ext z; simp [OMA.S_mo_282659.box, abs_sub_comm]
                  rw [hsym, integral_sub_right_eq_self (fun y => L * |y| * OMA.S_mo_282659.box h y) x]
                  have hfun : (fun y : ℝ => L * |y| * OMA.S_mo_282659.box h y) =
                      Set.indicator (Set.Icc (-h) h) (fun y => L * (2 * h)⁻¹ * |y|) := by
                    ext y
                    rw [OMA.P_mo_282659.box_eq_indicator]
                    simp only [Set.indicator]
                    split_ifs <;> ring
                  rw [hfun, integral_indicator measurableSet_Icc, integral_const_mul]
                  have h_abs_int : ∫ y in Set.Icc (-h) h, |y| = h ^ 2 := by
                    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
                    rw [← intervalIntegral.integral_add_adjacent_intervals
                      (continuous_abs.intervalIntegrable (-h) 0)
                      (continuous_abs.intervalIntegrable 0 h)]
                    have h1 : ∫ y in (-h)..0, |y| = ∫ y in (-h)..0, ((-1 : ℝ) * y) :=
                      intervalIntegral.integral_congr fun y hy => by
                        rw [Set.uIcc_of_le (by linarith)] at hy
                        rw [abs_of_nonpos hy.2]
                        ring
                    have h2 : ∫ y in 0..h, |y| = ∫ y in 0..h, y :=
                      intervalIntegral.integral_congr fun y hy => by
                        rw [Set.uIcc_of_le hh.le] at hy
                        exact abs_of_nonneg hy.1
                    rw [h1, h2, intervalIntegral.integral_const_mul, integral_id, integral_id]
                    ring
                  rw [h_abs_int]
                  field_simp [hh.ne']
        calc
          |(∫ z in OMA.S_mo_282659.unitInterval, (f z - f x) * OMA.S_mo_282659.box h (x - z)) -
              f x * (1 - OMA.P_mo_282659.cov h x)|
              ≤ |∫ z in OMA.S_mo_282659.unitInterval, (f z - f x) * OMA.S_mo_282659.box h (x - z)| +
                  |f x * (1 - OMA.P_mo_282659.cov h x)| := abs_sub _ _
          _ ≤ L * h / 2 + M * (1 - OMA.P_mo_282659.cov h x) := add_le_add h_term1 h_term2
      have h_int_lhs : IntegrableOn (fun x => |OMA.P_mo_282659.kernelMean f h x - f x|)
          OMA.S_mo_282659.unitInterval :=
        ((Integrable.of_bound (OMA.P_mo_282659.measurable_kernelMean hf h).aestronglyMeasurable
          ((2 * h)⁻¹) (Filter.Eventually.of_forall (OMA.P_mo_282659.norm_kernelMean_le hf hh))).sub hf.2.2.1).abs
      have h_int_cov : IntegrableOn (fun x => 1 - OMA.P_mo_282659.cov h x)
          OMA.S_mo_282659.unitInterval := by
        refine (integrable_const 1).sub ?_
        refine Integrable.of_bound ?_ ((2 * h)⁻¹) (Filter.Eventually.of_forall fun x => ?_)
        · have hm : StronglyMeasurable (fun p : ℝ × ℝ => OMA.S_mo_282659.box h (p.1 - p.2)) :=
            ((OMA.P_mo_282659.measurable_box h).comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
          exact hm.integral_prod_right.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (OMA.P_mo_282659.cov_nonneg hh x)]
          exact (OMA.P_mo_282659.cov_le_one hh x).trans ((one_le_inv₀ (by positivity)).mpr (by linarith))
      have h_int_rhs : IntegrableOn (fun x => L * h / 2 + M * (1 - OMA.P_mo_282659.cov h x))
          OMA.S_mo_282659.unitInterval :=
        (integrable_const _).add (h_int_cov.const_mul M)
      calc
        ∫ x in OMA.S_mo_282659.unitInterval, |OMA.P_mo_282659.kernelMean f h x - f x|
            ≤ ∫ x in OMA.S_mo_282659.unitInterval, (L * h / 2 + M * (1 - OMA.P_mo_282659.cov h x)) :=
              setIntegral_mono_on h_int_lhs h_int_rhs OMA.P_mo_282659.measurableSet_unitInterval h_pt
        _ = (∫ _ in OMA.S_mo_282659.unitInterval, (L * h / 2)) +
              M * ∫ x in OMA.S_mo_282659.unitInterval, (1 - OMA.P_mo_282659.cov h x) := by
              rw [integral_add (integrable_const _) (h_int_cov.const_mul M), integral_const_mul]
        _ = L * h / 2 + M * (h / 2) := by
              rw [setIntegral_const, OMA.P_mo_282659.volume_real_unitInterval,
                OMA.P_mo_282659.integral_one_sub_cov hh hh_half]
              simp
        _ = (L + M) * h / 2 := by ring
    linarith
  · intro f n h M hf hn hh _ hC2 hf0 hM
    have := OMA.P_mo_282659.isProbabilityMeasure_μf hf
    have := OMA.P_mo_282659.isProbabilityMeasure_unitInterval
    refine (OMA.P_mo_282659.risk_le_stochastic_plus_bias hf hn hh).trans ?_
    have hbias : ∫ x in OMA.S_mo_282659.unitInterval,
        |OMA.P_mo_282659.kernelMean f h x - f x| ≤ M * h ^ 2 / 6 := by
      have h_pt : ∀ x : ℝ, |OMA.P_mo_282659.kernelMean f h x - f x| ≤ M * h ^ 2 / 6 := by
        intro x
        have hkm : OMA.P_mo_282659.kernelMean f h x =
            ∫ z : ℝ, f z * OMA.S_mo_282659.box h (x - z) := by
          unfold OMA.P_mo_282659.kernelMean
          rw [OMA.P_mo_282659.integral_μf hf]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
          simp [hf0 z hz]
        have hu : OMA.P_mo_282659.kernelMean f h x =
            (2 * h)⁻¹ * ∫ u in Set.Icc (-h) h, f (x + u) := by
          rw [hkm]
          rw [← integral_add_right_eq_self (fun z => f z * OMA.S_mo_282659.box h (x - z)) x]
          have hsub_fn : (fun u : ℝ => f (u + x) * OMA.S_mo_282659.box h (x - (u + x))) =
              Set.indicator (Set.Icc (-h) h) (fun u => (2 * h)⁻¹ * f (x + u)) := by
            ext u
            unfold OMA.S_mo_282659.box
            simp only [Set.indicator, Set.mem_Icc]
            by_cases hu : -h ≤ u ∧ u ≤ h
            · have h1 : |x - (u + x)| ≤ h := by
                rw [show x - (u + x) = -u by ring, abs_neg, abs_le]
                exact hu
              rw [if_pos h1, if_pos hu]
              ring
            · have h1 : ¬(|x - (u + x)| ≤ h) := by
                rw [show x - (u + x) = -u by ring, abs_neg, abs_le]
                exact hu
              rw [if_neg h1, if_neg hu, mul_zero]
          rw [hsub_fn, integral_indicator measurableSet_Icc, integral_const_mul]
        have hfx : f x = (2 * h)⁻¹ * ∫ _ in Set.Icc (-h) h, f x := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          field_simp [hh.ne']
          ring
        have hlin : (0 : ℝ) = (2 * h)⁻¹ * ∫ u in Set.Icc (-h) h, (u * deriv f x) := by
          have hint_u : ∫ u in Set.Icc (-h) h, u = 0 := by
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
              integral_id]
            ring
          rw [integral_mul_const, hint_u, zero_mul, mul_zero]
        have hint_taylor : IntegrableOn (fun u => f (x + u) - f x - u * deriv f x) (Set.Icc (-h) h) :=
          ((hC2.continuous.comp (continuous_const.add continuous_id)).sub continuous_const |>.sub
            (continuous_id.mul continuous_const)).integrableOn_Icc
        have hint_quad : IntegrableOn (fun u => M * u ^ 2 / 2) (Set.Icc (-h) h) :=
          ((continuous_const.mul (continuous_id.pow 2)).div_const 2).integrableOn_Icc
        have hdiff_eq : OMA.P_mo_282659.kernelMean f h x - f x =
            (2 * h)⁻¹ * ∫ u in Set.Icc (-h) h, (f (x + u) - f x - u * deriv f x) := by
          have hf_int : IntegrableOn (fun u => f (x + u)) (Set.Icc (-h) h) :=
            (hC2.continuous.comp (continuous_const.add continuous_id)).integrableOn_Icc
          have h1_int : IntegrableOn (fun _ : ℝ => f x) (Set.Icc (-h) h) :=
            (continuous_const : Continuous fun _ : ℝ => f x).integrableOn_Icc
          have h2_int : IntegrableOn (fun u => u * deriv f x) (Set.Icc (-h) h) :=
            (continuous_id.mul continuous_const).integrableOn_Icc
          have hsub1 : ∫ u in Set.Icc (-h) h, (f (x + u) - f x) =
              (∫ u in Set.Icc (-h) h, f (x + u)) - ∫ _ in Set.Icc (-h) h, f x :=
            integral_sub hf_int h1_int
          have hsub2 : ∫ u in Set.Icc (-h) h, (f (x + u) - f x - u * deriv f x) =
              (∫ u in Set.Icc (-h) h, (f (x + u) - f x)) - ∫ u in Set.Icc (-h) h, u * deriv f x :=
            integral_sub (hf_int.sub h1_int) h2_int
          calc
            OMA.P_mo_282659.kernelMean f h x - f x
                = (2 * h)⁻¹ * ((∫ u in Set.Icc (-h) h, f (x + u)) -
                    (∫ _ in Set.Icc (-h) h, f x) - (∫ u in Set.Icc (-h) h, u * deriv f x)) := by
                  conv_lhs => rw [hu, hfx]
                  have : (2 * h)⁻¹ * ∫ u in Set.Icc (-h) h, u * deriv f x = 0 := hlin.symm
                  linarith
            _ = (2 * h)⁻¹ * ∫ u in Set.Icc (-h) h, (f (x + u) - f x - u * deriv f x) := by
                  rw [← hsub1, ← hsub2]
        rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
        calc
          (2 * h)⁻¹ * |∫ u in Set.Icc (-h) h, (f (x + u) - f x - u * deriv f x)|
              ≤ (2 * h)⁻¹ * ∫ u in Set.Icc (-h) h, |f (x + u) - f x - u * deriv f x| := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun u => f (x + u) - f x - u * deriv f x)
          _ ≤ (2 * h)⁻¹ * ∫ u in Set.Icc (-h) h, (M * u ^ 2 / 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine setIntegral_mono_on hint_taylor.abs hint_quad measurableSet_Icc fun u _ =>
                  OMA.P_mo_282659.taylor_second_order hC2 hM x u
          _ = M * h ^ 2 / 6 := by
                have h_int_sq : ∫ u in Set.Icc (-h) h, u ^ 2 = 2 * h ^ 3 / 3 := by
                  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
                    integral_pow]
                  ring
                have : (fun u : ℝ => M * u ^ 2 / 2) = fun u => (M / 2) * u ^ 2 := by
                  ext u; ring
                rw [this, integral_const_mul, h_int_sq]
                field_simp [hh.ne']
                ring
      have h_int_lhs : IntegrableOn (fun x => |OMA.P_mo_282659.kernelMean f h x - f x|)
          OMA.S_mo_282659.unitInterval :=
        ((Integrable.of_bound (OMA.P_mo_282659.measurable_kernelMean hf h).aestronglyMeasurable
          ((2 * h)⁻¹) (Filter.Eventually.of_forall (OMA.P_mo_282659.norm_kernelMean_le hf hh))).sub hf.2.2.1).abs
      calc
        ∫ x in OMA.S_mo_282659.unitInterval, |OMA.P_mo_282659.kernelMean f h x - f x|
            ≤ ∫ _ in OMA.S_mo_282659.unitInterval, (M * h ^ 2 / 6) :=
              setIntegral_mono_on h_int_lhs (integrableOn_const (hs := OMA.P_mo_282659.unitInterval_ne_top))
                OMA.P_mo_282659.measurableSet_unitInterval fun x _ => h_pt x
        _ = M * h ^ 2 / 6 := by
              rw [setIntegral_const, OMA.P_mo_282659.volume_real_unitInterval]
              simp
    linarith
  · intro n h hn hh hh_half
    let f : ℝ → ℝ := fun _ => 1
    have := OMA.P_mo_282659.isProbabilityMeasure_unitInterval
    have hf : OMA.S_mo_282659.IsDensity f := by
      refine ⟨measurable_const, fun _ _ => zero_le_one,
        integrableOn_const (hs := OMA.P_mo_282659.unitInterval_ne_top), ?_⟩
      rw [setIntegral_const, OMA.P_mo_282659.volume_real_unitInterval]
      simp
    have := OMA.P_mo_282659.isProbabilityMeasure_μf hf
    have := OMA.P_mo_282659.isProbabilityMeasure_samples hf n
    have hcov_eq : ∀ x : ℝ, OMA.P_mo_282659.kernelMean f h x = OMA.P_mo_282659.cov h x := by
      intro x
      unfold OMA.P_mo_282659.kernelMean
      rw [OMA.P_mo_282659.integral_μf hf]
      simp [f, OMA.P_mo_282659.cov]
    have hmean_est : ∀ x : ℝ,
        ∫ z, OMA.S_mo_282659.estimator h z x ∂(OMA.S_mo_282659.samples f n) = OMA.P_mo_282659.cov h x := by
      intro x
      rw [← hcov_eq x]
      unfold OMA.S_mo_282659.estimator
      rw [integral_div]
      have hint_i : ∀ i : Fin n,
          Integrable (fun z : Fin n → ℝ => OMA.S_mo_282659.box h (x - z i))
            (OMA.S_mo_282659.samples f n) := fun i =>
        Integrable.of_bound ((OMA.P_mo_282659.measurable_box h).comp
          (measurable_const.sub (measurable_pi_apply i))).aestronglyMeasurable
          ((2 * h)⁻¹) (Filter.Eventually.of_forall fun z => OMA.P_mo_282659.norm_box_le hh (x - z i))
      rw [integral_finsetSum _ fun i _ => hint_i i]
      have hterm : ∀ i : Fin n,
          ∫ z : Fin n → ℝ, OMA.S_mo_282659.box h (x - z i) ∂(OMA.S_mo_282659.samples f n) =
            OMA.P_mo_282659.kernelMean f h x := by
        intro i
        have hmap : ∫ z : Fin n → ℝ, OMA.S_mo_282659.box h (x - z i) ∂(OMA.S_mo_282659.samples f n) =
            ∫ u, OMA.S_mo_282659.box h (x - u) ∂((OMA.S_mo_282659.samples f n).map (fun z => z i)) := by
          rw [integral_map (measurable_pi_apply i).aemeasurable]
          exact ((OMA.P_mo_282659.measurable_box h).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable
        rw [hmap, OMA.P_mo_282659.map_eval_samples hf i]
        rfl
      simp_rw [hterm]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      simp [hn_pos.ne']
    let F : (Fin n → ℝ) → ℝ → ℝ := fun z x => |OMA.S_mo_282659.estimator h z x - 1|
    have hF_bdd : ∀ p : (Fin n → ℝ) × ℝ, ‖Function.uncurry F p‖ ≤ (2 * h)⁻¹ + 1 := by
      intro ⟨z, x⟩
      simp only [Function.uncurry, F, Real.norm_eq_abs, abs_abs]
      calc
        |OMA.S_mo_282659.estimator h z x - 1|
            ≤ ‖OMA.S_mo_282659.estimator h z x‖ + ‖(1 : ℝ)‖ := by
              simpa [Real.norm_eq_abs] using norm_sub_le (OMA.S_mo_282659.estimator h z x) 1
        _ ≤ (2 * h)⁻¹ + 1 := by simpa using add_le_add_right (OMA.P_mo_282659.norm_estimator_le hn hh z x) 1
    let ν : Measure ℝ := volume.restrict OMA.S_mo_282659.unitInterval
    have hν_prob : IsProbabilityMeasure ν := OMA.P_mo_282659.isProbabilityMeasure_unitInterval
    have hF_meas : Measurable (Function.uncurry F) :=
      ((OMA.P_mo_282659.measurable_estimator h).sub measurable_const).abs
    have hF_int : Integrable (Function.uncurry F) ((OMA.S_mo_282659.samples f n).prod ν) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable ((2 * h)⁻¹ + 1) (Filter.Eventually.of_forall hF_bdd)
    have hrisk_swap : OMA.S_mo_282659.risk f n h =
        ∫ x in OMA.S_mo_282659.unitInterval,
          ∫ z, |OMA.S_mo_282659.estimator h z x - 1| ∂(OMA.S_mo_282659.samples f n) := by
      change (∫ z, (∫ x, F z x ∂ν) ∂(OMA.S_mo_282659.samples f n)) =
        ∫ x, (∫ z, F z x ∂(OMA.S_mo_282659.samples f n)) ∂ν
      exact integral_integral_swap hF_int
    have h_jensen : ∀ x : ℝ,
        1 - OMA.P_mo_282659.cov h x ≤
          ∫ z, |OMA.S_mo_282659.estimator h z x - 1| ∂(OMA.S_mo_282659.samples f n) := by
      intro x
      have hint_z : Integrable (fun z : Fin n → ℝ => OMA.S_mo_282659.estimator h z x)
          (OMA.S_mo_282659.samples f n) :=
        Integrable.of_bound ((OMA.P_mo_282659.measurable_estimator h).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          ((2 * h)⁻¹) (Filter.Eventually.of_forall fun z => OMA.P_mo_282659.norm_estimator_le hn hh z x)
      have hsub_int : ∫ z, (OMA.S_mo_282659.estimator h z x - 1) ∂(OMA.S_mo_282659.samples f n) =
          OMA.P_mo_282659.cov h x - 1 := by
        have h1 := integral_sub hint_z (integrable_const (1 : ℝ))
        rw [h1, integral_const, hmean_est x]
        simp
      calc
        1 - OMA.P_mo_282659.cov h x
            = |OMA.P_mo_282659.cov h x - 1| := by
              rw [abs_of_nonpos (sub_nonpos.mpr (OMA.P_mo_282659.cov_le_one hh x))]; ring
        _ = |∫ z, (OMA.S_mo_282659.estimator h z x - 1) ∂(OMA.S_mo_282659.samples f n)| := by
              rw [hsub_int]
        _ ≤ ∫ z, |OMA.S_mo_282659.estimator h z x - 1| ∂(OMA.S_mo_282659.samples f n) := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun z : Fin n → ℝ => OMA.S_mo_282659.estimator h z x - 1)
    have h_int_rhs : Integrable (fun x =>
        ∫ z, |OMA.S_mo_282659.estimator h z x - 1| ∂(OMA.S_mo_282659.samples f n)) ν :=
      hF_int.integral_prod_right
    calc
      h / 2 = ∫ x in OMA.S_mo_282659.unitInterval, (1 - OMA.P_mo_282659.cov h x) :=
        (OMA.P_mo_282659.integral_one_sub_cov hh hh_half).symm
      _ ≤ ∫ x in OMA.S_mo_282659.unitInterval,
            ∫ z, |OMA.S_mo_282659.estimator h z x - 1| ∂(OMA.S_mo_282659.samples f n) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sub_nonneg.mpr (OMA.P_mo_282659.cov_le_one hh x))
            h_int_rhs (Filter.Eventually.of_forall h_jensen)
      _ = OMA.S_mo_282659.risk f n h := hrisk_swap.symm
