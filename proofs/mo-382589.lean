import OMAStatements.S_mo_382589

open OMA.S_mo_382589
open Set MeasureTheory Filter Topology LineDeriv
open scoped ENNReal Distributions LineDeriv

namespace OMA.P_mo_382589

lemma wmeas : Measurable weight := Real.continuous_sqrt.measurable.inv
lemma wcont {s : ℝ} (hs : 0 < s) : ContinuousAt weight s :=
  Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.2 hs).ne'
lemma wpos {s : ℝ} (hs : 0 < s) : 0 < weight s := inv_pos.2 (Real.sqrt_pos.2 hs)
lemma wsq {s : ℝ} (hs : 0 < s) : weight s ^ 2 = s⁻¹ := by
  rw [weight, inv_pow, Real.sq_sqrt hs.le]

lemma multInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] {U : TopologicalSpace.Opens E}
    {f : E → ℝ} (hf : LocallyIntegrableOn f U volume) (φ : 𝓓(U, ℝ)) :
    Integrable (fun x => f x * φ x) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact LocallyIntegrableOn.integrableOn_compact_subset
      (hf.mul_continuousOn φ.continuous.continuousOn U.isOpen.isLocallyClosed) φ.tsupport_subset φ.hasCompactSupport
  · intro x hx
    by_contra h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h])

lemma ld {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : TopologicalSpace.Opens E} (φ : 𝓓(U, ℝ)) (v x : E) :
    HasLineDerivAt ℝ φ ((∂_{v} φ) x) x v := by
  rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDifferentiableAt.hasLineDerivAt

lemma ibp {f g : Spacetime → ℝ} (hf : LocallyIntegrableOn f cylinder volume)
    (hg : LocallyIntegrableOn g cylinder volume) (v : Spacetime)
    (h : ∀ z ∈ (cylinder : Set Spacetime), HasLineDerivAt ℝ f (g z) z v)
    (φ : 𝓓(cylinder, ℝ)) :
    (∫ z, f z * (∂_{v} φ) z) = - ∫ z, g z * φ z := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  letI : (volume : Measure Spacetime).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (multInt hg φ) (multInt hf (∂_{v} φ))
    (multInt hf φ) (fun z hz => h z (φ.tsupport_subset hz)) (fun z _ => ld φ v z)

noncomputable def dweight (s : ℝ) : ℝ := -(1 / (2 * Real.sqrt s)) / (Real.sqrt s)^2
noncomputable def dwave (z : Spacetime) : ℝ := dweight (z.1.1 + z.1.2)

lemma sumpos {z : Spacetime} (hz : z ∈ (cylinder : Set Spacetime)) :
    0 < z.1.1 + z.1.2 := add_pos hz.1.1.1 hz.1.2.1

lemma waveLoc : LocallyIntegrableOn wave cylinder volume := by
  apply ContinuousOn.locallyIntegrableOn _ cylinder.isOpen.measurableSet
  intro z hz
  exact (ContinuousAt.comp (f := fun z : Spacetime => z.1.1 + z.1.2) (x := z) (wcont (sumpos hz)) (by fun_prop)).continuousWithinAt

lemma dwaveLoc : LocallyIntegrableOn dwave cylinder volume := by
  apply ContinuousOn.locallyIntegrableOn _ cylinder.isOpen.measurableSet
  intro z hz
  have hp := (Real.sqrt_pos.2 (sumpos hz)).ne'
  unfold dwave dweight
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

lemma waveDeriv (v : Spacetime) (hv : v.1.1 + v.1.2 = 1) (z : Spacetime)
    (hz : z ∈ (cylinder : Set Spacetime)) : HasLineDerivAt ℝ wave (dwave z) z v := by
  unfold HasLineDerivAt
  have hd : HasDerivAt weight (dwave z) (z.1.1 + z.1.2) := by
    unfold weight dwave dweight
    exact (Real.hasDerivAt_sqrt (sumpos hz).ne').inv (Real.sqrt_pos.2 (sumpos hz)).ne'
  have hd' : HasDerivAt weight (dwave z) (z.1.1 + z.1.2 + 0) := by
    rw [add_zero]
    exact hd
  have heq : (fun t : ℝ => wave (z + t • v)) = (fun t : ℝ => weight (z.1.1 + z.1.2 + t)) := by
    ext t
    change weight (z.1.1 + t * v.1.1 + (z.1.2 + t * v.1.2)) =
      weight (z.1.1 + z.1.2 + t)
    congr 1
    rw [show z.1.1 + t * v.1.1 + (z.1.2 + t * v.1.2) =
      z.1.1 + z.1.2 + t * (v.1.1 + v.1.2) by ring, hv, mul_one]
  rw [heq]
  exact hd'.comp_const_add _ _

lemma invariant (f : ℝ → ℝ) (v : Spacetime) (hv : v.1.1 + v.1.2 = 0)
    (z : Spacetime) : HasLineDerivAt ℝ (fun z : Spacetime => f (z.1.1 + z.1.2)) 0 z v := by
  unfold HasLineDerivAt
  convert hasDerivAt_const (0 : ℝ) (f (z.1.1 + z.1.2)) using 1
  ext t
  change f (z.1.1 + t * v.1.1 + (z.1.2 + t * v.1.2)) = f (z.1.1 + z.1.2)
  congr 1
  rw [show z.1.1 + t * v.1.1 + (z.1.2 + t * v.1.2) =
    z.1.1 + z.1.2 + t * (v.1.1 + v.1.2) by ring, hv, mul_zero, add_zero]

lemma pde : SolvesWaveEquation wave := by
  intro φ
  rw [ibp waveLoc dwaveLoc timeVec (waveDeriv _ (by norm_num [timeVec])) (∂_{timeVec} φ),
    ibp waveLoc dwaveLoc spaceVec (waveDeriv _ (by norm_num [spaceVec])) (∂_{spaceVec} φ),
    ibp waveLoc (locallyIntegrable_zero.locallyIntegrableOn _) transverseVec
      (fun z _ => invariant weight _ (by norm_num [transverseVec]) z) (∂_{transverseVec} φ)]
  have hh := ibp dwaveLoc (locallyIntegrable_zero.locallyIntegrableOn _) (timeVec - spaceVec)
    (fun z _ => invariant dweight _ (by norm_num [timeVec, spaceVec]) z) φ
  simp only [sub_eq_add_neg, lineDerivOp_left_add, lineDerivOp_left_neg,
    IsAddApply.add_apply, IsNegApply.neg_apply, mul_add, mul_neg, zero_mul,
    integral_zero, neg_zero] at hh ⊢
  have hi := integral_add (multInt dwaveLoc (∂_{timeVec} φ)) (multInt dwaveLoc (∂_{spaceVec} φ)).neg
  simp only [Pi.neg_apply, integral_neg] at hi
  rw [hi] at hh
  linarith

lemma wInt : Integrable weight (volume.restrict timeWindow) := by
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1/2 : ℝ)) zero_lt_one).2 (by norm_num)
  apply h.congr_fun _ measurableSet_Ioo
  intro x hx
  change x ^ (-(1/2 : ℝ)) = weight x
  rw [weight, Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le]

lemma waveL2 : MemLp wave 2 (volume.restrict (cylinder : Set Spacetime)) := by
  apply (integrable_norm_rpow_iff (wmeas.comp (by fun_prop : Measurable (fun z : Spacetime => z.1.1 + z.1.2))).aestronglyMeasurable (by norm_num) (by norm_num)).1
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict timeWindow) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h := (wInt.mul_prod wInt).mul_prod h1
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  apply h.mono' (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact ((wmeas.comp (by fun_prop : Measurable (fun z : Spacetime => z.1.1 + z.1.2))).norm.pow_const 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (cylinder.isOpen.measurableSet)] with z hz
  have ht : 0 < z.1.1 := hz.1.1.1
  have hx : 0 < z.1.2 := hz.1.2.1
  simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_pos (wpos (sumpos hz)), mul_one]
  rw [abs_of_nonneg (sq_nonneg (weight (z.1.1 + z.1.2))), wsq (sumpos hz), weight, weight, ← mul_inv]
  apply inv_anti₀ (by positivity)
  nlinarith [Real.sq_sqrt ht.le, Real.sq_sqrt hx.le, sq_nonneg (Real.sqrt z.1.1 - Real.sqrt z.1.2)]

lemma noTrace : ¬ ∃ g : ℝ × ℝ → ℝ, MemLp g 2 (volume.restrict (face : Set (ℝ × ℝ))) ∧
    HasDistributionalTrace (fun t p => weight (t + p.1)) g := by
  rintro ⟨g, hg, htrace⟩
  let f : ℝ × ℝ → ℝ := fun p => weight p.1
  have hfl : LocallyIntegrableOn f face volume := by
    apply ContinuousOn.locallyIntegrableOn _ face.isOpen.measurableSet
    intro p hp
    exact ((wcont hp.1.1).comp continuous_fst.continuousAt).continuousWithinAt
  haveI : IsFiniteMeasure (volume.restrict (face : Set (ℝ × ℝ))) := by
    change IsFiniteMeasure (volume.restrict (timeWindow ×ˢ timeWindow))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    unfold timeWindow
    infer_instance
  have hgI : IntegrableOn g (face : Set (ℝ × ℝ)) volume := hg.integrable (by norm_num)
  have hgl : LocallyIntegrableOn g face volume := hgI.locallyIntegrableOn
  have heq : ∀ᵐ p ∂volume, p ∈ (face : Set (ℝ × ℝ)) → (g - f) p = 0 := by
    apply face.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgl.sub hfl)
    intro φ hφ hc hs
    let ψ : 𝓓(face, ℝ) := ⟨φ, hφ, hc, hs⟩
    have hlim : Tendsto (fun t : ℝ => ∫ p : ℝ × ℝ, ψ p * weight (t + p.1))
        (nhdsWithin 0 timeWindow) (nhds (∫ p, ψ p * f p)) := by
      apply tendsto_integral_filter_of_dominated_convergence (bound := fun p => ‖f p * ψ p‖)
      · exact Eventually.of_forall fun t => (ψ.continuous.measurable.mul (wmeas.comp (by fun_prop))).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t ht
        apply Eventually.of_forall
        intro p
        by_cases hp : p ∈ (face : Set (ℝ × ℝ))
        · simp only [Real.norm_eq_abs, abs_mul, f, abs_of_pos (wpos hp.1.1), abs_of_pos (wpos (add_pos ht.1 hp.1.1))]
          rw [mul_comm (weight p.1)]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact inv_anti₀ (Real.sqrt_pos.2 hp.1.1) (Real.sqrt_le_sqrt (by linarith [ht.1]))
        · simp [image_eq_zero_of_notMem_tsupport (fun h => hp (ψ.tsupport_subset h))]
      · exact (multInt hfl ψ).norm
      · apply Eventually.of_forall
        intro p
        by_cases hp : p ∈ (face : Set (ℝ × ℝ))
        · have H : Tendsto (fun t : ℝ => weight (t + p.1)) (nhds 0) (nhds (weight p.1)) :=
            by
              have hc : ContinuousAt weight ((0 : ℝ) + p.1) := wcont (by simpa using hp.1.1)
              have H := (ContinuousAt.comp (f := fun t : ℝ => t + p.1) (x := 0) hc (by fun_prop))
              simpa [ContinuousAt, Function.comp_def, zero_add] using H
          exact tendsto_const_nhds.mul (H.mono_left nhdsWithin_le_nhds)
        · simp [image_eq_zero_of_notMem_tsupport (fun h => hp (ψ.tsupport_subset h)), tendsto_const_nhds]
    haveI : NeBot (nhdsWithin 0 timeWindow) := left_nhdsWithin_Ioo_neBot zero_lt_one
    have h := tendsto_nhds_unique (htrace ψ) hlim
    change (∫ p, ψ p • (g - f) p) = 0
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (by simpa [mul_comm] using multInt hgl ψ)
      (by simpa [mul_comm] using multInt hfl ψ)]
    exact sub_eq_zero.mpr h
  have hgf : g =ᵐ[volume.restrict (face : Set (ℝ × ℝ))] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' face.isOpen.measurableSet]
    filter_upwards [heq] with p hp hp'
    exact sub_eq_zero.mp (hp hp')
  have h := (MemLp.ae_eq hgf hg).integrable_norm_pow (p := 2) (by norm_num)
  have hi : Integrable (fun p : ℝ × ℝ => p.1⁻¹) (volume.restrict (face : Set (ℝ × ℝ))) := by
    apply h.congr
    filter_upwards [ae_restrict_mem face.isOpen.measurableSet] with p hp
    simp [f, Real.norm_eq_abs, abs_of_pos (wpos hp.1.1), wsq hp.1.1]
  change Integrable (fun p : ℝ × ℝ => p.1⁻¹) (volume.restrict (timeWindow ×ˢ timeWindow)) at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  have hi' := hi.of_comp_fst (μ := volume.restrict timeWindow) (ν := volume.restrict timeWindow)
    (by simp [Measure.restrict_eq_zero, timeWindow, Real.volume_Ioo])
  have hn := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 : ℝ)) zero_lt_one).1
    (by simpa [Real.rpow_neg_one, IntegrableOn, timeWindow] using hi')
  norm_num at hn

end OMA.P_mo_382589

open OMA.P_mo_382589

theorem OMA.solution : type_of% @OMA.S_mo_382589.main := by
  refine ⟨waveL2, pde, noTrace, ?_⟩
  simpa [wave, add_comm] using noTrace
