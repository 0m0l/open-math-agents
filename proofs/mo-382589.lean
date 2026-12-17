import OMAStatements.S_mo_382589

open Set MeasureTheory Filter
open scoped ENNReal Distributions LineDeriv ContDiff

namespace OMA.S_mo_382589

theorem weight_measurable : Measurable weight := Real.continuous_sqrt.measurable.inv

theorem weight_integrable : IntegrableOn weight timeWindow := by
  have h : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) timeWindow :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  refine h.congr_fun ?_ measurableSet_Ioo
  intro s hs
  change s ^ (-(1 / 2) : ℝ) = (Real.sqrt s)⁻¹
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.1.le]

private theorem timeWindow_finite : IsFiniteMeasure (volume.restrict timeWindow) := by
  unfold timeWindow
  exact MeasureTheory.isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])

private theorem timeWindow_neZero : NeZero (volume.restrict timeWindow) := by
  refine ⟨fun h => ?_⟩
  have heq := congrArg (fun μ : Measure ℝ => μ univ) h
  simp [timeWindow, Measure.restrict_apply, Real.volume_Ioo] at heq

private theorem volume_face :
    volume.restrict (face : Set (ℝ × ℝ)) =
      (volume.restrict timeWindow).prod (volume.restrict timeWindow) := by
  change ((volume : Measure ℝ).prod volume).restrict (timeWindow ×ˢ timeWindow) = _
  rw [Measure.prod_restrict]

private theorem volume_cylinder :
    volume.restrict (cylinder : Set Spacetime) =
      (volume.restrict (face : Set (ℝ × ℝ))).prod (volume.restrict timeWindow) := by
  change ((volume : Measure (ℝ × ℝ)).prod volume).restrict
    ((face : Set (ℝ × ℝ)) ×ˢ timeWindow) = _
  rw [Measure.prod_restrict]

private theorem wave_memLp :
    MemLp wave 2 (volume.restrict (cylinder : Set Spacetime)) := by
  have hmeas : Measurable wave :=
    weight_measurable.comp (measurable_fst.fst.add measurable_fst.snd)
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  have hbase : Integrable (fun z : ℝ × ℝ => weight z.1 * weight z.2)
      (volume.restrict (face : Set (ℝ × ℝ))) := by
    rw [volume_face]
    exact weight_integrable.integrable.mul_prod weight_integrable.integrable
  have := timeWindow_finite
  have hlift := hbase.mul_prod (integrable_const (1 : ℝ) (μ := volume.restrict timeWindow))
  have hprod : Integrable (fun z : Spacetime => weight z.1.1 * weight z.1.2)
      (volume.restrict (cylinder : Set Spacetime)) := by
    rw [volume_cylinder]
    simpa only [mul_one] using hlift
  refine hprod.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem cylinder.isOpen.measurableSet] with z hz
  have hx : 0 < z.1.1 := hz.1.1.1
  have hy : 0 < z.1.2 := hz.1.2.1
  have hsx := Real.sqrt_pos.2 hx
  have hsy := Real.sqrt_pos.2 hy
  simp only [wave, weight, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (show 0 ≤ z.1.1 + z.1.2 by positivity), ← mul_inv]
  rw [abs_of_pos (inv_pos.2 (add_pos hx hy))]
  apply inv_anti₀ (mul_pos hsx hsy)
  nlinarith [sq_nonneg (Real.sqrt z.1.1 - Real.sqrt z.1.2), Real.sq_sqrt hx.le,
    Real.sq_sqrt hy.le]

theorem weight_not_memLp : ¬ MemLp weight 2 (volume.restrict timeWindow) := by
  intro h
  have hi : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) timeWindow := by
    refine IntegrableOn.congr_fun h.integrable_sq ?_ measurableSet_Ioo
    intro s hs
    change ((Real.sqrt s)⁻¹) ^ 2 = s ^ (-1 : ℝ)
    rw [inv_pow, Real.sq_sqrt hs.1.le, Real.rpow_neg_one]
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hi)


theorem contDiffOn_wave : ContDiffOn ℝ 2 wave (cylinder : Set Spacetime) := by
  have hsum : ContDiffOn ℝ 2 (fun z : Spacetime => z.1.1 + z.1.2) (cylinder : Set Spacetime) :=
    contDiffOn_fst.fst.add contDiffOn_fst.snd
  have hpos : ∀ z ∈ (cylinder : Set Spacetime), z.1.1 + z.1.2 ≠ 0 := by
    intro z hz
    have hx : 0 < z.1.1 := hz.1.1.1
    have hy : 0 < z.1.2 := hz.1.2.1
    exact (add_pos hx hy).ne'
  have hsqrt : ContDiffOn ℝ 2 (fun z : Spacetime => Real.sqrt (z.1.1 + z.1.2))
      (cylinder : Set Spacetime) := hsum.sqrt hpos
  exact hsqrt.inv fun z hz => (Real.sqrt_pos.2 (add_pos hz.1.1.1 hz.1.2.1)).ne'

theorem lineDeriv_wave_time (z : Spacetime) :
    lineDeriv ℝ wave z timeVec = deriv weight (z.1.1 + z.1.2) := by
  change deriv (fun h : ℝ => wave (z + h • timeVec)) 0 = deriv weight (z.1.1 + z.1.2)
  have hfun : (fun h : ℝ => wave (z + h • timeVec)) =
      fun h : ℝ => weight (h + (z.1.1 + z.1.2)) := by
    funext h
    simp [wave, timeVec, add_comm, add_left_comm]
  rw [hfun]
  simpa using (deriv_comp_add_const (f := weight) (a := z.1.1 + z.1.2) (x := 0))

theorem lineDeriv_wave_space (z : Spacetime) :
    lineDeriv ℝ wave z spaceVec = deriv weight (z.1.1 + z.1.2) := by
  change deriv (fun h : ℝ => wave (z + h • spaceVec)) 0 = deriv weight (z.1.1 + z.1.2)
  have hfun : (fun h : ℝ => wave (z + h • spaceVec)) =
      fun h : ℝ => weight (h + (z.1.1 + z.1.2)) := by
    funext h
    simp [wave, spaceVec, add_comm, add_left_comm]
  rw [hfun]
  simpa using (deriv_comp_add_const (f := weight) (a := z.1.1 + z.1.2) (x := 0))

theorem lineDeriv2_wave_time (z : Spacetime) :
    lineDeriv ℝ (fun y => lineDeriv ℝ wave y timeVec) z timeVec =
      iteratedDeriv 2 weight (z.1.1 + z.1.2) := by
  rw [show (fun y => lineDeriv ℝ wave y timeVec) =
      (fun y => deriv weight (y.1.1 + y.1.2)) from funext lineDeriv_wave_time]
  change deriv (fun h : ℝ => deriv weight ((z + h • timeVec).1.1 + (z + h • timeVec).1.2)) 0 =
    iteratedDeriv 2 weight (z.1.1 + z.1.2)
  have hfun : (fun h : ℝ => deriv weight ((z + h • timeVec).1.1 + (z + h • timeVec).1.2)) =
      fun h : ℝ => deriv weight (h + (z.1.1 + z.1.2)) := by
    funext h
    simp [timeVec, add_comm, add_left_comm]
  rw [hfun]
  have hshift := (deriv_comp_add_const (f := deriv weight) (a := z.1.1 + z.1.2) (x := 0))
  rw [hshift]
  simp [iteratedDeriv_eq_iterate]

theorem lineDeriv2_wave_space (z : Spacetime) :
    lineDeriv ℝ (fun y => lineDeriv ℝ wave y spaceVec) z spaceVec =
      iteratedDeriv 2 weight (z.1.1 + z.1.2) := by
  rw [show (fun y => lineDeriv ℝ wave y spaceVec) =
      (fun y => deriv weight (y.1.1 + y.1.2)) from funext lineDeriv_wave_space]
  change deriv (fun h : ℝ => deriv weight ((z + h • spaceVec).1.1 + (z + h • spaceVec).1.2)) 0 =
    iteratedDeriv 2 weight (z.1.1 + z.1.2)
  have hfun : (fun h : ℝ => deriv weight ((z + h • spaceVec).1.1 + (z + h • spaceVec).1.2)) =
      fun h : ℝ => deriv weight (h + (z.1.1 + z.1.2)) := by
    funext h
    simp [spaceVec, add_comm, add_left_comm]
  rw [hfun]
  have hshift := (deriv_comp_add_const (f := deriv weight) (a := z.1.1 + z.1.2) (x := 0))
  rw [hshift]
  simp [iteratedDeriv_eq_iterate]

theorem wave_eq_wave (z : Spacetime) :
    lineDeriv ℝ (fun y => lineDeriv ℝ wave y timeVec) z timeVec =
      lineDeriv ℝ (fun y => lineDeriv ℝ wave y spaceVec) z spaceVec := by
  rw [lineDeriv2_wave_time, lineDeriv2_wave_space]

private theorem contDiffOn_lineDeriv {f : Spacetime → ℝ} {n m : ℕ∞ω}
    (hf : ContDiffOn ℝ n f (cylinder : Set Spacetime)) (hn : m + 1 ≤ n)
    (v : Spacetime) :
    ContDiffOn ℝ m (fun z => lineDeriv ℝ f z v) (cylinder : Set Spacetime) := by
  apply ((hf.fderiv_of_isOpen cylinder.isOpen hn).clm_apply contDiffOn_const).congr
  intro z hz
  have hn' : n ≠ 0 := ne_of_gt ((by simp : 0 < m + 1).trans_le hn)
  exact ((hf.differentiableOn hn').differentiableAt
    (cylinder.isOpen.mem_nhds hz)).lineDeriv_eq_fderiv

private theorem integral_mul_test_deriv {f : Spacetime → ℝ}
    (hf : ContDiffOn ℝ 1 f (cylinder : Set Spacetime)) (φ : 𝓓(cylinder, ℝ)) (v : Spacetime) :
    (∫ z, f z * (∂_{v} φ) z) = -∫ z, lineDeriv ℝ f z v * φ z := by
  let dφ : 𝓓(cylinder, ℝ) := ∂_{v} φ
  have hdφ (z : Spacetime) : dφ z = lineDeriv ℝ φ z v := by
    change (TestFunction.lineDerivCLM ℝ v φ : 𝓓(cylinder, ℝ)) z = _
    exact TestFunction.lineDerivCLM_apply_of_le (by simp)
  have hlocal (g : Spacetime → ℝ) (hg : ContinuousOn g (cylinder : Set Spacetime))
      (ψ : 𝓓(cylinder, ℝ)) : Integrable (fun z => g z * ψ z) := by
    have hlocal : LocallyIntegrableOn g (cylinder : Set Spacetime) volume :=
      hg.locallyIntegrableOn cylinder.isOpen.measurableSet
    have hi := ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hlocal
    change Integrable (fun z => ψ z * g z) _ at hi
    simpa only [mul_comm] using hi
  have hline : ContinuousOn (fun z => lineDeriv ℝ f z v) (cylinder : Set Spacetime) :=
    (contDiffOn_lineDeriv hf (m := 0) (by simp) v).continuousOn
  have : (volume : Measure Spacetime).IsAddHaarMeasure := by
    change ((volume : Measure (ℝ × ℝ)).prod volume).IsAddHaarMeasure
    infer_instance
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (hlocal _ hline φ) (hlocal _ hf.continuousOn dφ) (hlocal _ hf.continuousOn φ)
  · intro z hz
    have h := (hf.differentiableOn (by simp)).differentiableAt
      (cylinder.isOpen.mem_nhds (φ.tsupport_subset hz))
    rw [h.lineDeriv_eq_fderiv]
    exact h.hasFDerivAt.hasLineDerivAt v
  · intro z _
    have h := (φ.contDiff.differentiable (by simp)) z
    rw [hdφ, h.lineDeriv_eq_fderiv]
    exact h.hasFDerivAt.hasLineDerivAt v

private theorem lineDeriv_wave_transverse :
    (fun z => lineDeriv ℝ wave z transverseVec) = fun _ => 0 := by
  funext z
  change deriv (fun h : ℝ => wave (z + h • transverseVec)) 0 = 0
  have hconst : (fun h : ℝ => wave (z + h • transverseVec)) = fun _ => wave z := by
    funext h
    simp [wave, transverseVec]
  rw [hconst, deriv_const]

private theorem weak_wave : SolvesWaveEquation wave := by
  have h₁ : ContDiffOn ℝ 1 wave (cylinder : Set Spacetime) :=
    contDiffOn_wave.of_le (by norm_num)
  have twice (v : Spacetime) (φ : 𝓓(cylinder, ℝ)) :
      (∫ z, wave z * (∂_{v} (∂_{v} φ)) z) =
        ∫ z, lineDeriv ℝ (fun y => lineDeriv ℝ wave y v) z v * φ z := by
    have hd : ContDiffOn ℝ 1 (fun z => lineDeriv ℝ wave z v) (cylinder : Set Spacetime) :=
      contDiffOn_lineDeriv contDiffOn_wave (by norm_num) v
    rw [integral_mul_test_deriv h₁ (∂_{v} φ) v, integral_mul_test_deriv hd φ v, neg_neg]
  intro φ
  have hconst (z : Spacetime) : lineDeriv ℝ (fun _ : Spacetime => (0 : ℝ)) z transverseVec = 0 := by
    change deriv (fun _ : ℝ => (0 : ℝ)) 0 = 0
    simp
  rw [twice timeVec φ, twice spaceVec φ, twice transverseVec φ, lineDeriv_wave_transverse]
  simp [wave_eq_wave, hconst]

private noncomputable def faceWeight (p : ℝ × ℝ) : ℝ := weight p.1

private theorem faceWeight_integrable : IntegrableOn faceWeight (face : Set (ℝ × ℝ)) := by
  have := timeWindow_finite
  rw [IntegrableOn, volume_face]
  have h := weight_integrable.integrable.mul_prod
    (integrable_const (1 : ℝ) (μ := volume.restrict timeWindow))
  simp only [mul_one] at h
  exact h

private theorem faceWeight_not_memLp :
    ¬ MemLp faceWeight 2 (volume.restrict (face : Set (ℝ × ℝ))) := by
  intro h
  have hh := h.integrable_sq
  rw [volume_face] at hh
  have := timeWindow_neZero
  obtain ⟨_, hsection⟩ := hh.prod_left_ae.exists
  exact weight_not_memLp
    ((memLp_two_iff_integrable_sq weight_measurable.aestronglyMeasurable).2 hsection)

private theorem weight_locallyIntegrable :
    LocallyIntegrableOn faceWeight (face : Set (ℝ × ℝ)) volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict faceWeight_integrable.locallyIntegrable

private theorem trace_weight : HasDistributionalTrace (fun t p => wave ((t, p.1), p.2)) faceWeight := by
  intro φ
  have hprod : Integrable (fun x => φ x * faceWeight x) := by
    exact φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) weight_locallyIntegrable
  have hvanish {x : ℝ × ℝ} (hx : x ∉ (face : Set (ℝ × ℝ))) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖φ x * faceWeight x‖) ?_ ?_ hprod.norm ?_
  · exact Eventually.of_forall fun t =>
      (φ.continuous.measurable.mul (weight_measurable.comp
        (measurable_const.add measurable_fst))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht.1
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ (face : Set (ℝ × ℝ))
    · have hx0 : 0 < x.1 := hx.1.1
      have hmono : weight (t + x.1) ≤ weight x.1 :=
        inv_anti₀ (Real.sqrt_pos.2 hx0)
          (Real.sqrt_le_sqrt (by linarith))
      have hnonneg (s : ℝ) : 0 ≤ weight s := inv_nonneg.mpr (Real.sqrt_nonneg s)
      simp only [wave, faceWeight, norm_mul, Real.norm_of_nonneg (hnonneg _)]
      exact mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
    · simp [hvanish hx]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ (face : Set (ℝ × ℝ))
    · have hx0 : 0 < x.1 := hx.1.1
      have hc : ContinuousAt (fun t : ℝ => Real.sqrt (t + x.1)) 0 :=
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousAt
      have hv := hc.inv₀ (by simpa using (Real.sqrt_pos.2 hx0).ne')
      simpa [wave, faceWeight, weight] using
        (tendsto_const_nhds.mul (hv.continuousWithinAt (s := timeWindow)))
    · simpa only [hvanish hx, zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
          (nhdsWithin 0 timeWindow) (nhds 0))

private theorem no_L2_trace :
    ¬ ∃ g : ℝ × ℝ → ℝ, MemLp g 2 (volume.restrict (face : Set (ℝ × ℝ))) ∧
      HasDistributionalTrace (fun t p => wave ((t, p.1), p.2)) g := by
  rintro ⟨g, hg, htrace⟩
  have : IsFiniteMeasure (volume.restrict (face : Set (ℝ × ℝ))) := by
    rw [volume_face]
    have := timeWindow_finite
    infer_instance
  have hg_local : LocallyIntegrableOn g (face : Set (ℝ × ℝ)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg.integrable (by norm_num)).locallyIntegrable
  have hne : NeBot (nhdsWithin (0 : ℝ) timeWindow) :=
    left_nhdsWithin_Ioo_neBot zero_lt_one
  have hzero : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ (face : Set (ℝ × ℝ)) → (g - faceWeight) x = 0 := by
    apply face.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg_local.sub weight_locallyIntegrable)
    intro φ hφsmooth hφcompact hφsupport
    let ψ : 𝓓(face, ℝ) := ⟨φ, hφsmooth, hφcompact, hφsupport⟩
    have hpair : (∫ x, ψ x * g x) = ∫ x, ψ x * faceWeight x :=
      tendsto_nhds_unique (htrace ψ) (trace_weight ψ)
    have hgi : Integrable (fun x => ψ x * g x) :=
      ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hg_local
    have hwi : Integrable (fun x => ψ x * faceWeight x) :=
      ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) weight_locallyIntegrable
    change ∫ x, ψ x * (g x - faceWeight x) = 0
    simp_rw [mul_sub]
    rw [integral_sub hgi hwi, hpair, sub_self]
  have heq : g =ᵐ[volume.restrict (face : Set (ℝ × ℝ))] faceWeight := by
    change ∀ᵐ x ∂(volume.restrict (face : Set (ℝ × ℝ))), g x = faceWeight x
    rw [ae_restrict_iff' face.isOpen.measurableSet]
    filter_upwards [hzero] with x hx hxmem
    exact sub_eq_zero.mp (hx hxmem)
  exact faceWeight_not_memLp (hg.ae_eq heq)

private theorem solve : type_of% @OMA.S_mo_382589.main := by
  refine ⟨wave_memLp, weak_wave, no_L2_trace, ?_⟩
  simpa only [wave, add_comm] using no_L2_trace

end OMA.S_mo_382589

theorem OMA.solution : type_of% @OMA.S_mo_382589.main := OMA.S_mo_382589.solve
