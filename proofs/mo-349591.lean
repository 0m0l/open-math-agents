import OMAStatements.S_mo_349591

open OMA.S_mo_349591
open Filter MeasureTheory Set Topology Complex
open scoped ComplexConjugate

private theorem wc : (fun z : ℂ => (weight z : ℂ)) =
    fun z => (z * conj z)⁻¹ := by
  funext z
  simp [weight, mul_conj]

private theorem cdconj : ContDiff ℝ ⊤ (conj : ℂ → ℂ) :=
  conjCLE.toContinuousLinearMap.contDiff

private theorem hwcd (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (fun z : ℂ => (weight z : ℂ)) z := by
  rw [wc]
  apply ContDiffAt.inv
  · exact (contDiff_id.mul (cdconj.of_le le_top)).contDiffAt
  · exact mul_ne_zero hz (by simpa using hz)

private theorem dzmul {a b : ℂ → ℂ} {z : ℂ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    dz (fun x => a x * b x) z = a z * dz b z + b z * dz a z := by
  simp only [dz, fderiv_fun_mul ha hb, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem dzweight (z : ℂ) (hz : z ≠ 0) :
    dz (fun z : ℂ => (weight z : ℂ)) z = -(weight z : ℂ) * z⁻¹ := by
  rw [wc, dz]
  have hc := conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)
  have hp := (hasFDerivAt_id z).mul hc
  have hn : z * conj z ≠ 0 := mul_ne_zero hz (by simpa using hz)
  have hi := (hasDerivAt_inv hn).complexToReal_fderiv.comp z hp
  change HasFDerivAt (fun z : ℂ => (z * conj z)⁻¹) _ z at hi
  rw [hi.fderiv, congrFun wc z]
  simp [ContinuousLinearMap.comp_apply, conj_I, smul_eq_mul]
  field_simp [hz, show conj z ≠ 0 by simpa using hz]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem lap (f : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hd : DifferentiableAt ℝ (dbar f) z) :
    weightedLaplace f z = -dz (dbar f) z + z⁻¹ * dbar f z := by
  unfold weightedLaplace weightedAdjoint
  rw [dzmul ((hwcd z hz).differentiableAt (by norm_num)) hd, dzweight z hz]
  have hw : (weight z : ℂ) ≠ 0 := by
    rw [show (weight z : ℂ) = (z * conj z)⁻¹ from congrFun wc z]
    exact inv_ne_zero (mul_ne_zero hz (by simpa using hz))
  field_simp
  <;> ring

private theorem ibp (f g : ℂ → ℂ) (hf : IsTest f) (hg : IsTest g) :
    (∫ z : ℂ, (weight z : ℂ) * dbar f z * conj (g z)) =
      ∫ z : ℂ, (weight z : ℂ) * f z * conj (weightedAdjoint g z) := by
  let W : ℂ → ℂ := fun z => (weight z : ℂ) * g z
  let h : ℂ → ℂ := fun z => conj (W z)
  have hW : ContDiff ℝ 1 W := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport g |>.isOpen_compl.mem_nhds hg.2.2] with x hx
      simp [W, image_eq_zero_of_notMem_tsupport hx]
    · exact (hwcd z hz).mul hg.1.contDiffAt
  have hh : ContDiff ℝ 1 h := (cdconj.of_le le_top).comp hW
  have hWs : HasCompactSupport W := hg.2.1.mul_left
  have hhs : HasCompactSupport h := by
    apply hWs.of_isClosed_subset (isClosed_tsupport h)
    exact tsupport_comp_subset (g := (conj : ℂ → ℂ)) (by simp) W
  have hd (z v : ℂ) : fderiv ℝ h z v = conj (fderiv ℝ W z v) := by
    have H := conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      ((hW.differentiable (by norm_num)) z).hasFDerivAt
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) H.fderiv
  have ifh (v : ℂ) : Integrable (fun z => fderiv ℝ f z v * h z) :=
    ((hf.1.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.mul hh.continuous).integrable_of_hasCompactSupport hhs.mul_left
  have ihf (v : ℂ) : Integrable (fun z => f z * fderiv ℝ h z v) :=
    (hf.1.continuous.mul ((hh.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport hf.2.1.mul_right
  have H (v : ℂ) : (∫ z, f z * fderiv ℝ h z v) = - ∫ z, fderiv ℝ f z v * h z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (ifh v) (ihf v)
      ((hf.1.continuous.mul hh.continuous).integrable_of_hasCompactSupport hhs.mul_left)
      (fun z _ => hf.1.differentiable (by norm_num) z)
      (fun z _ => hh.differentiable (by norm_num) z)
  calc
    _ = ∫ z, (fderiv ℝ f z 1 * h z + Complex.I * (fderiv ℝ f z Complex.I * h z)) / 2 := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp [h, W, dbar]
      ring
    _ = ∫ z, -(f z * fderiv ℝ h z 1 + Complex.I * (f z * fderiv ℝ h z Complex.I)) / 2 := by
      rw [integral_div, integral_add (ifh 1) ((ifh Complex.I).const_mul _), integral_const_mul,
        integral_div, integral_neg, integral_add (ihf 1) ((ihf Complex.I).const_mul _),
        integral_const_mul, H 1, H Complex.I]
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z = 0
      · subst z
        simp [image_eq_zero_of_notMem_tsupport hf.2.2]
      · have hn : (weight z : ℂ) ≠ 0 := by
          rw [congrFun wc z]
          exact inv_ne_zero (mul_ne_zero hz (by simpa using hz))
        simp only [hd, weightedAdjoint, dz, show (fun x => (weight x : ℂ) * g x) = W from rfl,
          map_div₀, map_neg, map_sub, map_mul, conj_I, conj_ofReal, map_ofNat]
        field_simp
        <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_349591.main := by
  have hcon : ∀ z ∈ regular, weightedLaplace conj z = z⁻¹ := by
    have hc : dbar conj = fun _ => 1 := by
      funext z
      have hc : HasFDerivAt (conj : ℂ → ℂ) conjCLE.toContinuousLinearMap z :=
        conjCLE.toContinuousLinearMap.hasFDerivAt
      rw [dbar, hc.fderiv]
      simp [conj_I, Complex.I_mul_I]
    intro z hz
    rw [lap _ _ hz (by rw [hc]; fun_prop), hc]
    simp [dz]
  refine ⟨fun z hz => inv_pos.mpr (normSq_pos.mpr hz), ?_, ibp, lap, cdconj, hcon, ?_⟩
  · apply ContDiffOn.inv
    · exact (show ContDiff ℝ ⊤ Complex.normSq by
        change ContDiff ℝ ⊤ (fun z : ℂ => z.re * z.re + z.im * z.im)
        exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)).contDiffOn
    · exact fun z hz => (normSq_pos.mpr hz).ne'
  · rintro ⟨F, hF, he⟩
    have ht : Tendsto (fun z : ℂ => z * F z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have h : ContinuousWithinAt (fun z : ℂ => z * F z) {0}ᶜ 0 :=
        (continuousAt_id.mul hF).continuousWithinAt
      change Tendsto _ _ (𝓝 ((0 : ℂ) * F 0)) at h
      simpa only [zero_mul] using h
    have he' : (fun z : ℂ => z * F z) =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 1) := by
      filter_upwards [he, self_mem_nhdsWithin] with z hz hz'
      have hn : z ≠ 0 := hz'
      rw [hz, hcon z hn, mul_inv_cancel₀ hn]
    have ht' : Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := ht.congr' he'
    exact one_ne_zero (tendsto_nhds_unique ht' tendsto_const_nhds).symm
