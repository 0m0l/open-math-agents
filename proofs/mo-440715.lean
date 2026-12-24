import OMAStatements.S_mo_440715

open OMA.S_mo_440715
open Filter Set Complex
open scoped Topology Laplacian

namespace OMA.P_mo_440715

lemma local_phase {v : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ v z)
    (hz : v z ≠ 0) : IsLocalPhase v z (fun w => (v z).arg + (log (v w / v z)).im) := by
  have hd' : DifferentiableAt ℝ (fun w => v w / v z) z := by
    simpa only [div_eq_mul_inv] using hd.mul_const (v z)⁻¹
  have hs : v z / v z ∈ slitPlane := by simpa [hz] using one_mem_slitPlane
  have hl := (hasStrictFDerivAt_log_real hs).hasFDerivAt.differentiableAt.comp z hd'
  refine ⟨(imCLM.differentiableAt.comp z hl).const_add _, ?_⟩
  apply Filter.Eventually.of_forall
  intro w
  change v w = (‖v w‖ : ℂ) * exp (((v z).arg + (log (v w / v z)).im : ℝ) * I)
  rw [log_im, ofReal_add, add_mul, exp_add]
  have h := congrArg₂ (· * ·) (norm_mul_exp_arg_mul_I (v z))
    (norm_mul_exp_arg_mul_I (v w / v z))
  have hn : ‖v z‖ * ‖v w / v z‖ = ‖v w‖ := by
    rw [norm_div]
    field_simp [norm_ne_zero_iff.mpr hz]
  calc
    v w = v z * (v w / v z) := by field_simp
    _ = (‖v z‖ * exp ((v z).arg * I)) * (‖v w / v z‖ * exp ((v w / v z).arg * I)) := h.symm
    _ = (‖v w‖ : ℂ) * (exp ((v z).arg * I) * exp ((v w / v z).arg * I)) := by
      rw [← hn, ofReal_mul]
      ring

lemma phase_current {v : ℂ → ℂ} {z : ℂ} {ρ φ : ℂ → ℝ}
    (hρ : DifferentiableAt ℝ ρ z) (hφ : DifferentiableAt ℝ φ z)
    (h : v =ᶠ[𝓝 z] fun w => (ρ w : ℂ) * exp ((φ w : ℂ) * I)) (e : ℂ) :
    current v z e = ρ z ^ 2 * fderiv ℝ φ z e := by
  have ha := ofRealCLM.hasFDerivAt.comp z hρ.hasFDerivAt
  have hb := (ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt).mul_const I
  have hc := (ha.mul hb.cexp).congr_of_eventuallyEq h
  rw [current, hc.fderiv, h.eq_of_nhds]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, conjCLE_apply, Function.comp_apply, smul_eq_mul]
  let E := exp ((φ z : ℂ) * I)
  have hE : starRingEnd ℂ E * E = 1 := by
    simp [conj_mul', show ‖E‖ = 1 from norm_exp_ofReal_mul_I _]
  change (starRingEnd ℂ ((ρ z : ℂ) * E) *
    ((ρ z : ℂ) * (E * (I * (fderiv ℝ φ z e : ℂ))) + E * (fderiv ℝ ρ z e : ℂ))).im = _
  rw [map_mul, conj_ofReal]
  have heq : (ρ z : ℂ) * starRingEnd ℂ E *
      ((ρ z : ℂ) * (E * (I * (fderiv ℝ φ z e : ℂ))) + E * (fderiv ℝ ρ z e : ℂ)) =
      (starRingEnd ℂ E * E) * ((ρ z : ℂ) ^ 2 * (fderiv ℝ φ z e : ℂ) * I +
        (ρ z : ℂ) * (fderiv ℝ ρ z e : ℂ)) := by ring
  rw [heq, hE, one_mul]
  simp [pow_two, mul_assoc]

lemma linear_coord (L : ℂ →L[ℝ] ℝ) (x : ℂ) : L x = x.re * L 1 + x.im * L I := by
  calc
    L x = L (x.re • (1 : ℂ) + x.im • I) := by rw [real_smul, real_smul, mul_one, re_add_im]
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

noncomputable def fluxForm (v : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  current v z 1 • imCLM - current v z I • reCLM

lemma curr_diff {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z) (e : ℂ) :
    DifferentiableAt ℝ (fun w => current v w e) z ∧
    ∀ d : ℂ, fderiv ℝ (fun w => current v w e) z d =
      (starRingEnd ℂ (fderiv ℝ v z d) * fderiv ℝ v z e +
        starRingEnd ℂ (v z) * fderiv ℝ (fderiv ℝ v) z d e).im := by
  have h₁ := hv.differentiableAt (by decide)
  have h₂ := (hv.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have ha := conjCLE.toContinuousLinearMap.hasFDerivAt.comp z h₁.hasFDerivAt
  have hb := (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp z h₂.hasFDerivAt
  have hc := imCLM.hasFDerivAt.comp z (ha.mul hb)
  have hc' : HasFDerivAt (fun w => current v w e) _ z := hc
  refine ⟨hc'.differentiableAt, fun d => ?_⟩
  rw [hc'.fderiv]
  simp [Function.comp_apply, smul_eq_mul, mul_comm, add_comm]

lemma flux_closed {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z)
    (k : ℝ) (hk : Δ v z + (k : ℂ) * v z = 0) :
    DifferentiableAt ℝ (fluxForm v) z ∧
      ∀ x y, fderiv ℝ (fluxForm v) z x y = fderiv ℝ (fluxForm v) z y x := by
  obtain ⟨ha, ha'⟩ := curr_diff hv 1
  obtain ⟨hb, hb'⟩ := curr_diff hv I
  have hd := (ha.hasFDerivAt.smul_const imCLM).sub (hb.hasFDerivAt.smul_const reCLM)
  refine ⟨hd.differentiableAt, fun x y => ?_⟩
  have hdiv : fderiv ℝ (fun w => current v w 1) z 1 +
      fderiv ℝ (fun w => current v w I) z I = 0 := by
    rw [ha', hb']
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at hk
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hk
    have him := congrArg Complex.im (show starRingEnd ℂ (v z) *
        (fderiv ℝ (fderiv ℝ v) z 1 1 + fderiv ℝ (fderiv ℝ v) z I I) =
        -(k : ℂ) * (starRingEnd ℂ (v z) * v z) by
      have hh := eq_neg_of_add_eq_zero_left hk
      rw [hh]
      ring)
    rw [conj_mul', ← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ofReal_im, mul_add, add_im] at him
    simpa only [add_im, conj_mul', ← ofReal_pow, ofReal_im, zero_add] using him
  have he : fderiv ℝ (fluxForm v) z = _ := hd.fderiv
  rw [he]
  simp only [fluxForm, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, imCLM_apply, reCLM_apply, smul_eq_mul]
  rw [linear_coord _ x, linear_coord _ y, linear_coord _ x, linear_coord _ y]
  linear_combination (x.re * y.im - y.re * x.im) * hdiv

lemma flux_eval (v : ℂ → ℂ) (z u : ℂ) (r : ℝ) :
    fluxForm v z ((r : ℂ) * u * I) = r * current v z u := by
  let L : ℂ →L[ℝ] ℝ := imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (v z))).comp (fderiv ℝ v z))
  have hL (e : ℂ) : L e = current v z e := rfl
  rw [← hL u, linear_coord L u, hL, hL]
  simp [fluxForm, Complex.mul_im, Complex.mul_re]
  ring

end OMA.P_mo_440715

open OMA.P_mo_440715

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_440715.main := by
  intro G hG hstar v hv ε hε hcrit c r hr hdisk hboundary
  have hcd z (hz : z ∈ G) := hv.contDiffAt (hG.mem_nhds hz)
  have hs z (hz : z ∈ Metric.sphere c r) := hdisk (Metric.sphere_subset_closedBall hz)
  have hn z (hz : z ∈ Metric.sphere c r) : v z ≠ 0 := by
    have := hboundary z hz
    intro he
    rw [he, norm_zero] at this
    linarith
  refine ⟨fun z hz => ⟨_, local_phase ((hcd z (hs z hz)).differentiableAt (by decide)) (hn z hz)⟩,
    fun z hz ρ φ hρ hφ h e => phase_current hρ hφ h e, ?_⟩
  intro φ hφ
  have hc z (hz : z ∈ G) := flux_closed (hcd z hz) _ (hcrit z hz)
  obtain ⟨F,hF⟩ := (convex_closedBall c r).exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
    (ω := fluxForm v) (dω := fun z => fderiv ℝ (fluxForm v) z)
    (fun z hz => (hc z (hdisk hz)).1.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz x _ y _ => (hc z (hdisk hz)).2 x y)
  have hder θ : HasDerivAt (F ∘ circleMap c r) (r * current v (circleMap c r θ) (unitNormal θ)) θ := by
    have hh := (hF _ (circleMap_mem_closedBall c hr.le θ)).comp_hasDerivAt θ
      (hasDerivAt_circleMap c r θ) (Filter.Eventually.of_forall (circleMap_mem_closedBall c hr.le))
    simpa only [circleMap_zero, unitNormal, flux_eval] using hh
  have hi : Continuous (fun θ => r * current v (circleMap c r θ) (unitNormal θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hz := hs _ (circleMap_mem_sphere c hr.le θ)
    have h₁ := (hcd _ hz).continuousAt
    have h₂ := (hcd _ hz).continuousAt_fderiv (by decide)
    have hγ := (differentiable_circleMap c r θ).continuousAt
    have hU : ContinuousAt unitNormal θ := by unfold unitNormal; fun_prop
    unfold current
    fun_prop
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ)
    (hi.intervalIntegrable 0 (2 * Real.pi))
  have hperiod : circleMap c r (2 * Real.pi) = circleMap c r 0 := by
    simpa using periodic_circleMap c r (0 : ℝ)
  simp only [Function.comp_apply, hperiod, sub_self] at hmain
  convert hmain using 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  change r * ‖v (circleMap c r θ)‖ ^ 2 * fderiv ℝ (φ (circleMap c r θ))
    (circleMap c r θ) (unitNormal θ) = r * current v (circleMap c r θ) (unitNormal θ)
  have hz := circleMap_mem_sphere c hr.le θ
  obtain ⟨hφd,hφeq⟩ := hφ _ hz
  rw [phase_current (((hcd _ (hs _ hz)).differentiableAt (by decide)).norm ℂ (hn _ hz)) hφd hφeq]
  ring
