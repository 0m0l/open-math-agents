import OMAStatements.S_mo_440715
import Mathlib

namespace OMA.S_mo_440715

open Filter Set MeasureTheory
open scoped Topology Laplacian ComplexConjugate

private lemma differentiableAt_of_contDiffAt_two {v : ℂ → ℂ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) : DifferentiableAt ℝ v z :=
  hv.differentiableAt (by norm_num)

private lemma differentiableAt_fderiv_of_contDiffAt_two {v : ℂ → ℂ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) : DifferentiableAt ℝ (fderiv ℝ v) z :=
  (hv.fderiv_right_succ (n := 1)).differentiableAt (by norm_num)

private lemma current_derivative {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z) (e : ℂ) :
    DifferentiableAt ℝ (fun w => current v w e) z ∧
      ∀ q : ℂ, fderiv ℝ (fun w => current v w e) z q =
        (conj (v z) * fderiv ℝ (fun w => fderiv ℝ v w e) z q +
          conj (fderiv ℝ v z q) * fderiv ℝ v z e).im := by
  have h₁ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
    (differentiableAt_of_contDiffAt_two hv).hasFDerivAt
  have h₂ := (differentiableAt_fderiv_of_contDiffAt_two hv).clm_apply
    (differentiableAt_const e)
  have h := Complex.imCLM.hasFDerivAt.comp z (h₁.mul h₂.hasFDerivAt)
  change HasFDerivAt (fun w => current v w e) _ z at h
  refine ⟨h.differentiableAt, fun q => ?_⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, Complex.imCLM_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, Function.comp_apply]
  rw [mul_comm (fderiv ℝ v z e)]

private lemma current_diagonal_derivative {v : ℂ → ℂ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) (e : ℂ) :
    fderiv ℝ (fun w => current v w e) z e =
      (conj (v z) * fderiv ℝ (fun w => fderiv ℝ v w e) z e).im := by
  rw [(current_derivative hv e).2, Complex.add_im, ← Complex.normSq_eq_conj_mul_self]
  simp

private lemma second_derivative_direction {v : ℂ → ℂ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) (e : ℂ) :
    iteratedFDeriv ℝ 2 v z ![e, e] = fderiv ℝ (fun w => fderiv ℝ v w e) z e := by
  rw [iteratedFDeriv_two_apply,
    ((differentiableAt_fderiv_of_contDiffAt_two hv).hasFDerivAt.clm_apply
      (hasFDerivAt_const e z)).fderiv]
  simp

private lemma divergence_current {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z)
    {a : ℝ} (hcrit : Δ v z + (a : ℂ) * v z = 0) :
    fderiv ℝ (fun w => current v w 1) z 1 +
      fderiv ℝ (fun w => current v w Complex.I) z Complex.I = 0 := by
  rw [current_diagonal_derivative hv, current_diagonal_derivative hv, ← Complex.add_im,
    ← mul_add, ← second_derivative_direction hv, ← second_derivative_direction hv]
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane v) z
  rw [← hlap, eq_neg_of_add_eq_zero_left hcrit]
  rw [mul_neg, ← mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul]
  simp

private lemma complex_coordinates (e : ℂ) :
    e = e.re • (1 : ℂ) + e.im • Complex.I := by
  simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im e).symm

private lemma real_form_coordinates (L : ℂ →L[ℝ] ℝ) (e : ℂ) :
    L e = e.re * L 1 + e.im * L Complex.I := by
  conv_lhs => rw [complex_coordinates e]
  simp only [map_add, map_smul, smul_eq_mul]

private lemma current_coordinates (v : ℂ → ℂ) (z e : ℂ) :
    current v z e = e.re * current v z 1 + e.im * current v z Complex.I := by
  unfold current
  conv_lhs => rw [complex_coordinates e]
  simp only [map_add, map_smul, mul_add, mul_smul_comm, Complex.add_im, Complex.smul_im, smul_eq_mul]

private lemma circle_mem_sphere (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    c + (r : ℂ) * unitNormal θ ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  simp [unitNormal, Complex.norm_exp_ofReal_mul_I]

private lemma hasDerivAt_circle (c : ℂ) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => c + (r : ℂ) * unitNormal t)
      ((r : ℂ) * (unitNormal θ * Complex.I)) θ := by
  have h := (hasDerivAt_id θ).ofReal_comp
  simpa [unitNormal] using ((h.mul_const Complex.I).cexp.const_mul (r : ℂ)).const_add c

private lemma disk_current_flux {G : Set ℂ} (hG : IsOpen G) {v : ℂ → ℂ}
    (hv : ContDiffOn ℝ 2 v G)
    (hdiv : ∀ z ∈ G, fderiv ℝ (fun w => current v w 1) z 1 +
      fderiv ℝ (fun w => current v w Complex.I) z Complex.I = 0)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hdisk : Metric.closedBall c r ⊆ G) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      r * current v (c + (r : ℂ) * unitNormal θ) (unitNormal θ)) = 0 := by
  let A : ℂ → ℝ := fun z => current v z 1
  let B : ℂ → ℝ := fun z => current v z Complex.I
  let ω : ℂ → ℂ →L[ℝ] ℝ := fun z => A z • Complex.imCLM - B z • Complex.reCLM
  let Dω : ℂ → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := fun z =>
    (fderiv ℝ A z).smulRight Complex.imCLM - (fderiv ℝ B z).smulRight Complex.reCLM
  have hA (z) (hz : z ∈ G) : DifferentiableAt ℝ A z :=
    (current_derivative (hv.contDiffAt (hG.mem_nhds hz)) 1).1
  have hB (z) (hz : z ∈ G) : DifferentiableAt ℝ B z :=
    (current_derivative (hv.contDiffAt (hG.mem_nhds hz)) Complex.I).1
  have hω (z) (hz : z ∈ Metric.closedBall c r) :
      HasFDerivWithinAt ω (Dω z) (Metric.closedBall c r) z :=
    (((hA z (hdisk hz)).hasFDerivAt.smul_const Complex.imCLM).sub
      ((hB z (hdisk hz)).hasFDerivAt.smul_const Complex.reCLM)).hasFDerivWithinAt
  have hsym (z) (hz : z ∈ Metric.closedBall c r) (x y : ℂ) : Dω z x y = Dω z y x := by
    simp only [Dω, sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul]
    rw [real_form_coordinates (fderiv ℝ A z) x, real_form_coordinates (fderiv ℝ A z) y,
      real_form_coordinates (fderiv ℝ B z) x, real_form_coordinates (fderiv ℝ B z) y]
    have h : fderiv ℝ A z 1 + fderiv ℝ B z Complex.I = 0 := hdiv z (hdisk hz)
    linear_combination (x.re * y.im - y.re * x.im) * h
  -- The rotated current is a closed one-form on a convex set.
  obtain ⟨P, hP⟩ := Convex.exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
    (convex_closedBall c r) hω
      (fun z hz x _ y _ => hsym z hz x y)
  let γ : ℝ → ℂ := fun θ => c + (r : ℂ) * unitNormal θ
  have hγ (θ) : γ θ ∈ Metric.closedBall c r :=
    Metric.sphere_subset_closedBall (circle_mem_sphere c hr θ)
  have hγG (θ) : γ θ ∈ G := hdisk (hγ θ)
  have hγ' (θ) := hasDerivAt_circle c r θ
  have hf (θ) : HasDerivAt (fun t => P (γ t)) (r * current v (γ θ) (unitNormal θ)) θ := by
    have h := (hP (γ θ) (hγ θ)).comp_hasDerivWithinAt θ (hγ' θ).hasDerivWithinAt
      (show MapsTo γ univ (Metric.closedBall c r) from fun t _ => hγ t)
    have hev : ω (γ θ) ((r : ℂ) * (unitNormal θ * Complex.I)) =
        r * current v (γ θ) (unitNormal θ) := by
      rw [current_coordinates]
      simp only [ω, sub_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_I_re, Complex.mul_I_im]
      dsimp [A, B]
      ring
    rw [hev] at h
    exact hasDerivWithinAt_univ.mp h
  have hn : Continuous unitNormal := by unfold unitNormal; fun_prop
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun θ => (hγ' θ).continuousAt
  have hflux : Continuous fun θ => r * current v (γ θ) (unitNormal θ) := by
    have hAc : Continuous (A ∘ γ) :=
      continuous_iff_continuousAt.mpr fun θ => (hA _ (hγG θ)).continuousAt.comp hγc.continuousAt
    have hBc : Continuous (B ∘ γ) :=
      continuous_iff_continuousAt.mpr fun θ => (hB _ (hγG θ)).continuousAt.comp hγc.continuousAt
    simpa only [Function.comp_apply, A, B, current_coordinates v (γ _) (unitNormal _)] using
      (continuous_const.fun_mul (((Complex.continuous_re.comp hn).fun_mul hAc).fun_add
        ((Complex.continuous_im.comp hn).fun_mul hBc)) :
        Continuous fun θ => r * ((unitNormal θ).re * A (γ θ) + (unitNormal θ).im * B (γ θ)))
  have hγend : γ (2 * Real.pi) = γ 0 := by
    simp [γ, unitNormal, Complex.exp_two_pi_mul_I]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), r * current v (γ θ) (unitNormal θ)) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hf θ)
    (hflux.intervalIntegrable _ _), hγend, sub_self]

private lemma exists_local_phase {v : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℝ v z) (hz : v z ≠ 0) : ∃ φ, IsLocalPhase v z φ := by
  let q : ℂ → ℂ := fun w => v w / v z
  let φ : ℂ → ℝ := fun w => (q w).arg + (v z).arg
  have hqz : q z = 1 := div_self hz
  have hq : DifferentiableAt ℝ q z := by
    simpa only [q, div_eq_mul_inv] using hv.fun_mul (differentiableAt_const (v z)⁻¹)
  have hslit : q z ∈ Complex.slitPlane := hqz.symm ▸ Complex.one_mem_slitPlane
  have hlog := (Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.differentiableAt
  refine ⟨φ, ?_, Eventually.of_forall fun w => ?_⟩
  · simpa only [φ, Function.comp_apply, Complex.imCLM_apply, Complex.log_im] using
      (Complex.imCLM.differentiableAt.comp z (hlog.comp z hq)).add_const (v z).arg
  · have hw : q w * v z = v w := div_mul_cancel₀ (v w) hz
    have hw_norm : ‖v w‖ = ‖q w‖ * ‖v z‖ := by rw [← hw, norm_mul]
    dsimp [φ]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hw_norm, Complex.ofReal_mul]
    calc
      v w = q w * v z := hw.symm
      _ = ((‖q w‖ : ℂ) * Complex.exp (((q w).arg : ℂ) * Complex.I)) *
          ((‖v z‖ : ℂ) * Complex.exp (((v z).arg : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by ring

private lemma current_eq_phase_derivative {v : ℂ → ℂ} {z : ℂ} {ρ φ : ℂ → ℝ}
    (hρ : DifferentiableAt ℝ ρ z) (hφ : DifferentiableAt ℝ φ z)
    (hlocal : v =ᶠ[𝓝 z] fun w => (ρ w : ℂ) * Complex.exp ((φ w : ℂ) * Complex.I))
    (e : ℂ) : current v z e = ρ z ^ 2 * fderiv ℝ φ z e := by
  have hρ' := Complex.ofRealCLM.hasFDerivAt.comp z hρ.hasFDerivAt
  have hφ' := Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  have hv := (hρ'.mul (hφ'.mul_const Complex.I).cexp).congr_of_eventuallyEq hlocal
  let u := Complex.exp ((φ z : ℂ) * Complex.I)
  have hu : conj u * u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp [u, Complex.norm_exp_ofReal_mul_I]
  rw [current, hv.fderiv, hlocal.eq_of_nhds]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    Complex.conjCLE_apply]
  change (conj ((ρ z : ℂ) * u) *
    ((ρ z : ℂ) * (u * (Complex.I * (fderiv ℝ φ z e : ℂ))) +
      u * (fderiv ℝ ρ z e : ℂ))).im = _
  rw [map_mul, Complex.conj_ofReal]
  have h :
      (ρ z : ℂ) * conj u *
        ((ρ z : ℂ) * (u * (Complex.I * (fderiv ℝ φ z e : ℂ))) +
          u * (fderiv ℝ ρ z e : ℂ)) =
      (conj u * u) * ((ρ z : ℂ) ^ 2 * (fderiv ℝ φ z e : ℂ) * Complex.I +
        (ρ z : ℂ) * (fderiv ℝ ρ z e : ℂ)) := by ring
  rw [h, hu, one_mul]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]

end OMA.S_mo_440715

open scoped Laplacian in
theorem OMA.solution : type_of% @OMA.S_mo_440715.main := by
  intro G hG hstar v hv ε hε hcrit c r hr hdisk hboundary
  have hv' (z) (hz : z ∈ G) : ContDiffAt ℝ 2 v z := hv.contDiffAt (hG.mem_nhds hz)
  have hv₁ (z) (hz : z ∈ G) : DifferentiableAt ℝ v z :=
    OMA.S_mo_440715.differentiableAt_of_contDiffAt_two (hv' z hz)
  have hnonzero (z) (hz : z ∈ Metric.sphere c r) : v z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hboundary z hz))
  refine ⟨fun z hz => OMA.S_mo_440715.exists_local_phase
    (hv₁ z (hdisk (Metric.sphere_subset_closedBall hz))) (hnonzero z hz), ?_, ?_⟩
  · exact fun _ _ _ _ hρ hφ hlocal => OMA.S_mo_440715.current_eq_phase_derivative hρ hφ hlocal
  · intro φ hφ
    have hflux := OMA.S_mo_440715.disk_current_flux hG hv
      (fun z hz => OMA.S_mo_440715.divergence_current (hv' z hz) (hcrit z hz)) hr.le hdisk
    refine Eq.trans (intervalIntegral.integral_congr ?_) hflux
    intro θ _
    let z := c + (r : ℂ) * OMA.S_mo_440715.unitNormal θ
    have hz : z ∈ Metric.sphere c r := OMA.S_mo_440715.circle_mem_sphere c hr.le θ
    have h := OMA.S_mo_440715.current_eq_phase_derivative
      ((hv₁ z (hdisk (Metric.sphere_subset_closedBall hz))).norm ℂ (hnonzero z hz))
      (hφ z hz).1 (hφ z hz).2 (OMA.S_mo_440715.unitNormal θ)
    change r * ‖v z‖ ^ 2 * fderiv ℝ (φ z) z (OMA.S_mo_440715.unitNormal θ) =
      r * OMA.S_mo_440715.current v z (OMA.S_mo_440715.unitNormal θ)
    rw [h, mul_assoc]
