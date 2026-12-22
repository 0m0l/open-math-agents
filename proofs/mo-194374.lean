import OMAStatements.S_mo_194374

open scoped Manifold ContDiff
open Function OMA.S_mo_194374

noncomputable section

private theorem rightAction_smooth :
    ContMDiff ((𝓡 1).prod I2) I2 ∞ (fun q : Circle × Torus => rightAction q.1 q.2) := by
  exact contMDiff_snd.fst.prodMk (contMDiff_snd.snd.mul contMDiff_fst)

private theorem compact_principal_data :
    CompactSpace Circle ∧ CompactSpace Torus ∧
    (∀ p : Torus, rightAction 1 p = p) ∧
    (∀ p : Torus, ∀ a b : Circle, rightAction b (rightAction a p) = rightAction (a * b) p) ∧
    (∀ p q : Torus, projection p = projection q → ∃! g, rightAction g p = q) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    simp [rightAction]
  · rintro ⟨x, y⟩ a b
    simp [rightAction, mul_assoc]
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    change x = x' at h
    subst x'
    refine ⟨y⁻¹ * y', ?_, ?_⟩
    · simp [rightAction]
    · intro g hg
      exact mul_left_cancel ((congrArg Prod.snd hg).trans (by simp))

private theorem coordinates_smooth : ContMDiff RModel I2 ∞ coordinates := by
  exact (contMDiff_circleExp.comp (contDiff_fst (n := ∞)).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_snd (n := ∞)).contMDiff)

private theorem coordinates_surjective : Surjective coordinates :=
  Prod.map_surjective.mpr ⟨Circle.exp_surjective, Circle.exp_surjective⟩

private theorem flow_smooth (s : ℝ) : ContMDiff I2 I2 ∞ (flow s) :=
  (contMDiff_fst.mul contMDiff_const).prodMk (contMDiff_snd.mul contMDiff_const)

private theorem flow_translate (s : ℝ) (x : R2) :
    flow s (coordinates x) = coordinates (x + horizontal s) := by
  rcases x with ⟨u, v⟩
  change (Circle.exp u * Circle.exp s, Circle.exp v * Circle.exp (s/2)) =
    (Circle.exp (u+s), Circle.exp (v+s/2))
  rw [Circle.exp_add, Circle.exp_add]

private theorem nontrivial_return :
    projection (flow (2 * Real.pi) (1, 1)) = 1 ∧ flow (2 * Real.pi) (1, 1) ≠ (1, 1) := by
  constructor
  · simp [flow, projection]
  · intro h
    have h₂ := congrArg Prod.snd h
    simp only [flow, one_mul] at h₂
    rw [show (2 * Real.pi) / 2 = Real.pi by ring] at h₂
    exact Circle.exp_pi_ne_one h₂

private def coordinateConnection : R2 → Form1 :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ R2 ℝ 0
    (ContinuousLinearMap.snd ℝ ℝ ℝ - (1/2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)

private def coordinateBeta (x : R2) : Form1 :=
  (2 + Real.sin x.1) • ContinuousAlternatingMap.ofSubsingleton ℝ R2 ℝ 0
    (ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma potential_derivative (x : R2) :
    fderiv ℝ (fun p : R2 => 2 * p.1 - Real.cos p.1) x =
      (2 + Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have h := ((hasDerivAt_id x.1).const_mul 2).sub (Real.hasDerivAt_cos x.1)
  change fderiv ℝ (((fun y : ℝ => 2 * y) - Real.cos) ∘ Prod.fst) x = _
  simpa [sub_neg_eq_add] using (h.comp_hasFDerivAt x hasFDerivAt_fst).fderiv

private lemma beta_exterior_eq (x : R2) : coordinateBeta x =
    extDeriv (fun y : R2 => ContinuousAlternatingMap.constOfIsEmpty ℝ R2 (Fin 0)
      (2 * y.1 - Real.cos y.1)) x := by
  rw [extDeriv_constOfIsEmpty, potential_derivative]
  ext v
  simp [coordinateBeta]

private theorem exterior_beta_zero : extDeriv coordinateBeta = 0 := by
  rw [show coordinateBeta = _ from funext beta_exterior_eq]
  apply extDeriv_extDeriv (r := 2)
  have hp : ContDiff ℝ 2 (Prod.fst : R2 → ℝ) := contDiff_fst
  · exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ R2 ℝ (Fin 0)).contDiff.comp
      ((contDiff_const.mul hp).sub (Real.contDiff_cos.comp hp))
  · simp

private theorem horizontal_chart (x : R2) (u : ℝ) :
    coordinateConnection x (fun _ => horizontal u) = 0 := by
  simp [coordinateConnection, horizontal, div_eq_mul_inv, mul_comm]

private theorem lie_evaluation :
    HasDerivAt (fun s : ℝ => coordinateBeta (horizontal s) (fun _ => horizontal 1)) 1 0 := by
  simpa [coordinateBeta, horizontal] using (Real.hasDerivAt_sin 0).const_add 2

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'

private theorem intoComplex_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ intoComplex :=
  contMDiff_coe_sphere

private lemma exp_ambient_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) ((Circle.exp t : ℂ) * Complex.I) t := by
  have h := ((Real.hasDerivAt_cos t).ofReal_comp).add
    (((Real.hasDerivAt_sin t).ofReal_comp).mul_const Complex.I)
  have hfun : (fun s : ℝ => (Circle.exp s : ℂ)) =
      fun s => (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I := by
    funext s
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hd : ((Circle.exp t : ℂ) * Complex.I) =
      ((-Real.sin t : ℝ) : ℂ) + (Real.cos t : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_neg, Complex.ofReal_cos,
      Complex.ofReal_sin, add_mul, mul_assoc, Complex.I_mul_I]
    ring
  rw [hfun, hd]
  exact h

private theorem angular_on_exp (t u : ℝ) :
    angular (Circle.exp t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t u) = u := by
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) intoComplex (Circle.exp t) :=
    (intoComplex_smooth (Circle.exp t)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    ((contMDiff_circleExp (m := ∞)) t).mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (intoComplex ∘ Circle.exp) t u =
      (mvfderiv (𝓡 1) intoComplex (Circle.exp t)) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) u) :=
    mfderiv_comp_apply t hc he u
  have hder : HasDerivAt (intoComplex ∘ Circle.exp) ((Circle.exp t : ℂ) * Complex.I) t :=
    exp_ambient_derivative t
  rw [mfderiv_eq_fderiv, hder.hasFDerivAt.fderiv] at hd
  change (star (Circle.exp t : ℂ) *
    (mvfderiv (𝓡 1) intoComplex (Circle.exp t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t u))).im = u
  rw [← hd]
  change (star (Circle.exp t : ℂ) * ((u : ℂ) * ((Circle.exp t : ℂ) * Complex.I))).im = u
  rw [show star (Circle.exp t : ℂ) * ((u : ℂ) * ((Circle.exp t : ℂ) * Complex.I)) =
    (u : ℂ) * (star (Circle.exp t : ℂ) * (Circle.exp t : ℂ)) * Complex.I by ring]
  simp
  rw [show Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 by
    nlinarith [Real.sin_sq_add_cos_sq t], mul_one]

private def circleDerivative (t : ℝ) : ℝ →L[ℝ] TangentSpace (𝓡 1) (Circle.exp t) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t

private theorem coordinates_derivative (x : R2) :
    mfderiv RModel I2 coordinates x = (circleDerivative x.1).prodMap (circleDerivative x.2) := by
  have hexp (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    ((contMDiff_circleExp (m := ∞)) t).mdifferentiableAt (by simp)
  rw [show RModel = (𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)) from modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]
  exact ((hexp x.1).hasMFDerivAt.prodMap (hexp x.2).hasMFDerivAt).mfderiv

private theorem angularPullback_apply (form : (p : Torus) → TorusForm p) (x : R2)
    (v : Fin 1 → R2) : angularPullback form x v =
      form (coordinates x) (fun i => (circleDerivative x.1 (v i).1, circleDerivative x.2 (v i).2)) :=
  congrArg (fun d : TangentSpace RModel x →L[ℝ] TangentSpace I2 (coordinates x) =>
    form (coordinates x) (fun i => d (v i))) (coordinates_derivative x)

private theorem pullback_connection : angularPullback connection = coordinateConnection := by
  funext x
  ext v
  rw [angularPullback_apply]
  change angular (Circle.exp x.2) (circleDerivative x.2 (v 0).2) -
    (1/2 : ℝ) * angular (Circle.exp x.1) (circleDerivative x.1 (v 0).1) =
      (v 0).2 - (1/2 : ℝ) * (v 0).1
  exact congrArg₂ (fun a b : ℝ => a - (1/2 : ℝ) * b)
    (angular_on_exp x.2 (v 0).2) (angular_on_exp x.1 (v 0).1)

private theorem pullback_beta : angularPullback beta = coordinateBeta := by
  funext x
  ext v
  rw [angularPullback_apply]
  change (2 + (intoComplex (Circle.exp x.1)).im) *
    angular (Circle.exp x.1) (circleDerivative x.1 (v 0).1) =
      (2 + Real.sin x.1) * (v 0).1
  have h : (intoComplex (Circle.exp x.1)).im = Real.sin x.1 := by
    change ((Circle.exp x.1 : ℂ)).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [h]
  exact congrArg (fun a : ℝ => (2 + Real.sin x.1) * a) (angular_on_exp x.1 (v 0).1)

private theorem pullback_of_translation (F : Torus → Torus) (k : R2)
    (hF : ∀ x, F (coordinates x) = coordinates (x + k))
    (form : (p : Torus) → TorusForm p) (x : R2) :
    (form (F (coordinates x))).compContinuousLinearMap
      (mfderiv RModel I2 (F ∘ coordinates) x) = angularPullback form (x + k) := by
  let translation (y : R2) := y + k
  have hmap : F ∘ coordinates = coordinates ∘ translation := funext hF
  have ht : HasFDerivAt translation (ContinuousLinearMap.id ℝ R2) x :=
    (hasFDerivAt_id x).add_const _
  unfold angularPullback
  rw [hF, hmap, mfderiv_comp x
    ((coordinates_smooth (translation x)).mdifferentiableAt (by simp))
    ht.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, ht.fderiv]
  rfl

private theorem flowedPullback_translate (s : ℝ) (form : (p : Torus) → TorusForm p) (x : R2) :
    flowedPullback s form x = angularPullback form (x + horizontal s) := by
  exact pullback_of_translation (flow s) (horizontal s) (flow_translate s) form x

private theorem right_invariant_connection (g : Circle) (x : R2) :
    (connection (rightAction g (coordinates x))).compContinuousLinearMap
        (mfderiv RModel I2 (rightAction g ∘ coordinates) x) = angularPullback connection x := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective g
  have h (y : R2) : rightAction (Circle.exp s) (coordinates y) = coordinates (y + (0, s)) := by
    change _ = (Circle.exp (y.1 + 0), Circle.exp (y.2 + s))
    simp [rightAction, coordinates, Circle.exp_add]
  rw [pullback_of_translation (rightAction (Circle.exp s)) (0, s) h, pullback_connection]
  rfl

private theorem vertical_normalization (x : R2) (u : ℝ) :
    angularPullback connection x (fun _ => (0, u)) = u := by
  simp [pullback_connection, coordinateConnection]

private theorem curvature_zero : extDeriv (angularPullback connection) = 0 := by
  rw [pullback_connection]
  funext x
  change extDeriv (Function.const R2 (coordinateConnection 0)) x = 0
  ext v
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private theorem lie_derivative_nonzero :
    HasDerivAt (fun s : ℝ => flowedPullback s beta 0 (fun _ => horizontal 1)) 1 0 := by
  simpa only [flowedPullback_translate, zero_add, pullback_beta] using lie_evaluation

private theorem beta_basic (p : Torus) : beta p =
    (baseBeta (projection p)).compContinuousLinearMap (mfderiv I2 (𝓡 1) projection p) := by
  have hd : mfderiv I2 (𝓡 1) projection p =
      ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 1) p.1) (TangentSpace (𝓡 1) p.2) :=
    mfderiv_fst
  ext v
  exact (congrArg (fun d : TangentSpace I2 p →L[ℝ] TangentSpace (𝓡 1) (projection p) =>
    baseBeta (projection p) (fun i => d (v i))) hd).symm

private theorem circle_adjoint_trivial (g z : Circle) : g * z * g⁻¹ = z := by
  rw [mul_comm g z, mul_assoc, mul_inv_cancel, mul_one]

private theorem localAngle_right (t : ℝ) (z : Circle) : Circle.exp (localAngle t z) = z := by
  rw [localAngle, Circle.exp_add]
  have h : Circle.exp (intoComplex ((Circle.exp t)⁻¹ * z)).arg = (Circle.exp t)⁻¹ * z :=
    Circle.exp_arg ((Circle.exp t)⁻¹ * z)
  rw [h, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem localAngle_left (t : ℝ) : localAngle t ∘ Circle.exp =ᶠ[nhds t] id := by
  filter_upwards [Metric.ball_mem_nhds t Real.pi_pos] with s hs
  have hs' : |s - t| < Real.pi := by simpa [Real.dist_eq] using hs
  have hh : (Circle.exp t)⁻¹ * Circle.exp s = Circle.exp (s - t) := by
    rw [show s - t = -t + s by ring, Circle.exp_add, Circle.exp_neg]
  change t + (intoComplex ((Circle.exp t)⁻¹ * Circle.exp s)).arg = s
  have ha : (intoComplex (Circle.exp (s - t))).arg = s - t :=
    Circle.arg_exp (neg_lt_of_abs_lt hs') (lt_of_abs_lt hs').le
  rw [hh, ha]
  ring

private theorem localAngle_smooth (t : ℝ) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (localAngle t) (Circle.exp t) := by
  let rot (z : Circle) := (Circle.exp t)⁻¹ * z
  have hr : ContMDiff (𝓡 1) (𝓡 1) ∞ rot := contMDiff_const.mul contMDiff_id
  have hbase : intoComplex (rot (Circle.exp t)) = 1 := by simp [rot, intoComplex]
  have hl : ContDiffAt ℝ ∞ Complex.log (1 : ℂ) :=
    (Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane).restrict_scalars ℝ
  have ha : ContDiffAt ℝ ∞ (Complex.imCLM ∘ Complex.log) (1 : ℂ) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ hl
  have hc := (intoComplex_smooth.comp hr) (Circle.exp t)
  have harg : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle => (intoComplex (rot z)).arg) (Circle.exp t) := by
    rw [← hbase] at ha
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
      ha.contMDiffAt.comp (Circle.exp t) hc
  exact contMDiffAt_const.add harg

private theorem angleCoordinates_right (x : R2) (p : Torus) :
    coordinates (angleCoordinates x p) = p :=
  Prod.ext (localAngle_right x.1 p.1) (localAngle_right x.2 p.2)

private theorem angleCoordinates_left (x : R2) :
    angleCoordinates x ∘ coordinates =ᶠ[nhds x] id := by
  filter_upwards [(localAngle_left x.1).comp_tendsto continuous_fst.continuousAt,
    (localAngle_left x.2).comp_tendsto continuous_snd.continuousAt] with y h₁ h₂
  exact Prod.ext h₁ h₂

private theorem angleCoordinates_smooth (x : R2) :
    ContMDiffAt I2 RModel ∞ (angleCoordinates x) (coordinates x) := by
  rw [show RModel = (𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)) from modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]
  exact ((localAngle_smooth x.1).comp (coordinates x) contMDiffAt_fst).prodMk
    ((localAngle_smooth x.2).comp (coordinates x) contMDiffAt_snd)

private theorem vertical_orbit (x : R2) (u : ℝ) :
    (connection (coordinates x)) (fun _ =>
      mfderiv 𝓘(ℝ, ℝ) I2 (fun s : ℝ => rightAction (Circle.exp (s * u)) (coordinates x)) 0 1) = u := by
  let line (s : ℝ) : R2 := (x.1, x.2 + s * u)
  have hline : HasFDerivAt line
      (((0 : ℝ →L[ℝ] ℝ)).prod (u • ContinuousLinearMap.id ℝ ℝ)) 0 := by
    apply (hasFDerivAt_const x.1 0).prodMk
    exact (((hasDerivAt_id 0).mul_const u).const_add x.2).hasFDerivAt.congr_fderiv (by
      ext
      simp [mul_comm])
  have hzero : line 0 = x := by simp [line]
  have horbit : (fun s : ℝ => rightAction (Circle.exp (s * u)) (coordinates x)) =
      coordinates ∘ line := by
    funext s
    simp [coordinates, rightAction, line, Circle.exp_add]
  rw [horbit, mfderiv_comp 0 ((coordinates_smooth _).mdifferentiableAt (by simp))
    hline.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hline.fderiv, hzero]
  have hv : (((0 : ℝ →L[ℝ] ℝ)).prod (u • ContinuousLinearMap.id ℝ ℝ)) 1 = (0, u) := by
    simp
  exact (congrArg (fun v : R2 => (connection (coordinates x))
    (fun _ => (mfderiv RModel I2 coordinates x) v)) hv).trans (vertical_normalization x u)

private theorem horizontalProjection_apply (v : R2) : horizontalProjection v = horizontal v.1 := by
  apply Prod.ext
  · rfl
  · change (1/2 : ℝ) * v.1 = v.1 / 2
    ring

private theorem horizontalProjection_spec (x v : R2) : horizontalProjection v = horizontal v.1 ∧
    v - horizontalProjection v = (0, angularPullback connection x (fun _ => v)) := by
  refine ⟨horizontalProjection_apply v, ?_⟩
  rw [horizontalProjection_apply, pullback_connection]
  apply Prod.ext
  · exact sub_self v.1
  · change v.2 - v.1 / 2 = v.2 - (1/2 : ℝ) * v.1
    ring

private theorem covariantExterior_beta_zero : covariantExterior beta = 0 := by
  funext x
  unfold covariantExterior
  rw [pullback_beta]
  have h := congrFun exterior_beta_zero x
  change extDeriv coordinateBeta x = 0 at h
  rw [h]
  ext v
  rfl

private theorem connection_smooth : ContDiff ℝ ∞ (angularPullback connection) := by
  rw [pullback_connection]
  exact contDiff_const

private theorem beta_smooth : ContDiff ℝ ∞ (angularPullback beta) := by
  rw [pullback_beta]
  have h : ContDiff ℝ ∞ (fun x : R2 => 2 + Real.sin x.1) :=
    contDiff_const.add (Real.contDiff_sin.comp contDiff_fst)
  exact h.smul contDiff_const

theorem OMA.solution : type_of% @OMA.S_mo_194374.main := by
  refine ⟨compact_principal_data, rightAction_smooth, coordinates_surjective, coordinates_smooth,
    ?_, circle_adjoint_trivial, vertical_orbit, right_invariant_connection, connection_smooth,
    curvature_zero, flow_smooth, flow_translate, ?_, horizontalProjection_spec, nontrivial_return,
    beta_basic, beta_smooth, ?_, covariantExterior_beta_zero, lie_derivative_nonzero⟩
  · intro x
    exact ⟨angleCoordinates_smooth x, angleCoordinates_left x, angleCoordinates_right x⟩
  · intro x u
    rw [pullback_connection]
    exact horizontal_chart x u
  · rw [pullback_beta]
    exact exterior_beta_zero

end
