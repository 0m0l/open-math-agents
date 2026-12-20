import OMAStatements.S_mo_108963

open Filter Set
open scoped ContDiff Topology

namespace OMA.S_mo_108963

private def oriented (p v : Point) : ℝ := p.1 * v.2 - p.2 * v.1

private def form (p v : Point) : ℝ := radiusSq p * dot p v - (radiusSq p - 1) ^ 2 * oriented p v

private noncomputable def baseVel (x : ℝ) : Point := (-Real.sin x, Real.cos x)

private theorem radiusSq_pos {p v : Point} (h : 0 < oriented p v) : 0 < radiusSq p := by
  unfold radiusSq
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := by
      intro hy
      simp [oriented, hx, hy] at h
    simpa [hx] using sq_pos_of_ne_zero hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

private theorem hasDerivAt_radiusSq {f : ℝ → Point} {f' : Point} {x : ℝ}
    (hx : HasDerivAt f f' x) :
    HasDerivAt (fun t => radiusSq (f t)) (2 * dot (f x) f') x := by
  have h₁ : HasDerivAt (fun t => (f t).1) f'.1 x := by
    simpa using hx.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun t => (f t).2) f'.2 x := by
    simpa using hx.hasFDerivAt.snd.hasDerivAt
  change HasDerivAt (fun t => (f t).1 ^ 2 + (f t).2 ^ 2) _ _
  apply ((h₁.pow 2).add (h₂.pow 2)).congr_deriv
  unfold dot
  simp
  ring

private theorem noVariation
    (F V : Point → Point)
    (baseAt : ∀ x, F (0, x) = base x)
    (continuousF : ∀ x, ContinuousAt F (0, x))
    (continuousV : ∀ x, ContinuousAt V (0, x))
    (along : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x,
      HasDerivAt (fun y => F (t, y)) (V (t, x)) x ∧ form (F (t, x)) (V (t, x)) = 0)
    (periodic : ∀ᶠ t in 𝓝 (0 : ℝ), Function.Periodic (fun x => F (t, x)) (2 * Real.pi))
    (velocity : HasDerivAt (fun t => F (t, Real.pi)) (base Real.pi) 0) : False := by
  have baseV (x : ℝ) : V (0, x) = baseVel x := by
    have hx := (along.self_of_nhds x).1
    simp_rw [baseAt] at hx
    exact hx.unique ((Real.hasDerivAt_cos x).prodMk (Real.hasDerivAt_sin x))
  have orientationNear : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ x ∈ Icc 0 (2 * Real.pi), 0 < oriented (F (t, x)) (V (t, x)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    have atBase : oriented (F (0, x)) (V (0, x)) = 1 := by
      rw [baseAt, baseV]
      unfold oriented base baseVel
      dsimp
      nlinarith [Real.cos_sq_add_sin_sq x]
    have hc : ContinuousAt (fun z => oriented (F z) (V z)) (0, x) :=
      ((continuousF x).fst.mul (continuousV x).snd).sub
        ((continuousF x).snd.mul (continuousV x).fst)
    apply hc.eventually
    change ∀ᶠ y in 𝓝 (oriented (F (0, x)) (V (0, x))), 0 < y
    rw [atBase]
    exact Ioi_mem_nhds zero_lt_one
  have hlocal : (fun t => radiusSq (F (t, Real.pi))) =ᶠ[𝓝 (0 : ℝ)] fun _ => 1 := by
    filter_upwards [along, periodic, orientationNear] with t ha hp ho
    let r := fun x => radiusSq (F (t, x))
    have hr (x : ℝ) : HasDerivAt r (2 * dot (F (t, x)) (V (t, x))) x := by
      exact hasDerivAt_radiusSq (ha x).1
    have hm : MonotoneOn r (Icc 0 (2 * Real.pi)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hr x).continuousAt.continuousWithinAt)
        (fun x _ => (hr x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hox := ho x (interior_subset hx)
      have ht := (ha x).2
      unfold form at ht
      have hprod : 0 ≤ radiusSq (F (t, x)) * dot (F (t, x)) (V (t, x)) := by
        rw [sub_eq_zero.mp ht]
        positivity
      have hrad := nonneg_of_mul_nonneg_right hprod (radiusSq_pos hox)
      rw [(hr x).deriv]
      positivity
    have hconst (x : ℝ) (hx : x ∈ Icc 0 (2 * Real.pi)) : r x = r 0 := by
      have hT : 0 ≤ 2 * Real.pi := by positivity
      have hend : r (2 * Real.pi) = r 0 := by
        simpa [r] using congrArg radiusSq (hp 0)
      exact le_antisymm
        ((hm hx ⟨hT, le_rfl⟩ hx.2).trans_eq hend)
        (hm ⟨le_rfl, hT⟩ hx hx.1)
    have hpi : Real.pi ∈ Ioo 0 (2 * Real.pi) :=
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    have hd : HasDerivAt r 0 Real.pi :=
      (hasDerivAt_const Real.pi (r 0)).congr_of_eventuallyEq <| by
        filter_upwards [Ioo_mem_nhds hpi.1 hpi.2] with x hx
        exact hconst x ⟨hx.1.le, hx.2.le⟩
    have hrad : dot (F (t, Real.pi)) (V (t, Real.pi)) = 0 := by
      linarith [(hr Real.pi).unique hd]
    have hq := (ha Real.pi).2
    have hpos := ho Real.pi ⟨hpi.1.le, hpi.2.le⟩
    simp [form, hrad, hpos.ne'] at hq
    linarith
  have hd : HasDerivAt (fun t => radiusSq (F (t, Real.pi))) 2 0 := by
    have h := hasDerivAt_radiusSq velocity
    simpa [dot, baseAt, base] using h
  have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hlocal
  linarith [hd.unique h0]

private theorem noC1Variation (U : Set ℝ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (F : Point → Point)
    (smooth : ContDiffOn ℝ 1 F (U ×ˢ (univ : Set ℝ)))
    (baseAt : ∀ x, F (0, x) = base x)
    (along : ∀ t ∈ U, ∀ x, form (F (t, x)) (fderiv ℝ F (t, x) (0, 1)) = 0)
    (periodic : ∀ t ∈ U, Function.Periodic (fun x => F (t, x)) (2 * Real.pi))
    (velocity : HasDerivAt (fun t => F (t, Real.pi)) (base Real.pi) 0) : False := by
  have hopen := hU.prod (@isOpen_univ ℝ _)
  have hmem (x : ℝ) : (0, x) ∈ U ×ˢ (univ : Set ℝ) := ⟨h0, mem_univ _⟩
  apply noVariation F (fun p => fderiv ℝ F p (0, 1)) baseAt
  · intro x
    exact (smooth.continuousOn (0, x) (hmem x)).continuousAt (hopen.mem_nhds (hmem x))
  · intro x
    have h := smooth.continuousOn_fderiv_of_isOpen hopen le_rfl (0, x) (hmem x)
    exact (h.continuousAt (hopen.mem_nhds (hmem x))).clm_apply continuousAt_const
  · filter_upwards [hU.mem_nhds h0] with t ht
    intro x
    have hm : (t, x) ∈ U ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
    have hf := ((smooth.contDiffAt (hopen.mem_nhds hm)).differentiableAt one_ne_zero).hasFDerivAt
    have he : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ⟨hf.comp_hasDerivAt x he, along t ht x⟩
  · exact Filter.Eventually.mono (p := fun t => t ∈ U) (hU.mem_nhds h0) periodic
  · exact velocity

private noncomputable def scaleCircle (t x : ℝ) : Point :=
  ((1+t) * Real.cos x, (1+t) * Real.sin x)

private theorem hasDerivAt_scaleCircle_time (x : ℝ) :
    HasDerivAt (fun t => scaleCircle t x) (base x) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).const_add 1
  simpa [scaleCircle, base] using
    (h.mul_const (Real.cos x)).prodMk (h.mul_const (Real.sin x))

private theorem annihilators_have_zero_first_variation (b : Point → Point) (x : ℝ)
    (hb : DifferentiableAt ℝ b (base x))
    (hAnn : ∀ p : Point, 0 < radiusSq p → dot (b p) (field p) = 0) :
    HasDerivAt (fun t => dot (b (scaleCircle t x)) (rotate (scaleCircle t x))) 0 0 := by
  let s := fun (t : ℝ) => (1+t)^2
  let P := fun t => (s t - 1)^2
  let A := fun t => dot (b (scaleCircle t x)) (scaleCircle t x)
  let B := fun t => dot (b (scaleCircle t x)) (rotate (scaleCircle t x))
  change HasDerivAt B 0 0
  have hR (t : ℝ) : radiusSq (scaleCircle t x) = s t := by
    unfold radiusSq scaleCircle s
    dsimp
    calc
      _ = (1+t)^2 * (Real.cos x ^ 2 + Real.sin x ^ 2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsq : HasDerivAt s 2 0 := by
    simpa [s] using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
  have hP : HasDerivAt P 0 0 := by
    simpa [P, s] using (hsq.sub_const 1).fun_pow 2
  have hd := (hasDerivAt_scaleCircle_time x).differentiableAt
  have hbx : DifferentiableAt ℝ b (scaleCircle 0 x) := by
    simpa [scaleCircle, base] using hb
  have hb' : DifferentiableAt ℝ (fun t => b (scaleCircle t x)) 0 := hbx.comp 0 hd
  have hA : DifferentiableAt ℝ A 0 :=
    (hb'.fst.mul hd.fst).add (hb'.snd.mul hd.snd)
  have hAs : DifferentiableAt ℝ (fun t => -(A t / s t)) 0 :=
    (hA.div hsq.differentiableAt (by norm_num [s])).neg
  have hv : HasDerivAt (fun t => P t * -(A t / s t)) 0 0 := by
    have h := hP.mul hAs.hasDerivAt
    change HasDerivAt (fun t => P t * -(A t / s t)) _ 0 at h
    simpa [P, s] using h
  apply hv.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with t ht
  have hs : 0 < s t := by unfold s; exact sq_pos_of_pos (by linarith [ht.1])
  have hr := hAnn (scaleCircle t x) (hR t ▸ hs)
  have he : s t * B t + P t * A t = 0 := by
    have hfield (p : Point) : dot (b p) (field p) =
        radiusSq p * dot (b p) (rotate p) + (radiusSq p - 1)^2 * dot (b p) p := by
      unfold field dot rotate
      dsimp
      ring
    rwa [hfield, hR] at hr
  field_simp [hs.ne']
  linarith

private theorem radiusSq_base (x : ℝ) : radiusSq (base x) = 1 :=
  Real.cos_sq_add_sin_sq x

private theorem base_mem (x : ℝ) : base x ∈ punctured := by
  change 0 < radiusSq (base x)
  rw [radiusSq_base]
  exact zero_lt_one

private theorem base_periodic : Function.Periodic base period := by
  intro x
  simp [base, period, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem base_smooth : ContDiff ℝ ∞ base := by
  unfold base
  fun_prop

private theorem deriv_base (x : ℝ) : deriv base x = rotate (base x) :=
  ((Real.hasDerivAt_cos x).prodMk (Real.hasDerivAt_sin x)).deriv

private theorem isOpen_punctured : IsOpen punctured := by
  have hc : Continuous radiusSq := by
    unfold radiusSq
    fun_prop
  exact isOpen_lt continuous_const hc

private theorem form_eq_zero_of_span {p v : Point}
    (hv : ∃ a : ℝ, v = a • field p) : form p v = 0 := by
  obtain ⟨a, rfl⟩ := hv
  change form p (a * (field p).1, a * (field p).2) = 0
  unfold form field dot oriented radiusSq
  dsimp
  ring

private theorem base_passesTest : PassesTest base := by
  intro b hb x
  rw [deriv_base]
  have hd : DifferentiableAt ℝ b (base x) :=
    (hb.1.contDiffAt (isOpen_punctured.mem_nhds (base_mem x))).differentiableAt (by simp)
  have hzero := annihilators_have_zero_first_variation b x hd hb.2
  have hscale := hasDerivAt_scaleCircle_time x
  have hscale0 : scaleCircle 0 x = base x := by simp [scaleCircle, base]
  have hcomp : HasDerivAt (fun t => b (scaleCircle t x))
      (fderiv ℝ b (base x) (base x)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hscale hscale0.symm
  have hrotate : HasDerivAt (fun t => rotate (scaleCircle t x)) (rotate (base x)) 0 := by
    simpa only [rotate, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.neg_apply] using
      hscale.hasFDerivAt.snd.hasDerivAt.neg.prodMk hscale.hasFDerivAt.fst.hasDerivAt
  have hfirst :=
    (hcomp.hasFDerivAt.fst.hasDerivAt.mul hrotate.hasFDerivAt.fst.hasDerivAt).add
      (hcomp.hasFDerivAt.snd.hasDerivAt.mul hrotate.hasFDerivAt.snd.hasDerivAt)
  apply (hfirst.congr_deriv ?_).unique hzero
  simp only [hscale0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  unfold dot
  ring

theorem radial_not_deformation_velocity : ¬ IsDeformationVelocity base := by
  rintro ⟨U, F, hU, h0, hsmooth, hbase, hperiodic, htangent, hvelocity⟩
  apply noC1Variation U hU h0 F (hsmooth.of_le (by simp)) hbase
  · intro t ht x
    exact form_eq_zero_of_span (htangent t ht x).2
  · exact hperiodic
  · exact hvelocity Real.pi

theorem radial_counterexample : ContDiff ℝ ∞ base ∧ Function.Periodic base period ∧
    PassesTest base ∧ ¬ IsDeformationVelocity base :=
  ⟨base_smooth, base_periodic, base_passesTest, radial_not_deformation_velocity⟩

end OMA.S_mo_108963

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108963.main) := by
  intro h
  obtain ⟨hsmooth, hperiodic, htest, hnot⟩ := OMA.S_mo_108963.radial_counterexample
  exact hnot (h OMA.S_mo_108963.base hsmooth hperiodic htest)
