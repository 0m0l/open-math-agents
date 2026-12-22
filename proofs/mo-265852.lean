import OMAStatements.S_mo_265852

open OMA.S_mo_265852
open Set MeasureTheory
open scoped Interval ContDiff Convolution

namespace OMA.P_mo_265852

abbrev Smooth (f : Coeff) : Prop := ContDiff ℝ ∞ f

private lemma smooth_dx {f : Coeff} (hf : Smooth f) : Smooth (dx f) :=
  (hf.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

private lemma smooth_dy {f : Coeff} (hf : Smooth f) : Smooth (dy f) :=
  (hf.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

private lemma smooth_A {f : Coeff} (hf : Smooth f) : Smooth (A f) :=
  (smooth_dx (smooth_dx hf)).sub (smooth_dy (smooth_dy hf))

private lemma smooth_B {f : Coeff} (hf : Smooth f) : Smooth (B f) :=
  smooth_dx (smooth_dy hf)

private lemma dx_sub {f g : Coeff} (hf : Smooth f) (hg : Smooth g) :
    dx (f - g) = dx f - dx g := by
  funext p
  unfold dx
  rw [fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private lemma dy_sub {f g : Coeff} (hf : Smooth f) (hg : Smooth g) :
    dy (f - g) = dy f - dy g := by
  funext p
  unfold dy
  rw [fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private lemma A_sub {f g : Coeff} (hf : Smooth f) (hg : Smooth g) :
    A (f - g) = A f - A g := by
  unfold A
  rw [dx_sub hf hg, dy_sub hf hg, dx_sub (smooth_dx hf) (smooth_dx hg),
    dy_sub (smooth_dy hf) (smooth_dy hg)]
  abel

private lemma B_sub {f g : Coeff} (hf : Smooth f) (hg : Smooth g) :
    B (f - g) = B f - B g := by
  unfold B
  rw [dy_sub hf hg, dx_sub (smooth_dy hf) (smooth_dy hg)]

private lemma xy_comm {f : Coeff} (hf : Smooth f) : dx (dy f) = dy (dx f) := by
  funext p
  have h : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) p
  have h₂ : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have he (v : Plane) : fderiv ℝ (fun q => fderiv ℝ f q v) p =
      (fderiv ℝ (fderiv ℝ f) p).flip v := by
    have hv : DifferentiableAt ℝ (fun _ : Plane => v) p := differentiableAt_const v
    rw [fderiv_clm_apply h hv]
    simp
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [he (0, 1), he (1, 0)]
  exact (hf.contDiffAt (x := p)).isSymmSndFDerivAt h₂ (1, 0) (0, 1)

private lemma AB_comm {f : Coeff} (hf : Smooth f) : A (B f) = B (A f) := by
  unfold A B
  rw [dy_sub (smooth_dx (smooth_dx hf)) (smooth_dy (smooth_dy hf)),
    dx_sub (smooth_dy (smooth_dx (smooth_dx hf))) (smooth_dy (smooth_dy (smooth_dy hf)))]
  have hx : dx (dx (dx (dy f))) = dx (dy (dx (dx f))) := by
    rw [xy_comm hf, xy_comm (smooth_dx hf)]
  have hy : dy (dy (dx (dy f))) = dx (dy (dy (dy f))) := by
    rw [xy_comm (smooth_dy (smooth_dy hf)), xy_comm (smooth_dy hf)]
  rw [hx, hy]

private lemma slice_x {f : Coeff} (hf : Smooth f) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => f (t, y)) (dx f (x, y)) x := by
  exact (hf.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private lemma slice_y {f : Coeff} (hf : Smooth f) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => f (x, t)) (dy f (x, y)) y := by
  exact (hf.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private lemma smooth_of_fst {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    Smooth (fun p => f p.1) := hf.comp contDiff_fst

private lemma smooth_of_snd {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    Smooth (fun p => f p.2) := hf.comp contDiff_snd

private lemma fst_slice_smooth {f : Coeff} (hf : Smooth f) (y : ℝ) :
    ContDiff ℝ ∞ (fun x => f (x, y)) := hf.comp (contDiff_id.prodMk contDiff_const)

private lemma snd_slice_smooth {f : Coeff} (hf : Smooth f) (x : ℝ) :
    ContDiff ℝ ∞ (fun y => f (x, y)) := hf.comp (contDiff_const.prodMk contDiff_id)

private lemma dx_fst {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    dx (fun p => f p.1) = fun p => deriv f p.1 := by
  funext p
  exact (slice_x (smooth_of_fst hf) p.1 p.2).deriv.symm

private lemma dy_snd {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    dy (fun p => f p.2) = fun p => deriv f p.2 := by
  funext p
  exact (slice_y (smooth_of_snd hf) p.1 p.2).deriv.symm

private lemma dy_fst {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    dy (fun p => f p.1) = 0 := by
  funext p
  rw [← (slice_y (smooth_of_fst hf) p.1 p.2).deriv]
  simp

private lemma dx_snd {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    dx (fun p => f p.2) = 0 := by
  funext p
  rw [← (slice_x (smooth_of_snd hf) p.1 p.2).deriv]
  simp

private lemma dx_zero : dx (0 : Coeff) = 0 := dx_snd (f := 0) contDiff_const

private lemma dy_zero : dy (0 : Coeff) = 0 := dy_fst (f := 0) contDiff_const

private lemma deriv_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2

private lemma A_fst {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    A (fun p => f p.1) = fun p => deriv (deriv f) p.1 := by
  unfold A
  rw [dx_fst hf, dx_fst (deriv_smooth hf), dy_fst hf, dy_zero, sub_zero]

private lemma A_snd {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    A (fun p => f p.2) = -(fun p => deriv (deriv f) p.2) := by
  unfold A
  rw [dx_snd hf, dx_zero, dy_snd hf, dy_snd (deriv_smooth hf), zero_sub]

private lemma B_fst {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    B (fun p => f p.1) = 0 := by
  simp only [B, dy_fst hf, dx_zero]

private lemma B_snd {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    B (fun p => f p.2) = 0 := by
  simp only [B, dy_snd hf, dx_snd (deriv_smooth hf)]

-- Express integration over the fixed interval as a smooth convolution at zero.
private lemma smooth_unit_integral {F : Plane × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p => ∫ t in (0 : ℝ)..1, F (p,t)) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let box := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  let g (p : Plane) (t : ℝ) := bump t • F (p, -t)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    (bump.contDiff.comp contDiff_snd).smul
      (hF.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have hk : ∀ p t, p ∈ (univ : Set Plane) → t ∉ Metric.closedBall (0 : ℝ) 3 →
      g p t = 0 := by
    intro p t _ ht
    have hb : bump t = 0 := image_eq_zero_of_notMem_tsupport (by rwa [bump.tsupport_eq])
    simp [g, hb]
  have hbox : Integrable box volume :=
    (integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := Ioc (0 : ℝ) 1)
      (by simp)).integrable_indicator measurableSet_Ioc
  have hc := contDiffOn_convolution_right_with_param_comp
    (μ := volume) (f := box) (g := g)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    (v := fun _ : Plane => (0 : ℝ)) contDiffOn_const isOpen_univ
    (isCompact_closedBall (0 : ℝ) 3) hk hbox.locallyIntegrable hg.contDiffOn
  rw [← contDiffOn_univ]
  refine hc.congr ?_
  intro p _
  rw [convolution_lsmul, intervalIntegral.integral_of_le (by norm_num)]
  have hi : (fun t : ℝ => box t • g p (0 - t)) =
      (Ioc (0 : ℝ) 1).indicator (fun t => g p (-t)) := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [box, ht]
  rw [hi, integral_indicator measurableSet_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hb : bump (-t) = 1 := by
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_neg, Real.norm_eq_abs, abs_of_pos ht.1]
    change t ≤ 2
    linarith [ht.2]
  simp [g, hb]

private noncomputable def primX (f : Coeff) : Coeff :=
  fun p => ∫ t in (0 : ℝ)..p.1, f (t,p.2)

private noncomputable def primY (f : Coeff) : Coeff :=
  fun p => ∫ t in (0 : ℝ)..p.2, f (p.1,t)

private lemma smooth_primX {f : Coeff} (hf : Smooth f) : Smooth (primX f) := by
  change ContDiff ℝ ∞ (primX f)
  have hs := smooth_unit_integral (F := fun q => f (q.2 * q.1.1,q.1.2))
    (hf.comp ((contDiff_snd.mul (contDiff_fst.fst)).prodMk contDiff_fst.snd))
  rw [← contDiffOn_univ]
  refine (contDiff_fst.smul hs).contDiffOn.congr ?_
  intro p _
  simpa [primX] using
    (intervalIntegral.smul_integral_comp_mul_right (fun t : ℝ => f (t,p.2))
      (a := 0) (b := 1) p.1).symm

private lemma smooth_primY {f : Coeff} (hf : Smooth f) : Smooth (primY f) := by
  change ContDiff ℝ ∞ (primY f)
  have hs := smooth_unit_integral (F := fun q => f (q.1.1,q.2 * q.1.2))
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)))
  rw [← contDiffOn_univ]
  refine (contDiff_snd.smul hs).contDiffOn.congr ?_
  intro p _
  simpa [primY] using
    (intervalIntegral.smul_integral_comp_mul_right (fun t : ℝ => f (p.1,t))
      (a := 0) (b := 1) p.2).symm

private lemma hasDeriv_prim {f : ℝ → ℂ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma dx_primX {f : Coeff} (hf : Smooth f) : dx (primX f) = f := by
  funext p
  exact (slice_x (smooth_primX hf) p.1 p.2).unique
    (hasDeriv_prim (fst_slice_smooth hf p.2).continuous p.1)

private lemma dy_primY {f : Coeff} (hf : Smooth f) : dy (primY f) = f := by
  funext p
  exact (slice_y (smooth_primY hf) p.1 p.2).unique
    (hasDeriv_prim (snd_slice_smooth hf p.1).continuous p.2)

private lemma B_prim {f : Coeff} (hf : Smooth f) : B (primY (primX f)) = f := by
  unfold B
  rw [dy_primY (smooth_primX hf), dx_primX hf]

private lemma function_eq_of_deriv_eq {f g : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (he : deriv f = deriv g)
    (h0 : f 0 = g 0) : f = g := by
  funext x
  have hz := is_const_of_deriv_eq_zero (hf.sub hg)
    (fun t => by rw [deriv_sub (hf t) (hg t), he, sub_self]) x 0
  change f x - g x = f 0 - g 0 at hz
  rw [h0, sub_self, sub_eq_zero] at hz
  exact hz

-- A function with zero mixed derivative is the sum of its two coordinate traces,
-- with the common value at the origin counted once.
private lemma B_decompose {f : Coeff} (hf : Smooth f) (hB : B f = 0) :
    ∃ g h : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      f = (fun p : Plane => g p.1) - (fun p : Plane => h p.2) := by
  have he (x y : ℝ) : dy f (x,y) = dy f (0,y) := by
    refine is_const_of_deriv_eq_zero
      ((fst_slice_smooth (smooth_dy hf) y).differentiable (by simp)) (fun t => ?_) x 0
    rw [(slice_x (smooth_dy hf) t y).deriv]
    exact congrFun hB (t,y)
  have hdiff (x : ℝ) : (fun y => f (x,y) - f (0,y)) = fun _ => f (x,0) - f (0,0) := by
    apply function_eq_of_deriv_eq
    · exact ((snd_slice_smooth hf x).sub (snd_slice_smooth hf 0)).differentiable (by simp)
    · exact differentiable_const _
    · funext y
      rw [deriv_fun_sub (slice_y hf x y).differentiableAt (slice_y hf 0 y).differentiableAt,
        (slice_y hf x y).deriv, (slice_y hf 0 y).deriv, he, sub_self]
      simp
    · rfl
  refine ⟨fun x => f (x,0), fun y => f (0,0) - f (0,y), fst_slice_smooth hf 0,
    contDiff_const.sub (snd_slice_smooth hf 0), ?_⟩
  funext p
  have hh := congrFun (hdiff p.1) p.2
  change f (p.1,p.2) - f (0,p.2) = f (p.1,0) - f (0,0) at hh
  change f (p.1,p.2) = f (p.1,0) - (f (0,0) - f (0,p.2))
  linear_combination hh

private lemma exists_prim {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ deriv g = f := by
  refine ⟨fun x => ∫ t in (0 : ℝ)..x, f t,
    fst_slice_smooth (smooth_primX (smooth_of_fst hf)) 0, ?_⟩
  funext x
  exact (hasDeriv_prim hf.continuous x).deriv

private lemma lift_ker_B {r : Coeff} (hr : Smooth r) (hB : B r = 0) :
    ∃ t : Coeff, Smooth t ∧ A t = r ∧ B t = 0 := by
  obtain ⟨g, h, hg, hh, he⟩ := B_decompose hr hB
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_prim hg
  obtain ⟨g₂, hg₂, hg₂'⟩ := exists_prim hg₁
  obtain ⟨h₁, hh₁, hh₁'⟩ := exists_prim hh.neg
  obtain ⟨h₂, hh₂, hh₂'⟩ := exists_prim hh₁
  refine ⟨(fun p : Plane => g₂ p.1) - (fun p : Plane => h₂ p.2),
    (smooth_of_fst hg₂).sub (smooth_of_snd hh₂), ?_, ?_⟩
  · rw [A_sub (smooth_of_fst hg₂) (smooth_of_snd hh₂), A_fst hg₂, A_snd hh₂,
      hg₂', hg₁', hh₂', hh₁', he]
    funext p
    change g p.1 - -(-h p.2) = g p.1 - h p.2
    rw [neg_neg]
  · rw [B_sub (smooth_of_fst hg₂) (smooth_of_snd hh₂), B_fst hg₂, B_snd hh₂, sub_zero]

private lemma middle_exact (u v : Coeff) (hu : Smooth u) (hv : Smooth v) :
    degreeTwo u v = 0 ↔ ∃ f : Coeff, Smooth f ∧ A f = u ∧ B f = v := by
  constructor
  · intro hc
    have hc' : A v = B u := sub_eq_zero.mp hc
    -- Match the mixed derivative first, then correct its residual in the kernel.
    let s := primY (primX v)
    have hs : Smooth s := smooth_primY (smooth_primX hv)
    have hBs : B s = v := B_prim hv
    have hr : B (u - A s) = 0 := by
      rw [B_sub hu (smooth_A hs), ← AB_comm hs, hBs, hc', sub_self]
    obtain ⟨t, ht, hAt, hBt⟩ := lift_ker_B (hu.sub (smooth_A hs)) hr
    have hst : Smooth (s + t) := hs.add ht
    have he : s + t - s = t := by abel
    change A t = u - A s at hAt
    refine ⟨s + t, hst, ?_, ?_⟩
    · have e := A_sub hst hs
      rw [he, hAt] at e
      exact add_right_cancel (by simpa only [sub_eq_add_neg] using e.symm)
    · have e := B_sub hst hs
      rw [he, hBt, eq_comm, sub_eq_zero, hBs] at e
      exact e
  · rintro ⟨f, hf, rfl, rfl⟩
    exact sub_eq_zero.mpr (AB_comm hf)

private lemma top_exact (w : Coeff) (hw : Smooth w) :
    ∃ u v : Coeff, Smooth u ∧ Smooth v ∧ degreeTwo u v = w := by
  let s := primY (primX w)
  have hs : Smooth s := smooth_primY (smooth_primX hw)
  refine ⟨0 - s, 0, contDiff_const.sub hs, contDiff_const, ?_⟩
  have hA : A 0 = 0 := by simp only [A, dx_zero, dy_zero, sub_zero]
  have hB : B 0 = 0 := by rw [B, dy_zero, dx_zero]
  have hBs : B s = w := B_prim hw
  have h0 : Smooth (0 : Coeff) := contDiff_const
  rw [degreeTwo, B_sub h0 hs, hB, hBs, hA, zero_sub, zero_sub, neg_neg]

private noncomputable def quad (a b d : ℂ) (x : ℝ) : ℂ :=
  a + b * x + d * (x : ℂ)^2

private lemma smooth_quad (a b d : ℂ) : ContDiff ℝ ∞ (quad a b d) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.add (contDiff_const.mul h)).add (contDiff_const.mul (h.pow 2))

private lemma hasDeriv_cast (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)

private lemma deriv_quad (a b d : ℂ) : deriv (quad a b d) = fun x : ℝ => b + (2*d) * x := by
  funext x
  have h := ((hasDerivAt_const x a).add ((hasDeriv_cast x).const_mul b)).add
    (((hasDeriv_cast x).pow 2).const_mul d)
  have hd := h.deriv
  change deriv (quad a b d) x = _ at hd
  rw [hd]
  norm_num
  ring

private lemma deriv2_quad (a b d : ℂ) : deriv (deriv (quad a b d)) = fun _ => 2*d := by
  rw [deriv_quad]
  funext x
  have hd := ((hasDerivAt_const x b).add ((hasDeriv_cast x).const_mul (2*d))).deriv
  change deriv (fun y : ℝ => b + (2*d) * y) x = _ at hd
  rw [hd]
  ring

private lemma eq_quad {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℂ)
    (hk : deriv (deriv f) = fun _ => k) :
    f = quad (f 0) (deriv f 0) (k / 2) := by
  let q := quad (f 0) (deriv f 0) (k / 2)
  have hq : ContDiff ℝ ∞ q := smooth_quad _ _ _
  have he : deriv f = deriv q := by
    apply function_eq_of_deriv_eq ((deriv_smooth hf).differentiable (by simp))
      ((deriv_smooth hq).differentiable (by simp))
    · rw [hk, deriv2_quad]
      funext x
      ring
    · simp [q, deriv_quad]
  exact function_eq_of_deriv_eq (hf.differentiable (by simp))
    (hq.differentiable (by simp)) he (by simp [quad])

private lemma zero_kernel (f : Coeff) (hf : Smooth f) :
    (A f = 0 ∧ B f = 0 ↔ ∃ a b c d : ℂ, ∀ x y : ℝ,
      f (x, y) = a + b * x + c * y + d * ((x : ℂ)^2 + (y : ℂ)^2)) := by
  constructor
  · rintro ⟨hA,hB⟩
    obtain ⟨g, h, hg, hh, he⟩ := B_decompose hf hB
    rw [he, A_sub (smooth_of_fst hg) (smooth_of_snd hh), A_fst hg, A_snd hh] at hA
    have e (x y : ℝ) : deriv (deriv g) x + deriv (deriv h) y = 0 := by
      simpa [sub_neg_eq_add] using congrFun hA (x,y)
    let k := deriv (deriv g) 0
    have eg : deriv (deriv g) = fun _ => k := by
      funext x
      dsimp [k]
      linear_combination e x 0 - e 0 0
    have eh : deriv (deriv h) = fun _ => -k := by
      funext y
      dsimp [k]
      linear_combination e 0 y
    refine ⟨g 0 - h 0, deriv g 0, -deriv h 0, k/2, fun x y => ?_⟩
    have ee := congrFun he (x,y)
    change f (x,y) = g x - h y at ee
    conv_rhs at ee =>
      rw [congrFun (eq_quad hg k eg) x, congrFun (eq_quad hh (-k) eh) y]
    rw [ee]
    unfold quad
    ring
  · rintro ⟨a,b,c,d,he⟩
    have er : f = (fun p : Plane => quad a b d p.1) -
        (fun p : Plane => quad 0 (-c) (-d) p.2) := by
      funext p
      change f (p.1,p.2) = quad a b d p.1 - quad 0 (-c) (-d) p.2
      rw [he]
      unfold quad
      ring
    rw [er, A_sub (smooth_of_fst (smooth_quad _ _ _)) (smooth_of_snd (smooth_quad _ _ _)),
      B_sub (smooth_of_fst (smooth_quad _ _ _)) (smooth_of_snd (smooth_quad _ _ _)),
      A_fst (smooth_quad _ _ _), A_snd (smooth_quad _ _ _), B_fst (smooth_quad _ _ _),
      B_snd (smooth_quad _ _ _), deriv2_quad, deriv2_quad, sub_zero]
    refine ⟨funext fun p => ?_, rfl⟩
    change 2*d - -(2 * -d) = 0
    ring

end OMA.P_mo_265852

theorem OMA.solution : type_of% @OMA.S_mo_265852.main :=
  ⟨OMA.P_mo_265852.middle_exact, OMA.P_mo_265852.top_exact,
    OMA.P_mo_265852.zero_kernel⟩
