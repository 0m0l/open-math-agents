import OMAStatements.S_mo_75390

open scoped Manifold ContDiff Bundle ComplexConjugate
open Slot5Torus Complex

namespace OMA.Aux

lemma alg (L : ℂ →L[ℝ] ℂ) (A κ z : ℂ) (hA : ‖A‖ = 1) (hκ : κ = I ∨ κ = -I)
    (horth : ∀ v, (L v * conj A).re = 0) (hbr : κ * L A - L (κ * A) = z) (v : ℂ) :
    L v = -((z.re * v.re + z.im * v.im : ℝ) : ℂ) * κ * A := by
  have hL : ∀ u : ℂ, L u = u.re • L 1 + u.im • L I := by
    intro u
    conv_lhs => rw [← Complex.re_add_im u]
    rw [show (u.re : ℂ) + u.im * I = u.re • (1:ℂ) + u.im • I by simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul]
  have h1 := horth 1
  have h2 := horth I
  have hn : A.re ^ 2 + A.im ^ 2 = 1 := by
    have := Complex.sq_norm A
    rw [hA, Complex.normSq_apply] at this; nlinarith
  rw [hL v]
  rw [hL A, hL (κ * A)] at hbr
  set p := L 1
  set q := L I
  subst hbr
  rcases hκ with rfl | rfl
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] at h1 h2 ⊢
    · linear_combination (v.re*A.re - v.im*A.im)*h1 + (v.re*A.im + v.im*A.re)*h2 - (v.re*p.re + v.im*q.re)*hn
    · linear_combination (v.re*A.im + v.im*A.re)*h1 + (v.im*A.im - v.re*A.re)*h2 - (v.re*p.im+v.im*q.im)*hn
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] at h1 h2 ⊢
    · linear_combination (v.re*A.re - v.im*A.im)*h1 + (v.re*A.im + v.im*A.re)*h2 - (v.re*p.re + v.im*q.re)*hn
    · linear_combination (v.re*A.im + v.im*A.re)*h1 + (v.im*A.im - v.re*A.re)*h2 - (v.re*p.im+v.im*q.im)*hn


lemma deriv_formula (a b : ℂ → ℂ) (κ z w : ℂ) (hκ : κ = I ∨ κ = -I)
    (ha : DifferentiableAt ℝ a w)
    (hnorm : ∀ᶠ x in nhds w, ‖a x‖ = 1) (hbk : ∀ᶠ x in nhds w, b x = κ * a x)
    (hbr : fderiv ℝ b w (a w) - fderiv ℝ a w (b w) = z) (v : ℂ) :
    fderiv ℝ a w v = -((z.re * v.re + z.im * v.im : ℝ) : ℂ) * κ * a w := by
  set L := fderiv ℝ a w with hLdef
  have hA : HasFDerivAt a L w := ha.hasFDerivAt
  have h1 : HasFDerivAt (fun x => ‖a x‖ ^ 2) (2 • (innerSL ℝ (a w)).comp L) w := hA.norm_sq
  have h2 : HasFDerivAt (fun x => ‖a x‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) w := by
    apply (hasFDerivAt_const (1:ℝ) w).congr_of_eventuallyEq
    filter_upwards [hnorm] with x hx
    simp [hx]
  have h3 := h1.unique h2
  have horth : ∀ u, (L u * conj (a w)).re = 0 := by
    intro u
    have := congrArg (fun T => T u) h3
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.zero_apply] at this
    rw [Complex.inner] at this
    simp at this ⊢
    linarith
  have hbL : fderiv ℝ b w = κ • L := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun x => κ * a x) hbk]
    exact (hA.const_mul κ).fderiv
  have hbw : b w = κ * a w := hbk.self_of_nhds
  rw [hbL, hbw] at hbr
  have hbr' : κ * L (a w) - L (κ * a w) = z := by
    rw [← hbr]; simp
  exact alg L (a w) κ z (hnorm.self_of_nhds) hκ horth hbr' v


noncomputable def ell : ℂ →L[ℝ] ℂ := -((ofRealCLM.comp reCLM).smulRight I)

lemma ell_apply (v : ℂ) : ell v = -((v.re : ℂ) * I) := by simp [ell]

noncomputable def gf (w : ℂ) : ℂ := Complex.exp (ell w) * (1/2)

noncomputable def zf (w : ℂ) : ℂ := conj (gf w)

noncomputable def FF (κ : ℂ) (a : ℂ → ℂ) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (-κ * a w)).comp
    (ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (gf w))))

lemma FF_apply (κ : ℂ) (a : ℂ → ℂ) (w v : ℂ) :
    FF κ a w v = (-κ * a w) * (((gf w * v).re : ℝ) : ℂ) := by
  simp [FF]

lemma hasFDerivAt_gf (w0 : ℂ) : HasFDerivAt gf
    ((1/2 : ℂ) • Complex.exp (ell w0) • ell) w0 :=
  ((Complex.hasDerivAt_exp _).comp_hasFDerivAt w0 ell.hasFDerivAt).mul_const (1/2)

lemma local_contra (a b : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (w0 : ℂ) (hw0U : w0 ∈ U)
    (hw0 : w0.re = 0)
    (ha : ∀ w ∈ U, DifferentiableAt ℝ a w) (hb : ∀ w ∈ U, DifferentiableAt ℝ b w)
    (hna : ∀ w ∈ U, ‖a w‖ = 1) (hnb : ∀ w ∈ U, ‖b w‖ = 1)
    (horth : ∀ w ∈ U, (b w * conj (a w)).re = 0)
    (hbr : ∀ w ∈ U, fderiv ℝ b w (a w) - fderiv ℝ a w (b w) = zf w) : False := by
  have hc : ∀ w ∈ U, b w * conj (a w) = I ∨ b w * conj (a w) = -I := by
    intro w hw
    set c := b w * conj (a w) with hcdef
    have hn : ‖c‖ = 1 := by simp [hcdef, hna w hw, hnb w hw]
    have hr : c.re = 0 := horth w hw
    have h2 : c.re ^ 2 + c.im ^ 2 = 1 := by
      have := Complex.sq_norm c
      rw [hn, Complex.normSq_apply] at this; nlinarith
    rw [hr] at h2
    have : c.im = 1 ∨ c.im = -1 := by
      have : (c.im - 1) * (c.im + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases this with h | h
    · left; apply Complex.ext <;> simp [hr, h]
    · right; apply Complex.ext <;> simp [hr, h]
  set κ := b w0 * conj (a w0) with hκdef
  have hκ : κ = I ∨ κ = -I := hc w0 hw0U
  have hcont : ContinuousAt (fun w => b w * conj (a w)) w0 :=
    (hb w0 hw0U).continuousAt.mul (Complex.continuous_conj.continuousAt.comp (ha w0 hw0U).continuousAt)
  have hev : ∀ᶠ w in nhds w0, w ∈ U ∧ b w = κ * a w := by
    filter_upwards [hU.mem_nhds hw0U, hcont.eventually (Metric.ball_mem_nhds κ one_pos)] with w hwU hwb
    refine ⟨hwU, ?_⟩
    have hcw : b w * conj (a w) = κ := by
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hwb
      rcases hc w hwU with h | h <;> rcases hκ with h' | h' <;> rw [h] at hwb ⊢ <;> rw [h'] at hwb ⊢
      · exfalso
        rw [show I - -I = (2:ℂ) * I by ring, norm_mul, Complex.norm_I] at hwb
        norm_num at hwb
      · exfalso
        rw [show -I - I = -((2:ℂ) * I) by ring, norm_neg, norm_mul, Complex.norm_I] at hwb
        norm_num at hwb
    have : conj (a w) * a w = 1 := by
      rw [Complex.conj_mul', hna w hwU]; simp
    calc b w = b w * (conj (a w) * a w) := by rw [this, mul_one]
      _ = κ * a w := by rw [← hcw]; ring
  have hderiv : ∀ᶠ w in nhds w0, HasFDerivAt a (FF κ a w) w := by
    filter_upwards [hev.eventually_nhds] with w hw
    have hwU := hw.self_of_nhds.1
    have hF : fderiv ℝ a w = FF κ a w := by
      ext1 v
      rw [deriv_formula a b κ (zf w) w hκ (ha w hwU) (hw.mono (fun x hx => hna x hx.1))
        (hw.mono (fun x hx => hx.2)) (hbr w hwU) v, FF_apply, zf]
      simp [Complex.mul_re]
      ring
    rw [← hF]; exact (ha w hwU).hasFDerivAt
  have hA0 : HasFDerivAt a (FF κ a w0) w0 := hderiv.self_of_nhds
  have hFd : DifferentiableAt ℝ (FF κ a) w0 := by
    unfold FF
    have h1 : DifferentiableAt ℝ (fun w => -κ * a w) w0 := (hA0.differentiableAt.const_mul (-κ))
    have h2 : DifferentiableAt ℝ gf w0 := (hasFDerivAt_gf w0).differentiableAt
    exact ((ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp w0 h1).clm_comp
      ((differentiableAt_const (ofRealCLM : ℝ →L[ℝ] ℂ)).clm_comp
       ((differentiableAt_const (reCLM : ℂ →L[ℝ] ℝ)).clm_comp
        ((ContinuousLinearMap.mul ℝ ℂ).differentiableAt.comp w0 h2)))
  have key : ∀ u v : ℂ, fderiv ℝ (FF κ a) w0 v u =
      (-κ * a w0) * ((((1/2 : ℂ) • Complex.exp (ell w0) • ell) v * u).re : ℂ)
        + ((gf w0 * u).re : ℂ) * (((-κ) • FF κ a w0) v) := by
    intro u v
    have h1 := hFd.hasFDerivAt.clm_apply (hasFDerivAt_const u w0)
    have hg : HasFDerivAt (fun y => ((gf y * u).re : ℂ))
        ((ofRealCLM : ℝ →L[ℝ] ℂ).comp ((reCLM : ℂ →L[ℝ] ℝ).comp
          (u • ((1/2 : ℂ) • Complex.exp (ell w0) • ell)))) w0 :=
      (ofRealCLM : ℝ →L[ℝ] ℂ).hasFDerivAt.comp w0
        ((reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp w0 ((hasFDerivAt_gf w0).mul_const u))
    have h2 := (hA0.const_mul (-κ)).mul hg
    have h3 : HasFDerivAt (fun y => FF κ a y u) _ w0 :=
      h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => FF_apply κ a y u))
    have := congrArg (fun T => T v) (h1.unique h3)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at this
    rw [this]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    simp [mul_comm]
  have sym := second_derivative_symmetric_of_eventually hderiv hFd.hasFDerivAt 1 I
  rw [key, key] at sym
  have hell0 : ell w0 = 0 := by rw [ell_apply, hw0]; simp
  have hgf0 : gf w0 = 1/2 := by rw [gf, hell0]; simp
  have hFI : FF κ a w0 I = 0 := by rw [FF_apply, hgf0]; simp
  simp [hell0, hgf0, hFI, ell_apply] at sym
  have hκn : ‖κ‖ = 1 := by rcases hκ with h | h <;> rw [h] <;> simp
  have ha1 := hna w0 hw0U
  rcases sym with h | h
  · rw [h] at hκn; simp at hκn
  · rw [h] at ha1; simp at ha1

end OMA.Aux

namespace OMA.Geo

instance factC : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

lemma coe_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => z.val) := contMDiff_coe_sphere

lemma coe_mdiff (u : Circle) : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => z.val) u :=
  (coe_smooth u).mdifferentiableAt (by simp)

lemma dι_inj (u : Circle) : Function.Injective (circleTangentInclusion u) :=
  mfderiv_coe_sphere_injective (E := ℂ) (n := 1) u

lemma exists_v0 : ∃ v0 : EuclideanSpace ℝ (Fin 1), circleTangentInclusion 1 v0 = I / 2 := by
  have h := range_mfderiv_coe_sphere (E := ℂ) (n := 1) (1 : Circle)
  have hmem : (I / 2 : ℂ) ∈ (ℝ ∙ ((1 : Circle) : ℂ))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner]
    simp
  rw [← h] at hmem
  obtain ⟨v0, hv0⟩ := hmem
  exact ⟨v0, hv0⟩

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def v0 : E1 := Classical.choose exists_v0
lemma hv0 : circleTangentInclusion 1 v0 = I / 2 := Classical.choose_spec exists_v0

noncomputable def Mul2 : Circle × Circle → Circle := fun p => p.1 * p.2

lemma Mul2_smooth : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ Mul2 := contMDiff_mul (𝓡 1) ∞

noncomputable def Xv (u : Circle) : TangentSpace (𝓡 1) u :=
  mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) Mul2 (u, 1) (((0 : E1), v0) : E1 × E1)

lemma tb_eq {x y : Circle} (h : x = y) (v : E1) :
    (⟨x, v⟩ : TangentBundle (𝓡 1) Circle) = ⟨y, v⟩ := by subst h; rfl

lemma Xv_smooth : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, E1)) ∞
    (fun u => (⟨u, Xv u⟩ : TangentBundle (𝓡 1) Circle)) := by
  have hT := Mul2_smooth.contMDiff_tangentMap (m := ∞) (by simp)
  have hσ : ContMDiff (𝓡 1) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, E1 × E1)) ∞
      (fun u : Circle => (⟨(u, 1), (((0 : E1), v0) : E1 × E1)⟩ :
        TangentBundle ((𝓡 1).prod (𝓡 1)) (Circle × Circle))) := by
    have h1 : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, E1)) ∞
        (fun u : Circle => (Bundle.zeroSection E1 (TangentSpace (𝓡 1) : Circle → Type) u)) :=
      Bundle.contMDiff_zeroSection ℝ _
    have h2 : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, E1)) ∞
        (fun _ : Circle => (⟨1, v0⟩ : TangentBundle (𝓡 1) Circle)) := contMDiff_const
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 1) (M := Circle) (I' := 𝓡 1)
      (M' := Circle)).comp (h1.prodMk h2)
  have := hT.comp hσ
  convert this using 1
  funext u
  exact tb_eq (mul_one u).symm _

lemma mulL_mfderiv (c z v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : ℂ => c * x) z v = c * v := by
  rw [mfderiv_eq_fderiv]
  have := ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul c).fderiv
  rw [show (fun x : ℂ => c * x) = (fun x => c * id x) from rfl, this]
  rfl

noncomputable def ιc (z : Circle) : ℂ := z

lemma ιc_mdiff (u : Circle) : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ιc u := coe_mdiff u

lemma cti_eq (u : Circle) : circleTangentInclusion u = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ιc u := rfl

lemma dX (u : Circle) : circleTangentInclusion u (Xv u) = (u : ℂ) * (I / 2) := by
  have hMd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 1) Mul2 (u, 1) :=
    (Mul2_smooth _).mdifferentiableAt (by simp)
  have hj : HasMFDerivAt (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun p : Circle => (u, p)) 1
      ((0 : E1 →L[ℝ] E1).prod (ContinuousLinearMap.id ℝ E1)) :=
    (hasMFDerivAt_const u 1).prodMk (hasMFDerivAt_id 1)
  have hι' : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) ιc (Mul2 (u, 1)) (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ιc u) := by
    rw [show Mul2 (u, 1) = u from mul_one u]; exact (ιc_mdiff u).hasMFDerivAt
  have H1 := hι'.comp (u, 1) hMd.hasMFDerivAt
  have H2 := H1.comp (1 : Circle) hj
  have hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : ℂ => (u : ℂ) * x) (ιc 1)
      ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (ιc 1)).const_mul (u : ℂ)).hasMFDerivAt
  have H3 := hm.comp (1 : Circle) (ιc_mdiff 1).hasMFDerivAt
  have heq : (ιc ∘ Mul2) ∘ (fun p : Circle => (u, p)) = (fun x : ℂ => (u : ℂ) * x) ∘ ιc := by
    funext p; simp [ιc, Mul2]
  rw [heq] at H2
  have := congrArg (fun T : E1 →L[ℝ] ℂ => T v0) (H2.mfderiv.symm.trans H3.mfderiv)
  have e1 : circleTangentInclusion u (Xv u) = (fun T : E1 →L[ℝ] ℂ => T v0)
      (((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ιc u).comp (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) Mul2 (u, 1))).comp
        ((0 : E1 →L[ℝ] E1).prod (ContinuousLinearMap.id ℝ E1))) := rfl
  refine e1.trans (this.trans ?_)
  have e2 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ιc 1 v0 = I / 2 := hv0
  show (u : ℂ) * (show ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ιc 1 v0) = _
  exact congrArg (fun t => (u:ℂ) * t) e2

end OMA.Geo


namespace OMA.Geo

noncomputable def Lre : ℂ →L[ℝ] ℂ := (ofRealCLM.comp reCLM).smulRight I
noncomputable def Lim : ℂ →L[ℝ] ℂ := (ofRealCLM.comp imCLM).smulRight I

lemma Lre_apply (v : ℂ) : Lre v = (v.re : ℂ) * I := by simp [Lre]
lemma Lim_apply (v : ℂ) : Lim v = (v.im : ℂ) * I := by simp [Lim]

noncomputable def f1 : ℂ → Circle := fun w => Circle.exp w.re
noncomputable def f2 : ℂ → Circle := fun w => Circle.exp w.im

lemma f1_smooth : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ f1 :=
  contMDiff_circleExp.comp (reCLM.contDiff.contMDiff)
lemma f2_smooth : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ f2 :=
  contMDiff_circleExp.comp (imCLM.contDiff.contMDiff)

lemma df_gen (f : ℂ → Circle) (L : ℂ →L[ℝ] ℂ) (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ f)
    (hfL : ∀ w, ((f w : Circle) : ℂ) = Complex.exp (L w)) (w u : ℂ) :
    circleTangentInclusion (f w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 1) f w u) = (f w : ℂ) * L u := by
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 1) f w := (hf w).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply w (ιc_mdiff (f w)) hfd u
  refine Eq.trans h1.symm ?_
  have heq : ιc ∘ f = fun w => Complex.exp (L w) := by funext x; exact hfL x
  rw [heq, mfderiv_eq_fderiv]
  have hd : HasFDerivAt (fun w => Complex.exp (L w)) (Complex.exp (L w) • L) w :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt w L.hasFDerivAt
  rw [hd.fderiv, hfL]
  rfl

lemma df1 (w u : ℂ) :
    circleTangentInclusion (f1 w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 1) f1 w u) = (f1 w : ℂ) * ((u.re : ℂ) * I) := by
  rw [df_gen f1 Lre f1_smooth (fun x => by simp [f1, Circle.coe_exp, Lre_apply]), Lre_apply]

lemma df2 (w u : ℂ) :
    circleTangentInclusion (f2 w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 1) f2 w u) = (f2 w : ℂ) * ((u.im : ℂ) * I) := by
  rw [df_gen f2 Lim f2_smooth (fun x => by simp [f2, Circle.coe_exp, Lim_apply]), Lim_apply]

noncomputable def P : ℂ → Circle × Circle := fun w => (f1 w, f2 w)

lemma P_smooth : ContMDiff 𝓘(ℝ, ℂ) circleProduct ∞ P := f1_smooth.prodMk f2_smooth

lemma dP (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) circleProduct P w =
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 1) f1 w).prod (mfderiv 𝓘(ℝ, ℂ) (𝓡 1) f2 w) :=
  mfderiv_prodMk ((f1_smooth w).mdifferentiableAt (by simp)) ((f2_smooth w).mdifferentiableAt (by simp))

end OMA.Geo


namespace OMA.Geo

noncomputable def D (w : ℂ) : ℂ →L[ℝ] E1 × E1 := mfderiv 𝓘(ℝ, ℂ) circleProduct P w

lemma D1 (w u : ℂ) : circleTangentInclusion (P w).1 (D w u).1 = (f1 w : ℂ) * ((u.re : ℂ) * I) := by
  have : (D w u).1 = mfderiv 𝓘(ℝ, ℂ) (𝓡 1) f1 w u := by
    unfold D; rw [dP]; rfl
  rw [this]; exact df1 w u

lemma D2 (w u : ℂ) : circleTangentInclusion (P w).2 (D w u).2 = (f2 w : ℂ) * ((u.im : ℂ) * I) := by
  have : (D w u).2 = mfderiv 𝓘(ℝ, ℂ) (𝓡 1) f2 w u := by
    unfold D; rw [dP]; rfl
  rw [this]; exact df2 w u

lemma D_sq (w u : ℂ) : torusTangentSq (P w) (D w u) = ‖u‖ ^ 2 := by
  unfold torusTangentSq
  rw [D1, D2]
  simp only [norm_mul, Circle.norm_coe, Complex.norm_I, Complex.norm_real, one_mul, mul_one,
    Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma D_inj (w : ℂ) : Function.Injective (D w) := by
  intro u v huv
  have h := D_sq w (u - v)
  rw [map_sub, huv, sub_self] at h
  have h0 : torusTangentSq (P w) 0 = 0 := by simp [torusTangentSq]
  rw [h0] at h
  have : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma D_inv (w : ℂ) : (D w).IsInvertible := by
  have hr : Module.finrank ℝ ℂ = Module.finrank ℝ (E1 × E1) := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Complex.finrank_real_complex]; simp
  have hs : Function.Surjective (D w).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 (D_inj w)
  let e : ℂ ≃ₗ[ℝ] E1 × E1 := LinearEquiv.ofBijective (D w).toLinearMap ⟨D_inj w, hs⟩
  exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun u => rfl⟩

end OMA.Geo


namespace OMA.Geo

noncomputable def Y1 : TorusField := fun q => ((Xv q.1 : E1), (0 : E1))
noncomputable def Y2 : TorusField := fun q => ((0 : E1), (Xv q.2 : E1))
noncomputable def cre : Circle × Circle → ℝ := fun q => ((q.1 : ℂ)).re
noncomputable def cim : Circle × Circle → ℝ := fun q => ((q.1 : ℂ)).im
noncomputable def Z0 : TorusField := cre • Y1 + cim • Y2

lemma Z0_apply (q : Circle × Circle) : Z0 q = (cre q • Xv q.1, cim q • Xv q.2) := by
  refine Prod.ext ?_ ?_
  · show cre q • (show E1 from Xv q.1) + cim q • (0 : E1) = _
    rw [smul_zero, add_zero]; rfl
  · show cre q • (0 : E1) + cim q • (show E1 from Xv q.2) = _
    rw [smul_zero, zero_add]; rfl

lemma Y1_smooth : ContMDiff circleProduct (circleProduct.prod 𝓘(ℝ, E1 × E1)) ∞
    (fun q => (⟨q, Y1 q⟩ : TangentBundle circleProduct (Circle × Circle))) := by
  have h1 := Xv_smooth.comp (contMDiff_fst (I := 𝓡 1) (J := 𝓡 1) (M := Circle) (N := Circle))
  have h2 : ContMDiff circleProduct ((𝓡 1).prod 𝓘(ℝ, E1)) ∞
      (fun q : Circle × Circle => (Bundle.zeroSection E1 (TangentSpace (𝓡 1) : Circle → Type) q.2)) :=
    (Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 1) (M := Circle) (I' := 𝓡 1)
      (M' := Circle)).comp (h1.prodMk h2)

lemma Y2_smooth : ContMDiff circleProduct (circleProduct.prod 𝓘(ℝ, E1 × E1)) ∞
    (fun q => (⟨q, Y2 q⟩ : TangentBundle circleProduct (Circle × Circle))) := by
  have h1 := Xv_smooth.comp (contMDiff_snd (I := 𝓡 1) (J := 𝓡 1) (M := Circle) (N := Circle))
  have h2 : ContMDiff circleProduct ((𝓡 1).prod 𝓘(ℝ, E1)) ∞
      (fun q : Circle × Circle => (Bundle.zeroSection E1 (TangentSpace (𝓡 1) : Circle → Type) q.1)) :=
    (Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_fst
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 1) (M := Circle) (I' := 𝓡 1)
      (M' := Circle)).comp (h2.prodMk h1)

lemma cre_smooth : ContMDiff circleProduct 𝓘(ℝ, ℝ) ∞ cre :=
  (reCLM.contDiff.contMDiff).comp (coe_smooth.comp contMDiff_fst)
lemma cim_smooth : ContMDiff circleProduct 𝓘(ℝ, ℝ) ∞ cim :=
  (imCLM.contDiff.contMDiff).comp (coe_smooth.comp contMDiff_fst)

lemma comb_smooth (f g : Circle × Circle → ℝ) (Y W : TorusField)
    (hf : ContMDiff circleProduct 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff circleProduct 𝓘(ℝ, ℝ) ∞ g)
    (hY : ContMDiff circleProduct (circleProduct.prod 𝓘(ℝ, E1 × E1)) ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle circleProduct (Circle × Circle))))
    (hW : ContMDiff circleProduct (circleProduct.prod 𝓘(ℝ, E1 × E1)) ∞
      (fun q => (⟨q, W q⟩ : TangentBundle circleProduct (Circle × Circle)))) :
    ContMDiff circleProduct (circleProduct.prod 𝓘(ℝ, E1 × E1)) ∞
      (fun q => (⟨q, f q • Y q + g q • W q⟩ : TangentBundle circleProduct (Circle × Circle))) := by
  intro x₀
  have hY0 := (Bundle.contMDiffAt_section x₀).1 (hY x₀)
  have hW0 := (Bundle.contMDiffAt_section x₀).1 (hW x₀)
  apply (Bundle.contMDiffAt_section x₀).2
  set e := trivializationAt (E1 × E1) (TangentSpace circleProduct) x₀
  have hev : (fun q => f q • (e ⟨q, Y q⟩).2 + g q • (e ⟨q, W q⟩).2) =ᶠ[nhds x₀]
      (fun q => (e ⟨q, f q • Y q + g q • W q⟩).2) := by
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)] with q hq
    have hl := e.linear (R := ℝ) hq
    rw [hl.map_add, hl.map_smul, hl.map_smul]
  exact (((hf x₀).smul hY0).add ((hg x₀).smul hW0)).congr_of_eventuallyEq hev.symm

lemma Z0_smooth : ContMDiff circleProduct (circleProduct.prod 𝓘(ℝ, E1 × E1)) ∞
    (fun q => (⟨q, Z0 q⟩ : TangentBundle circleProduct (Circle × Circle))) :=
  comb_smooth cre cim Y1 Y2 cre_smooth cim_smooth Y1_smooth Y2_smooth

lemma Z0_sq (q : Circle × Circle) : torusTangentSq q (Z0 q) = 1 / 4 := by
  rw [Z0_apply]
  unfold torusTangentSq
  have e1 : circleTangentInclusion q.1 (cre q • Xv q.1) = cre q • ((q.1 : ℂ) * (I / 2)) := by
    rw [← dX]; exact (circleTangentInclusion q.1).map_smul (cre q) (Xv q.1)
  have e2 : circleTangentInclusion q.2 (cim q • Xv q.2) = cim q • ((q.2 : ℂ) * (I / 2)) := by
    rw [← dX]; exact (circleTangentInclusion q.2).map_smul (cim q) (Xv q.2)
  simp only [e1, e2, norm_smul, norm_mul, Circle.norm_coe, Real.norm_eq_abs, one_mul]
  have h := Complex.normSq_eq_norm_sq (q.1 : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  have hI : ‖I / 2‖ = 1 / 2 := by simp
  rw [hI]
  simp only [cre, cim, mul_pow, sq_abs]
  nlinarith

end OMA.Geo


namespace OMA.Geo
open OMA.Aux

lemma zf_eq (w : ℂ) : zf w = (f1 w : ℂ) / 2 := by
  unfold zf gf
  rw [map_mul, ← Complex.exp_conj, ell_apply]
  simp [f1, Circle.coe_exp]
  rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]; ring

lemma zf_re (w : ℂ) : (zf w).re = (f1 w : ℂ).re / 2 := by rw [zf_eq]; simp
lemma zf_im (w : ℂ) : (zf w).im = (f1 w : ℂ).im / 2 := by rw [zf_eq]; simp

lemma cti_smul (u : Circle) (c : ℝ) :
    circleTangentInclusion u (c • Xv u) = c • ((u : ℂ) * (I / 2)) := by
  rw [← dX]; exact (circleTangentInclusion u).map_smul c (Xv u)

lemma DZ (w : ℂ) : D w (zf w) = Z0 (P w) := by
  rw [Z0_apply]
  refine Prod.ext ?_ ?_
  · apply dι_inj (P w).1
    rw [D1]
    erw [cti_smul]
    rw [zf_re]
    simp only [cre, P, Complex.real_smul]
    push_cast; ring
  · apply dι_inj (P w).2
    rw [D2]
    erw [cti_smul]
    rw [zf_im]
    simp only [cim, P, Complex.real_smul]
    push_cast; ring

lemma pb_spec (A : TorusField) (w : ℂ) :
    D w (VectorField.mpullback 𝓘(ℝ, ℂ) circleProduct P A w) = A (P w) := by
  rw [VectorField.mpullback_apply]; exact (D_inv w).self_apply_inverse _

end OMA.Geo

open OMA.Geo OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_75390.main := by
  refine ⟨Z0, Z0_smooth, Z0_sq, ?_⟩
  intro S hS A B hA hB hN hbr
  obtain ⟨t, hc⟩ : ∃ t : ℝ, ((1 : Circle), Circle.exp t) ∉ S := by
    by_contra h
    push_neg at h
    have hinj : Set.InjOn (fun t : ℝ => ((1 : Circle), Circle.exp t)) (Set.Icc 0 Real.pi) := by
      intro x hx y hy hxy
      have := congrArg (fun p : Circle × Circle => ((p.2 : ℂ)).re) hxy
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at this
      exact Real.injOn_cos hx hy this
    have hinf : ((fun t : ℝ => ((1 : Circle), Circle.exp t)) '' Set.Icc 0 Real.pi).Infinite :=
      (Set.infinite_image_iff hinj).2 (Set.Icc_infinite Real.pi_pos)
    exact hinf (hS.subset (by rintro _ ⟨x, _, rfl⟩; exact h x))
  have hPw0 : P ((t : ℂ) * I) = (1, Circle.exp t) := by
    simp [P, f1, f2]
  set a : ℂ → ℂ := VectorField.mpullback 𝓘(ℝ, ℂ) circleProduct P A with ha_def
  set b : ℂ → ℂ := VectorField.mpullback 𝓘(ℝ, ℂ) circleProduct P B with hb_def
  have hpa : ∀ w, D w (a w) = A (P w) := fun w => pb_spec A w
  have hpb : ∀ w, D w (b w) = B (P w) := fun w => pb_spec B w
  have hU : IsOpen (P ⁻¹' Sᶜ) := hS.isClosed.isOpen_compl.preimage P_smooth.continuous
  have hna : ∀ w ∈ P ⁻¹' Sᶜ, ‖a w‖ = 1 := by
    intro w hw
    have h1 := D_sq w (a w)
    rw [hpa, (hN _ hw).1] at h1
    have h2 : (‖a w‖ - 1) * (‖a w‖ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · nlinarith [norm_nonneg (a w)]
  have hnb : ∀ w ∈ P ⁻¹' Sᶜ, ‖b w‖ = 1 := by
    intro w hw
    have h1 := D_sq w (b w)
    rw [hpb, (hN _ hw).2.1] at h1
    have h2 : (‖b w‖ - 1) * (‖b w‖ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · nlinarith [norm_nonneg (b w)]
  have hdiff : ∀ V : TorusField, (∀ q ∉ S, ContMDiffAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, V q⟩ : TangentBundle circleProduct (Circle × Circle))) q) →
      ∀ w ∈ P ⁻¹' Sᶜ, DifferentiableAt ℝ (VectorField.mpullback 𝓘(ℝ, ℂ) circleProduct P V) w := by
    intro V hV w hw
    have := (hV (P w) hw).mpullback_vectorField_preimage (P_smooth w) (D_inv w)
      (by first | exact WithTop.coe_le_coe.2 le_top | norm_num | decide | simp | exact le_top)
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 this).differentiableAt (by simp)
  apply local_contra a b (P ⁻¹' Sᶜ) hU ((t : ℂ) * I) (by simpa [hPw0] using hc) (by simp)
    (hdiff A hA) (hdiff B hB) hna hnb
  · intro w hw
    have h := D_sq w (a w + b w)
    have e : D w (a w + b w) = A (P w) + B (P w) := by
      rw [map_add, hpa, hpb]; rfl
    rw [e, (hN _ hw).2.2] at h
    have h3 := Complex.normSq_add (a w) (b w)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hna w hw, hnb w hw, ← h] at h3
    have h4 : (b w * conj (a w)).re = (a w * conj (b w)).re := by
      simp [Complex.mul_re]; ring
    rw [h4]; linarith
  · intro w hw
    have hAm := (hA (P w) hw).mdifferentiableAt (by simp)
    have hBm := (hB (P w) hw).mdifferentiableAt (by simp)
    have key := VectorField.mpullback_mlieBracket hAm hBm (P_smooth w)
      (by rw [minSmoothness_of_isRCLikeNormedField]; first | exact WithTop.coe_le_coe.2 le_top | norm_num | decide | simp | exact le_top)
    have hEq : VectorField.mlieBracket 𝓘(ℝ, ℂ) a b w = VectorField.lieBracket ℝ a b w := by
      rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
      exact congrFun VectorField.lieBracketWithin_univ w
    rw [hEq, VectorField.lieBracket_eq] at key
    rw [VectorField.mpullback_apply, hbr (P w) hw, ← DZ] at key
    exact key.symm.trans ((D_inv w).inverse_apply_self (zf w))
