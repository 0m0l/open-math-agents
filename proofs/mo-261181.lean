import OMAStatements.S_mo_261181
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_261181

abbrev E := ℂ × ℂ

lemma om (u v : E) : omega u v = u.1.re * v.1.im - u.1.im * v.1.re + (u.2.re * v.2.im - u.2.im * v.2.re) := by
  simp [omega]; ring

lemma ri (u v : E) : realInner u v = u.1.re * v.1.re + u.1.im * v.1.im + (u.2.re * v.2.re + u.2.im * v.2.im) := by
  simp [realInner]

noncomputable def Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ omega (by intros; simp only [om, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]; ring)
    (by intros; simp [om]; ring)
    (by intros; simp only [om, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]; ring)
    (by intros; simp [om]; ring)

noncomputable def B : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ Bl)

lemma B_apply (u v : E) : B u v = omega u v := rfl

lemma om_anti (u v : E) : omega u v = - omega v u := by simp only [om]; ring

lemma hopf_mem (s θ : ℝ) (z : E) (hz : z ∈ S3) : hopfAction s θ z ∈ S3 := by
  have hz' : realInner z z = 1 := hz
  change realInner _ _ = 1
  rw [ri] at *
  simp only [hopfAction, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination (Real.cos (s*θ)^2 + Real.sin (s*θ)^2) * hz' + Real.sin_sq_add_cos_sq (s*θ)

lemma hopf_deriv (s θ : ℝ) (z : E) :
    HasDerivAt (fun θ : ℝ => hopfAction s θ z) (hopfVec s (hopfAction s θ z)) θ := by
  have h0 : HasDerivAt (fun θ : ℝ => ((s * θ : ℝ) : ℂ) * Complex.I) ((s : ℂ) * Complex.I) θ := by
    have := (((hasDerivAt_id θ).const_mul s).ofReal_comp).mul_const Complex.I
    simpa using this
  have h1 := h0.cexp
  have := (h1.mul_const z.1).prodMk (h1.mul_const z.2)
  refine HasDerivAt.congr_deriv this ?_
  simp only [hopfVec, hopfAction]
  ext1 <;> simp only <;> ring

lemma om_hopf (s : ℝ) (z X : E) : omega (hopfVec s z) X = -s * realInner z X := by
  simp [om, ri, hopfVec]; ring

lemma line1 (r t : ℝ) : HasDerivAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) r :=
  (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
lemma line2 (r t : ℝ) : HasDerivAt (fun x : ℝ => (r, x)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t r).prodMk (hasDerivAt_id t)

lemma stokes (G : ℝ × ℝ → E) (hG : ContDiff ℝ 2 G)
    (hper : ∀ r, G (r, 2 * Real.pi) = G (r, 0)) (h0 : ∀ t, G (0, t) = G (0, 0)) :
    ∫ r in (0:ℝ)..(Real.pi/2), ∫ t in (0:ℝ)..(2*Real.pi),
      2 * omega (fderiv ℝ G (r,t) (1,0)) (fderiv ℝ G (r,t) (0,1)) =
    ∫ t in (0:ℝ)..(2*Real.pi), omega (G (Real.pi/2,t)) (fderiv ℝ G (Real.pi/2,t) (0,1)) := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hG1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hd1 : Differentiable ℝ (fderiv ℝ G) := hG1.differentiable (by norm_num)
  have hc : ∀ e, Continuous (fun x => fderiv ℝ G x e) := fun e => hG1.continuous.clm_apply continuous_const
  have hP := fun (e x : ℝ × ℝ) =>
    B.hasFDerivAt_of_bilinear (hd x).hasFDerivAt
      ((ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp x (hd1 x).hasFDerivAt)
  have hsym : ∀ x v w, fderiv ℝ (fderiv ℝ G) x v w = fderiv ℝ (fderiv ℝ G) x w v := fun x =>
    (hG.contDiffAt.isSymmSndFDerivAt (by simp))
  have hcont : ∀ e, Continuous (fun x => B (G x) (fderiv ℝ G x e)) := fun e =>
    (B.continuous.comp hG.continuous).clm_apply (hc e)
  have hcc : Continuous (fun x => 2 * B (fderiv ℝ G x (1,0)) (fderiv ℝ G x (0,1))) :=
    continuous_const.mul ((B.continuous.comp (hc _)).clm_apply (hc _))
  have key := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt_off_countable
    (fun x => B (G x) (fderiv ℝ G x (0,1))) (fun x => -B (G x) (fderiv ℝ G x (1,0)))
    _ _ 0 0 (Real.pi/2) (2*Real.pi) ∅ Set.countable_empty (hcont _).continuousOn
    (hcont _).neg.continuousOn (fun x _ => hP _ x) (fun x _ => (hP _ x).neg)
  have e : ∀ x : ℝ × ℝ, (B (G x) (fderiv ℝ (fderiv ℝ G) x (1,0) (0,1)) + B (fderiv ℝ G x (1,0)) (fderiv ℝ G x (0,1)))
       + -(B (G x) (fderiv ℝ (fderiv ℝ G) x (0,1) (1,0)) + B (fderiv ℝ G x (0,1)) (fderiv ℝ G x (1,0))) = 2 * B (fderiv ℝ G x (1,0)) (fderiv ℝ G x (0,1)) := fun x => by
    have h1 := hsym x (1,0) (0,1)
    have h2 := om_anti (fderiv ℝ G x (0,1)) (fderiv ℝ G x (1,0))
    rw [h1]; simp only [B_apply]; rw [h2]; ring
  have key2 := key (by
    refine MeasureTheory.IntegrableOn.congr_fun (f := fun x => 2 * B (fderiv ℝ G x (1,0)) (fderiv ℝ G x (0,1))) ?_ (fun x _ => (e x).symm) (measurableSet_uIcc.prod measurableSet_uIcc)
    exact hcc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have hq : ∀ r, fderiv ℝ G (r, 2*Real.pi) (1,0) = fderiv ℝ G (r, 0) (1,0) := fun r => by
    have a := (hd (r, 2*Real.pi)).hasFDerivAt.comp_hasDerivAt r (line1 r _)
    have b := (hd (r, 0)).hasFDerivAt.comp_hasDerivAt r (line1 r _)
    refine a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hper t))
  have hz : ∀ t, fderiv ℝ G (0, t) (0,1) = 0 := fun t => by
    have a := (hd (0, t)).hasFDerivAt.comp_hasDerivAt t (line2 0 t)
    exact a.unique ((hasDerivAt_const t (G (0,0))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => h0 t))
  have key3 := (intervalIntegral.integral_congr (fun r _ => intervalIntegral.integral_congr
    (fun t _ => (e (r,t)).symm))).trans key2
  simpa only [hq, hper, hz, map_zero, sub_self, zero_add, intervalIntegral.integral_zero, sub_zero, B_apply] using key3

lemma bdry (G : ℝ × ℝ → E) (hG : ContDiff ℝ 2 G) (s : ℝ) (w : E) (hw : w ∈ S3)
    (h : ∀ t, G (Real.pi/2, t) = hopfAction s t w) :
    ∫ t in (0:ℝ)..(2*Real.pi), omega (G (Real.pi/2,t)) (fderiv ℝ G (Real.pi/2,t) (0,1)) = 2*Real.pi*s := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have : ∀ t, omega (G (Real.pi/2,t)) (fderiv ℝ G (Real.pi/2,t) (0,1)) = s := fun t => by
    have a := (hd (Real.pi/2, t)).hasFDerivAt.comp_hasDerivAt t (line2 _ t)
    have b := a.unique ((hopf_deriv s t w).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => h t))
    have hm : realInner _ _ = 1 := hopf_mem s t w hw
    rw [b, h, om_anti, om_hopf, hm]; ring
  simp [this]

noncomputable def γ (x : ℝ × ℝ) : E :=
  (((Real.sin x.1 : ℝ) : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I), ((Real.cos x.1 : ℝ) : ℂ))

lemma γ_smooth : ContDiff ℝ 2 γ := by
  have h1 : ContDiff ℝ 2 (fun x : ℝ × ℝ => ((Real.sin x.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)
  have h2 : ContDiff ℝ 2 (fun x : ℝ × ℝ => ((Real.cos x.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)
  have h3 : ContDiff ℝ 2 (fun x : ℝ × ℝ => (x.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (h1.mul (h3.mul contDiff_const).cexp).prodMk h2

lemma γ_mem (x : ℝ × ℝ) : γ x ∈ S3 := by
  change realInner _ _ = 1
  rw [ri]
  simp only [γ, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (Real.sin x.1)^2 * Real.sin_sq_add_cos_sq x.2 + Real.sin_sq_add_cos_sq x.1

noncomputable def Rl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ realInner (by intros; simp only [ri, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]; ring)
    (by intros; simp [ri]; ring)
    (by intros; simp only [ri, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]; ring)
    (by intros; simp [ri]; ring)

noncomputable def R : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ Rl)

lemma γ_tan (x e : ℝ × ℝ) : fderiv ℝ γ x e ∈ tangentS3 (γ x) := by
  have hd := (γ_smooth.differentiable (by norm_num) x).hasFDerivAt
  have a := R.hasFDerivAt_of_bilinear hd hd
  have b := a.unique ((hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => γ_mem t))
  have c : realInner (γ x) (fderiv ℝ γ x e) + realInner (fderiv ℝ γ x e) (γ x) = 0 :=
    DFunLike.congr_fun b e
  change realInner _ _ = 0
  rw [ri] at c ⊢
  rw [ri] at c
  linarith

lemma γ_end (t : ℝ) : γ (Real.pi/2, t) = hopfAction 1 t (1, 0) := by
  simp [γ, hopfAction]

lemma one_mem : ((1, 0) : E) ∈ S3 := by
  change realInner _ _ = 1
  simp [ri]

lemma part2 (U : Set E) (f : E → E) (hU : IsOpen U) (hS : S3 ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (hm : ∀ z ∈ S3, f z ∈ S3)
    (he : ∀ z ∈ S3, ∀ θ : ℝ, f (hopfAction (-1) θ z) = hopfAction 1 θ (f z))
    (hp : PreservesReducedOmega f) : False := by
  have hfa : ∀ x, ContDiffAt ℝ 2 f (γ x) := fun x => hf.contDiffAt (hU.mem_nhds (hS (γ_mem x)))
  have hF : ContDiff ℝ 2 (fun x => f (γ x)) :=
    contDiff_iff_contDiffAt.2 fun x => (hfa x).comp x γ_smooth.contDiffAt
  have hper : ∀ r, γ (r, 2 * Real.pi) = γ (r, 0) := fun r => by
    simp [γ, Complex.exp_two_pi_mul_I]
  have h0 : ∀ t, γ (0, t) = γ (0, 0) := fun t => by simp [γ]
  have s1 := stokes γ γ_smooth hper h0
  have s2 := stokes _ hF (fun r => congrArg f (hper r)) (fun t => congrArg f (h0 t))
  rw [bdry γ γ_smooth 1 _ one_mem γ_end] at s1
  rw [bdry _ hF (-1) (f (1,0)) (hm _ one_mem) (fun t => by
    have h := he _ one_mem (-t)
    simp only [γ_end]
    simpa [hopfAction] using h)] at s2
  have hD : ∀ x e, fderiv ℝ (fun x => f (γ x)) x e = fderiv ℝ f (γ x) (fderiv ℝ γ x e) := fun x e => by
    have := fderiv_comp x ((hfa x).differentiableAt (by norm_num)) (γ_smooth.differentiable (by norm_num) x)
    exact DFunLike.congr_fun this e
  simp only [hD, hp _ (γ_mem _) _ (γ_tan _ _) _ (γ_tan _ _)] at s2
  have := Real.pi_pos
  linarith

lemma ker (s : ℝ) (hs : s = 1 ∨ s = -1) (z : E) (hz : z ∈ S3) (v : E) (hv : v ∈ tangentS3 z)
    (h : ∀ w ∈ tangentS3 z, omega v w = 0) : ∃ c : ℝ, v = c • hopfVec s z := by
  have hz' : realInner z z = 1 := hz
  have E0 : realInner z v = 0 := hv
  have E1 := h (⟨-z.2.re, z.2.im⟩, ⟨z.1.re, -z.1.im⟩) (by
    change realInner _ _ = 0
    simp only [ri]; ring)
  have E2 := h (⟨-z.2.im, -z.2.re⟩, ⟨z.1.im, z.1.re⟩) (by
    change realInner _ _ = 0
    simp only [ri]; ring)
  obtain ⟨⟨a, b⟩, ⟨p, q⟩⟩ := z
  obtain ⟨⟨x, y⟩, ⟨m, n⟩⟩ := v
  simp only [ri, om] at hz' E0 E1 E2
  refine ⟨s * (-b*x + a*y - q*m + p*n), ?_⟩
  rcases hs with rfl | rfl <;> refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp only [hopfVec, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · linear_combination a*E0 + q*E1 - p*E2 - x*hz'
  · linear_combination b*E0 + p*E1 + q*E2 - y*hz'
  · linear_combination p*E0 - b*E1 + a*E2 - m*hz'
  · linear_combination q*E0 - a*E1 - b*E2 - n*hz'
  · linear_combination a*E0 + q*E1 - p*E2 - x*hz'
  · linear_combination b*E0 + p*E1 + q*E2 - y*hz'
  · linear_combination p*E0 - b*E1 + a*E2 - m*hz'
  · linear_combination q*E0 - a*E1 - b*E2 - n*hz'

noncomputable def cj : E ≃L[ℝ] E := Complex.conjCLE.prodCongr Complex.conjCLE

lemma cj_apply (z : E) : cj z = (starRingEnd ℂ z.1, starRingEnd ℂ z.2) := rfl

end OMA_Helpers

open OMA.S_mo_261181 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_261181.main := by
  refine ⟨fun s hs z hz => ⟨fun θ => hopf_mem s θ z hz, ?_, ?_, fun v hv => ⟨ker s hs z hz v hv, ?_⟩,
    om_hopf s z⟩, part2, ⟨id, contDiff_id, Function.bijective_id, fun z hz => hz, fun _ _ _ => rfl, ?_⟩,
    ⟨cj, cj.contDiff, cj.bijective, ?_, ?_, ?_⟩⟩
  · have := hopf_deriv s 0 z
    have e : hopfAction s 0 z = z := by simp [hopfAction]
    rwa [e] at this
  · change realInner _ _ = 0
    simp [ri, hopfVec]; ring
  · rintro ⟨c, rfl⟩ w hw
    have hw' : realInner z w = 0 := hw
    have h1 := om_hopf s z w
    rw [hw', mul_zero] at h1
    have h2 : omega (c • hopfVec s z) w = c * omega (hopfVec s z) w := by
      simp only [om, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
    rw [h2, h1, mul_zero]
  · intro z _ u _ v _
    simp
  · intro z hz
    have hz' : realInner z z = 1 := hz
    change realInner _ _ = 1
    rw [ri] at *
    simpa [cj_apply] using hz'
  · intro z _ θ
    simp [cj_apply, hopfAction, ← Complex.exp_conj]
  · intro z _ u _ v _
    rw [cj.fderiv]
    simp [cj_apply, om]; ring
