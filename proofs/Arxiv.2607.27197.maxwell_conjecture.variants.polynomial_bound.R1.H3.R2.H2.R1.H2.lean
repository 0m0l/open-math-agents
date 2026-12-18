import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2_H2_R1
import Mathlib

/-!
Clearing the Coulomb denominators turns the charge sites into simple zeros.
A smooth interpolation to a radial map preserves the zeros and makes the
localized Jacobian integral a boundary flux with known signed count.
-/


noncomputable section

namespace OMA.MaxwellBalance

open Arxiv.«2607.27197» Set Filter MeasureTheory InnerProductSpace
open scoped Topology BigOperators ContDiff Gradient RealInnerProductSpace
open ContinuousLinearMap (proj)

private abbrev X := Fin 3 → ℝ
private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev e (i : Fin 3) : X := Pi.single i 1

private abbrev jac (f : X → X) (x : X) (i j : Fin 3) : ℝ := fderiv ℝ f x (e j) i
private abbrev snd (f : X → X) (x : X) (i j k : Fin 3) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (e k) (e j) i

private lemma det_coordinates (L : X →L[ℝ] X) :
    L.det = (Matrix.of fun i j : Fin 3 => L (e j) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
  rfl

private lemma cont_det {f : X → X} (hf : ContDiff ℝ 1 f) :
    Continuous (fun x => (fderiv ℝ f x).det) :=
  ContinuousLinearMap.continuous_det.comp (contDiff_one_iff_fderiv.mp hf).2

/-- The first row of the cofactor matrix, multiplied by the first component. -/
private def flux (f : X → X) (i : Fin 3) (x : X) : ℝ :=
  f x 0 * ![jac f x 1 1 * jac f x 2 2 - jac f x 1 2 * jac f x 2 1,
    jac f x 1 2 * jac f x 2 0 - jac f x 1 0 * jac f x 2 2,
    jac f x 1 0 * jac f x 2 1 - jac f x 1 1 * jac f x 2 0] i

private lemma cont_flux {f : X → X} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (flux f i) := by
  have h := (contDiff_one_iff_fderiv.mp hf).2
  have hJ (i j : Fin 3) : Continuous (fun x => jac f x i j) :=
    (continuous_apply i).comp ((ContinuousLinearMap.apply ℝ _ (e j)).continuous.comp h)
  have hF : Continuous (fun x => f x 0) := (continuous_apply 0).comp hf.continuous
  fin_cases i
  all_goals exact hF.mul ((hJ _ _ |>.mul (hJ _ _)).sub (hJ _ _ |>.mul (hJ _ _)))

private lemma jac_deriv {f : X → X} {x : X} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    HasFDerivAt (fun y => jac f y i j)
      ((proj i).comp ((ContinuousLinearMap.apply ℝ X (e j)).comp (fderiv ℝ (fderiv ℝ f) x))) x := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (proj i).hasFDerivAt.comp x
    ((ContinuousLinearMap.apply ℝ X (e j)).hasFDerivAt.comp x h.hasFDerivAt)

private lemma flux_deriv {f : X → X} {x : X} (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (flux f i) x := by
  have hJ (i j : Fin 3) := (jac_deriv hf i j).differentiableAt
  have hF : DifferentiableAt ℝ (fun y => f y 0) x :=
    (proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).differentiableAt.comp x
      (hf.differentiableAt (by decide))
  fin_cases i
  all_goals exact hF.mul ((hJ _ _ |>.mul (hJ _ _)).sub (hJ _ _ |>.mul (hJ _ _)))

private lemma divergence_flux {f : X → X} {x : X} (hf : ContDiffAt ℝ 2 f x) :
    (∑ i, fderiv ℝ (flux f i) x (e i)) = (fderiv ℝ f x).det := by
  have hF : HasFDerivAt (fun y => f y 0) ((proj 0).comp (fderiv ℝ f x)) x :=
    (proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp x
      (hf.differentiableAt (by decide)).hasFDerivAt
  have hflux (i a b c d : Fin 3) :
      fderiv ℝ (fun y => f y 0 * (jac f y 1 a * jac f y 2 b - jac f y 1 c * jac f y 2 d)) x (e i) =
        jac f x 0 i * (jac f x 1 a * jac f x 2 b - jac f x 1 c * jac f x 2 d) +
        f x 0 * (snd f x 1 a i * jac f x 2 b + jac f x 1 a * snd f x 2 b i -
          (snd f x 1 c i * jac f x 2 d + jac f x 1 c * snd f x 2 d i)) := by
    have hd := (hF.fun_mul (((jac_deriv hf 1 a).fun_mul (jac_deriv hf 2 b)).fun_sub
      ((jac_deriv hf 1 c).fun_mul (jac_deriv hf 2 d)))).fderiv
    rw [hd]
    simp only [add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    ring
  have hsym (i j k : Fin 3) : snd f x i j k = snd f x i k j :=
    congrFun (hf.isSymmSndFDerivAt (by simp) (e k) (e j)) i
  rw [Fin.sum_univ_three, det_coordinates, Matrix.det_fin_three]
  change fderiv ℝ (fun y => f y 0 * (jac f y 1 1 * jac f y 2 2 - jac f y 1 2 * jac f y 2 1)) x (e 0) +
    fderiv ℝ (fun y => f y 0 * (jac f y 1 2 * jac f y 2 0 - jac f y 1 0 * jac f y 2 2)) x (e 1) +
    fderiv ℝ (fun y => f y 0 * (jac f y 1 0 * jac f y 2 1 - jac f y 1 1 * jac f y 2 0)) x (e 2) = _
  rw [hflux, hflux, hflux, hsym 1 1 0, hsym 1 2 0, hsym 1 2 1,
    hsym 2 1 0, hsym 2 2 0, hsym 2 2 1]
  simp only [Matrix.of_apply]
  ring

private lemma jac_integral_boundary {f g : X → X} {a b : X} (hab : a ≤ b)
    {s : Set X} (hs : s.Countable)
    (hf : ContDiff ℝ 1 f)
    (hf₂ : ∀ x ∉ s, ContDiffAt ℝ 2 f x) (hg₂ : ContDiff ℝ 2 g)
    (he : ∀ (i : Fin 3) (x : X), x i = a i ∨ x i = b i → f =ᶠ[𝓝 x] g) :
    (∫ x in Icc a b, (fderiv ℝ f x).det) = ∫ x in Icc a b, (fderiv ℝ g x).det := by
  classical
  let deriv (h : X → X) (i : Fin 3) (x : X) : X →L[ℝ] ℝ :=
    if x ∈ s then ((fderiv ℝ h x).det / 3) • proj i else fderiv ℝ (flux h i) x
  have hdiv (h : X → X) (hh : ∀ x ∉ s, ContDiffAt ℝ 2 h x) (x : X) :
      (∑ i : Fin 3, deriv h i x (e i)) = (fderiv ℝ h x).det := by
    by_cases hx : x ∈ s
    · simp [deriv, hx, e, smul_eq_mul]
      ring
    · simp only [deriv, if_neg hx]
      exact divergence_flux (hh x hx)
  have hint (h : X → X) (hh : ContDiff ℝ 1 h)
      (hh₂ : ∀ x ∉ s, ContDiffAt ℝ 2 h x) :=
    integral_divergence_of_hasFDerivAt_off_countable' a b hab (flux h) (deriv h) s hs
      (fun i => (cont_flux hh i).continuousOn)
      (fun x hx i => by
        rw [show deriv h i x = fderiv ℝ (flux h i) x from if_neg hx.2]
        exact (flux_deriv (hh₂ x hx.2) i).hasFDerivAt)
      (by
        simp_rw [hdiv h hh₂]
        exact (cont_det hh).continuousOn.integrableOn_compact isCompact_Icc)
  have hfI := hint f hf hf₂
  have hgI := hint g (hg₂.of_le (by decide)) (fun x _ => hg₂.contDiffAt)
  simp_rw [hdiv f hf₂] at hfI
  simp_rw [hdiv g (fun x _ => hg₂.contDiffAt)] at hgI
  rw [hfI, hgI]
  have hx (i : Fin 3) (x : X) (h : x i = a i ∨ x i = b i) : flux f i x = flux g i x := by
    have H := he i x h
    simp only [flux, jac, H.eq_of_nhds, H.fderiv_eq]
  congr 1
  funext i
  congr 1
  · congr 1
    funext y
    exact hx i _ (Or.inr (Fin.insertNth_apply_same _ _ _))
  · congr 1
    funext y
    exact hx i _ (Or.inl (Fin.insertNth_apply_same _ _ _))

private abbrev zeros (f : X → X) : Set X := {x | f x = 0}

private lemma sign_of_mul_pos {u v : ℝ} (h : 0 < u * v) :
    Real.sign u = Real.sign v := by
  rcases mul_pos_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [Real.sign_of_pos hu, Real.sign_of_pos hv]
  · rw [Real.sign_of_neg hu, Real.sign_of_neg hv]

private lemma sign_mul_abs {u : ℝ} (hu : u ≠ 0) : Real.sign u * |u| = u := by
  rcases hu.lt_or_gt with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, neg_mul, one_mul, neg_neg]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma local_chart {f : X → X} {z : X} (hf : ContDiff ℝ 1 f)
    (hz : (fderiv ℝ f z).det ≠ 0) :
    ∃ c : OpenPartialHomeomorph X X, (c : X → X) = f ∧ z ∈ c.source := by
  let L : X ≃ₗ[ℝ] X := (fderiv ℝ f z).toLinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hz)
  let A := L.toContinuousLinearEquiv
  have he : (A : X →L[ℝ] X) = fderiv ℝ f z := by
    ext x
    simp [A, L]
  have h : HasStrictFDerivAt f (A : X →L[ℝ] X) z := by
    rw [he]
    exact hf.contDiffAt.hasStrictFDerivAt (by decide)
  exact ⟨h.toOpenPartialHomeomorph f, h.toOpenPartialHomeomorph_coe,
    h.mem_toOpenPartialHomeomorph_source⟩

private lemma finite_zeros {f : X → X} {K : Set X} (hK : IsCompact K)
    (hf : ContDiff ℝ 1 f) (hin : zeros f ⊆ K) (hr : ∀ z ∈ zeros f, (fderiv ℝ f z).det ≠ 0) :
    (zeros f).Finite := by
  have hclosed : IsClosed (zeros f) := isClosed_singleton.preimage hf.continuous
  have hc : IsCompact (zeros f) := hK.of_isClosed_subset hclosed hin
  apply hc.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  obtain ⟨c, hc, hzc⟩ := local_chart hf (hr z hz)
  refine ⟨c.source, c.open_source, ?_⟩
  ext x
  constructor
  · rintro ⟨hxc, hxf⟩
    apply mem_singleton_iff.mpr
    apply c.injOn hxc hzc
    change f x = 0 at hxf
    change f z = 0 at hz
    rw [show c x = f x from congrFun hc x, show c z = f z from congrFun hc z, hxf, hz]
  · rintro rfl
    exact ⟨hzc, hz⟩

/-- A weight supported sufficiently close to zero receives one signed contribution
from each simple zero, by change of variables in disjoint inverse charts. -/
private lemma localized_count {f : X → X} {K : Set X} (hK : IsCompact K)
    (hf : ContDiff ℝ 1 f) (hin : zeros f ⊆ interior K)
    (hr : ∀ z ∈ zeros f, (fderiv ℝ f z).det ≠ 0) [Fintype (zeros f)] :
    ∃ r : ℝ, 0 < r ∧ ∀ w : X → ℝ, Continuous w →
      Function.support w ⊆ Metric.ball 0 r →
      (∫ x in K, (fderiv ℝ f x).det * w (f x)) =
        (∑ z : zeros f, Real.sign (fderiv ℝ f z).det) * ∫ y, w y := by
  classical
  have hfin : (zeros f).Finite := Set.toFinite _
  obtain ⟨W, hW, hWd⟩ := hfin.t2_separation
  choose c hc hcz using fun z : zeros f => local_chart hf (hr z z.property)
  let U (z : zeros f) :=
    ((W z ∩ (c z).source) ∩ interior K) ∩ {x | 0 < (fderiv ℝ f x).det * (fderiv ℝ f z).det}
  have hUo (z : zeros f) : IsOpen (U z) :=
    (((hW z).2.inter (c z).open_source).inter isOpen_interior).inter
      (isOpen_lt continuous_const ((cont_det hf).mul continuous_const))
  have hzU (z : zeros f) : (z : X) ∈ U z :=
    ⟨⟨⟨(hW z).1, hcz z⟩, hin z.property⟩, mul_self_pos.mpr (hr z z.property)⟩
  have hUK (z : zeros f) : U z ⊆ K := fun _ hx => interior_subset hx.1.2
  have hUS (z : zeros f) : U z ⊆ (c z).source := fun _ hx => hx.1.1.2
  have hUi (z : zeros f) : InjOn f (U z) := by
    rw [← hc z]
    exact (c z).injOn.mono (hUS z)
  have hUopen (z : zeros f) : IsOpen (f '' U z) := by
    rw [← hc z]
    exact (c z).isOpen_image_of_subset_source (hUo z) (hUS z)
  have hUd : Pairwise (fun z z' => Disjoint (U z) (U z')) := by
    intro z z' hn
    apply (hWd z.property z'.property (fun h => hn (Subtype.ext h))).mono
    · exact fun _ hx => hx.1.1.1
    · exact fun _ hx => hx.1.1.1
  let V := ⋃ z, U z
  have hVo : IsOpen V := isOpen_iUnion hUo
  have hVK : V ⊆ K := iUnion_subset hUK
  have hBad : IsCompact (f '' (K \ V)) :=
    (hK.diff hVo).image hf.continuous
  have h0Bad : (0 : X) ∉ f '' (K \ V) := by
    rintro ⟨x, hx, hfx⟩
    exact hx.2 (mem_iUnion.mpr ⟨⟨x, hfx⟩, hzU ⟨x, hfx⟩⟩)
  have h0Img (z : zeros f) : (0 : X) ∈ f '' U z := ⟨z, hzU z, z.property⟩
  have hn : (f '' (K \ V))ᶜ ∩ (⋂ z : zeros f, f '' U z) ∈ 𝓝 (0 : X) := by
    apply inter_mem (hBad.isClosed.isOpen_compl.mem_nhds h0Bad)
    exact (isOpen_iInter_of_finite hUopen).mem_nhds (mem_iInter.mpr h0Img)
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, hr0, ?_⟩
  intro w hw hws
  let H : X → ℝ := fun x => (fderiv ℝ f x).det * w (f x)
  have hInt : IntegrableOn H K :=
    ((cont_det hf).mul (hw.comp hf.continuous)).continuousOn.integrableOn_compact hK
  change (∫ x in K, H x) = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.isClosed.measurableSet hVK
    (f := H) (fun x hx => by
      have hw0 : w (f x) = 0 := by
        by_contra hn
        exact (hball (hws hn)).1 ⟨x, hx, rfl⟩
      simp [H, hw0])]
  rw [integral_iUnion_fintype (fun z => (hUo z).measurableSet) hUd
    (fun z => hInt.mono_set (hUK z)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  have hsub : Metric.ball (0 : X) r ⊆ f '' U z :=
    fun _ hx => (mem_iInter.mp (hball hx).2) z
  have hIw : (∫ y in f '' U z, w y) = ∫ y, w y := by
    calc
      _ = ∫ y in univ, w y := by
        symm
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
          (subset_univ _) (fun y hy => by
            by_contra hn
            exact hy.2 (hsub (hws hn)))
      _ = _ := setIntegral_univ
  rw [← hIw, integral_image_eq_integral_abs_det_fderiv_smul volume (hUo z).measurableSet
    (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) (hUi z),
    ← integral_const_mul]
  apply setIntegral_congr_fun (hUo z).measurableSet
  intro x hx
  have hs : Real.sign (fderiv ℝ f x).det = Real.sign (fderiv ℝ f z).det := sign_of_mul_pos hx.2
  have hne : (fderiv ℝ f x).det ≠ 0 := left_ne_zero_of_mul (ne_of_gt hx.2)
  change (fderiv ℝ f x).det * w (f x) = Real.sign (fderiv ℝ f z).det * (|(fderiv ℝ f x).det| * w (f x))
  rw [← hs, ← mul_assoc, sign_mul_abs hne]


private def primitive (b : ContDiffBump (0 : ℝ)) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, b u

private lemma primitive_deriv (b : ContDiffBump (0 : ℝ)) (t : ℝ) :
    HasDerivAt (primitive b) (b t) t :=
  intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable _ _)
    b.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter b.continuous.continuousAt

private lemma primitive_smooth (b : ContDiffBump (0 : ℝ)) : ContDiff ℝ 2 (primitive b) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by decide, contDiff_succ_iff_deriv]
  refine ⟨fun x => (primitive_deriv b x).differentiableAt, by simp, ?_⟩
  have he : deriv (primitive b) = b := funext fun x => (primitive_deriv b x).deriv
  rw [he]
  exact b.contDiff

private def saturation (b : ContDiffBump (0 : ℝ)) (y : X) : X :=
  fun i => primitive b (y i)

private def weight (b : ContDiffBump (0 : ℝ)) (y : X) : ℝ :=
  ∏ i : Fin 3, b (y i)

private lemma saturation_smooth (b : ContDiffBump (0 : ℝ)) : ContDiff ℝ 2 (saturation b) :=
  contDiff_pi.mpr fun i => (primitive_smooth b).comp
    ((proj i : X →L[ℝ] ℝ).contDiff)

private lemma saturation_det (b : ContDiffBump (0 : ℝ)) (y : X) :
    (fderiv ℝ (saturation b) y).det = weight b y := by
  let L : X →L[ℝ] X := ContinuousLinearMap.pi fun i => b (y i) • proj i
  have hd : HasFDerivAt (saturation b) L y := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact (primitive_deriv b (y i)).comp_hasFDerivAt y (proj i : X →L[ℝ] ℝ).hasFDerivAt
  have he : (Matrix.of fun i j : Fin 3 => L (e j) i) = Matrix.diagonal (fun i => b (y i)) := by
    ext i j
    by_cases h : j = i
    · subst j
      simp [L, e]
    · have h' : i ≠ j := Ne.symm h
      simp [L, e, Pi.single_eq_of_ne h', Matrix.diagonal_apply_ne _ h']
  rw [hd.fderiv, det_coordinates, he, Matrix.det_diagonal]
  rfl

private lemma weight_cont (b : ContDiffBump (0 : ℝ)) : Continuous (weight b) :=
  continuous_finsetProd _ fun i _ => b.continuous.comp (continuous_apply i)

private lemma weight_support (b : ContDiffBump (0 : ℝ)) :
    Function.support (weight b) ⊆ Metric.ball (0 : X) b.rOut := by
  intro y hy
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff b.rOut_pos]
  intro i
  by_contra! h
  have hz : b (y i) = 0 := b.zero_of_le_dist (by rwa [dist_zero_right])
  exact hy (Finset.prod_eq_zero (Finset.mem_univ i) hz)

private lemma weight_integral_pos (b : ContDiffBump (0 : ℝ)) : 0 < ∫ y, weight b y := by
  have hc : HasCompactSupport (weight b) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) b.rOut)
      ((weight_support b).trans Metric.ball_subset_closedBall)
  apply integral_pos_of_integrable_nonneg_nonzero (weight_cont b)
    ((weight_cont b).integrable_of_hasCompactSupport hc)
    (fun y => Finset.prod_nonneg fun i _ => b.nonneg (x := y i)) (x := 0)
  have h : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  simp [weight, h]

private lemma saturation_comp_det (b : ContDiffBump (0 : ℝ)) {f : X → X}
    (hf : ContDiff ℝ 1 f) (x : X) :
    (fderiv ℝ (saturation b ∘ f) x).det = (fderiv ℝ f x).det * weight b (f x) := by
  have h : fderiv ℝ (saturation b ∘ f) x = (fderiv ℝ (saturation b) (f x)).comp (fderiv ℝ f x) :=
    fderiv_comp x ((saturation_smooth b).differentiable (by decide) (f x))
      (hf.differentiable one_ne_zero x)
  rw [h]
  change ((fderiv ℝ (saturation b) (f x)).toLinearMap.comp (fderiv ℝ f x).toLinearMap).det = _
  rw [LinearMap.det_comp, mul_comm]
  exact congrArg (fun t => (fderiv ℝ f x).det * t) (saturation_det b (f x))

/-- The signed Jacobian count agrees with the radial map when the fields agree
near the faces of the bounding box. -/
private lemma radial_degree {f : X → X} {R Q : ℝ} (hR : 0 < R) (hQ : Q ≠ 0)
    (hf : ContDiff ℝ 1 f) {s : Set X} (hs : s.Countable)
    (hf₂ : ∀ x ∉ s, ContDiffAt ℝ 2 f x)
    (hzero : ∀ x ∈ zeros f, ‖x‖ < R)
    (hr : ∀ z ∈ zeros f, (fderiv ℝ f z).det ≠ 0)
    (hb : ∀ x : X, R ≤ ‖x‖ → f =ᶠ[𝓝 x] fun y => Q • y) :
    ∃ hfin : (zeros f).Finite, |∑ z ∈ hfin.toFinset, Real.sign (fderiv ℝ f z).det| = 1 := by
  classical
  let lo : X := fun _ => -R
  let hi : X := fun _ => R
  let K := Icc lo hi
  let g : X → X := fun y => Q • y
  have hK : IsCompact K := isCompact_Icc
  have hlohi : lo ≤ hi := fun _ => by dsimp [lo, hi]; linarith
  have hball : Metric.ball (0 : X) R ⊆ K := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR] at hx
    have H (i : Fin 3) : |x i| < R := by simpa [Real.norm_eq_abs] using hx i
    exact ⟨fun i => (abs_lt.mp (H i)).1.le, fun i => (abs_lt.mp (H i)).2.le⟩
  have hint : zeros f ⊆ interior K := fun x hx =>
    interior_maximal hball Metric.isOpen_ball (by simpa [Metric.mem_ball, dist_zero_right] using hzero x hx)
  have hgzero (x : X) : x ∈ zeros g ↔ x = 0 := by
    change Q • x = 0 ↔ x = 0
    simp [hQ]
  have hgint : zeros g ⊆ interior K := by
    intro x hx
    rw [hgzero x] at hx
    subst x
    exact (interior_maximal hball Metric.isOpen_ball) (Metric.mem_ball_self hR)
  have hg : ContDiff ℝ 2 g := (contDiff_id (𝕜 := ℝ) (E := X)).const_smul Q
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by decide)
  have hgdet (x : X) : (fderiv ℝ g x).det = Q ^ 3 := by
    have hd : HasFDerivAt g (Q • ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).const_smul Q
    rw [hd.fderiv]
    change (Q • (LinearMap.id : X →ₗ[ℝ] X)).det = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    simp
  have hgReg (z : X) (_ : z ∈ zeros g) : (fderiv ℝ g z).det ≠ 0 := by
    rw [hgdet]
    exact pow_ne_zero _ hQ
  have hfin := finite_zeros hK hf (hint.trans interior_subset) hr
  have hgfin := finite_zeros hK hg₁ (hgint.trans interior_subset) hgReg
  let : Fintype (zeros f) := hfin.fintype
  let : Fintype (zeros g) := hgfin.fintype
  obtain ⟨r, hrp, hrw⟩ := localized_count hK hf hint hr
  obtain ⟨t, htp, htw⟩ := localized_count hK hg₁ hgint hgReg
  let d := min r t
  have hd : 0 < d := lt_min hrp htp
  let b : ContDiffBump (0 : ℝ) := ⟨d/2, d, by positivity, by linarith⟩
  have hsupport := weight_support b
  have hfr := hrw (weight b) (weight_cont b)
    (hsupport.trans (Metric.ball_subset_ball (min_le_left r t)))
  have hgr := htw (weight b) (weight_cont b)
    (hsupport.trans (Metric.ball_subset_ball (min_le_right r t)))
  have hb' (i : Fin 3) (x : X) (hx : x i = lo i ∨ x i = hi i) :
      f =ᶠ[𝓝 x] g := by
    apply hb
    have hxi : ‖x i‖ = R := by
      rcases hx with h | h <;> rw [h] <;> simp [lo, hi, Real.norm_eq_abs, abs_of_pos hR]
    rw [← hxi]
    exact norm_le_pi_norm x i
  have hI := jac_integral_boundary hlohi hs
    (((saturation_smooth b).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp hf)
    (fun x hx => (saturation_smooth b).contDiffAt.comp x (hf₂ x hx))
    ((saturation_smooth b).comp hg)
    (fun i x hx => (hb' i x hx).fun_comp (saturation b))
  simp_rw [saturation_comp_det b hf, saturation_comp_det b hg₁] at hI
  rw [hfr, hgr] at hI
  have hS := mul_right_cancel₀ (weight_integral_pos b).ne' hI
  let z : zeros g := ⟨0, (hgzero 0).mpr rfl⟩
  have hgS : (∑ z' : zeros g, Real.sign (fderiv ℝ g z').det) = Real.sign (Q ^ 3) := by
    rw [Fintype.sum_eq_single z, hgdet]
    intro z' hne
    exact (hne (Subtype.ext ((hgzero z').mp z'.property))).elim
  rw [hgS] at hS
  have hF : (∑ z ∈ hfin.toFinset, Real.sign (fderiv ℝ f z).det) =
      ∑ z : zeros f, Real.sign (fderiv ℝ f z).det :=
    Finset.sum_subtype hfin.toFinset (fun _ => hfin.mem_toFinset)
      (fun z : X => Real.sign (fderiv ℝ f z).det)
  refine ⟨hfin, ?_⟩
  rw [hF, hS]
  rcases Real.sign_apply_eq_of_ne_zero _ (pow_ne_zero 3 hQ) with h | h <;> simp [h]


private def field {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, (p j / ‖x - a j‖ ^ 3) • (x - a j)

/- The single-charge derivative uses the calculation of
Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R1.H3.R2.H1. -/
private lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) ((-q / ‖x-a‖ ^ 3) • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖ ^ 2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have hd : HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
    convert! hs.sqrt (pow_ne_zero 2 hn) using 1
    · funext y
      simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
    · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      field_simp
      norm_num
  have hdist : dist x a ≠ 0 := dist_ne_zero.mpr h
  convert! ((hasDerivAt_inv hdist).comp_hasFDerivAt x hd).const_mul q using 1
  rw [smul_smul, smul_smul, dist_eq_norm]
  congr 1
  field_simp

private lemma gradient_eq_field {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∉ range a) : ∇ (potential q a) x = field (fun j => -q j) a x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient]
  have h : ∀ j, x ≠ a j := fun j he => hx ⟨j, he.symm⟩
  unfold potential
  rw [(HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (h j))).fderiv, field, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

private lemma field_smooth {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∉ range a) : ContDiffAt ℝ 1 (field p a) x := by
  unfold field
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hne : x - a j ≠ 0 := sub_ne_zero.mpr (fun he => hx ⟨j, he.symm⟩)
  have hnorm := (hs.norm ℝ hne).pow 3
  exact (contDiffAt_const.div hnorm (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne))).smul hs

private lemma away_nhds {n : ℕ} {a : Fin n → E} {x : E} (hx : x ∉ range a) :
    ∀ᶠ y in 𝓝 x, y ∉ range a :=
  (Set.finite_range a).isClosed.isOpen_compl.mem_nhds hx

private lemma gradient_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∉ range a) : ContDiffAt ℝ 1 (gradient (potential q a)) x := by
  apply (field_smooth (fun j => -q j) a hx).congr_of_eventuallyEq
  exact (away_nhds hx).mono (fun y hy => gradient_eq_field q a hy)

private lemma gradient_deriv_injective {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} (hx : x ∉ range a) (hnd : HasNondegenerateHessianAt (potential q a) x) :
    Function.Injective (fderiv ℝ (gradient (potential q a)) x) := by
  let G := gradient (potential q a)
  have hF : fderiv ℝ (fderiv ℝ (potential q a)) x =
      (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ G x) := by
    have hh : fderiv ℝ (potential q a) = (toDual ℝ E) ∘ G := by
      funext y
      exact (toDual_gradient (f := potential q a) (x := y)).symm
    rw [hh]
    exact ((toDual ℝ E).toContinuousLinearEquiv.hasFDerivAt.comp x
      ((gradient_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  apply (LinearMap.ker_eq_bot'.mpr ?_ |> LinearMap.ker_eq_bot.mp :
    Function.Injective (fderiv ℝ G x).toLinearMap)
  intro v hv
  by_contra hn
  obtain ⟨w, hw⟩ := hnd v hn
  apply hw
  change fderiv ℝ G x v = 0 at hv
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hF,
    ContinuousLinearMap.comp_apply, hv, map_zero, zero_apply]

private def cubeDist (a x : E) : ℝ := ‖x-a‖ ^ 3

private lemma cubeDist_smooth (a : E) : ContDiff ℝ 1 (cubeDist a) := by
  have h : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ (3 : ℝ)) := contDiff_norm_rpow (by norm_num)
  have h3 : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ (3 : ℕ)) := by
    simpa only [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) from fun x => Real.rpow_natCast x 3] using h
  exact h3.comp (contDiff_id.sub (contDiff_const (c := a)))

private lemma cubeDist_smooth_off (a x : E) (h : x ≠ a) : ContDiffAt ℝ 2 (cubeDist a) x :=
  ((contDiffAt_id.sub (contDiffAt_const (c := a))).norm ℝ (sub_ne_zero.mpr h)).pow 3

private lemma cubeDist_deriv_site (a : E) : HasFDerivAt (cubeDist a) (0 : E →L[ℝ] ℝ) a := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [cubeDist, sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), sub_zero,
    zero_apply]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have h : ContinuousAt (fun z : E => ‖z-a‖ ^ 2) a := by fun_prop
  filter_upwards [h.eventually_lt (g := fun _ => ε) continuousAt_const (by simpa using hε)] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

private def multiplier {n : ℕ} (a : Fin n → E) (x : E) : ℝ :=
  ∏ j, cubeDist (a j) x

private def coefficient {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) (j : Fin n) (x : E) : ℝ :=
  p j * ∏ k ∈ Finset.univ.erase j, cubeDist (a k) x

private def cleared {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, coefficient p a j x • (x - a j)

private lemma multiplier_pos {n : ℕ} (a : Fin n → E) {x : E} (hx : x ∉ range a) :
    0 < multiplier a x := by
  exact Finset.prod_pos fun j _ => pow_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (fun he => hx ⟨j,he.symm⟩))) 3

private lemma coefficient_smooth {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) (j : Fin n) :
    ContDiff ℝ 1 (coefficient p a j) :=
  contDiff_const.mul (contDiff_prod fun k _ => cubeDist_smooth (a k))

private lemma cleared_smooth {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) :
    ContDiff ℝ 1 (cleared p a) :=
  ContDiff.sum fun j _ => (coefficient_smooth p a j).smul (contDiff_id.sub contDiff_const)

private lemma cleared_smooth_off {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∉ range a) : ContDiffAt ℝ 2 (cleared p a) x := by
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 2 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hc : ContDiffAt ℝ 2 (coefficient p a j) x :=
    (contDiffAt_const (c := p j)).mul
      (contDiffAt_prod fun k _ => cubeDist_smooth_off _ _ (fun he => hx ⟨k, he.symm⟩))
  exact hc.smul hs

private lemma cleared_off_sites {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∉ range a) : cleared p a x = multiplier a x • field p a x := by
  unfold cleared field
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul]
  congr 1
  have hne : cubeDist (a j) x ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (fun he => hx ⟨j,he.symm⟩)))
  rw [coefficient, multiplier, ← Finset.prod_erase_mul _ _ hj]
  change _ = ((_ * cubeDist (a j) x) * (p j / cubeDist (a j) x))
  field_simp

private lemma coefficient_zero {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) {i j : Fin n}
    (h : i ≠ j) : coefficient p a j (a i) = 0 := by
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
  rw [coefficient, Finset.prod_eq_zero hi (by simp [cubeDist]), mul_zero]

private lemma cleared_site {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) (i : Fin n) :
    cleared p a (a i) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [coefficient_zero p a h]

private lemma cleared_site_deriv {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) (i : Fin n) :
    fderiv ℝ (cleared p a) (a i) = coefficient p a i (a i) • ContinuousLinearMap.id ℝ E := by
  let F : Fin n → E → E := fun j x => coefficient p a j x • (x-a j)
  let L : Fin n → (E →L[ℝ] E) :=
    fun j => if i = j then coefficient p a i (a i) • ContinuousLinearMap.id ℝ E else 0
  have hF (j : Fin n) : HasFDerivAt (F j) (L j) (a i) := by
    have hs := (hasFDerivAt_id (𝕜 := ℝ) (a i)).sub_const (a j)
    have hc := ((coefficient_smooth p a j).differentiable one_ne_zero (a i)).hasFDerivAt
    rcases eq_or_ne i j with rfl | h
    · simpa [F, L] using hc.fun_smul hs
    · have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
      let g : E → ℝ := fun x => p j * ∏ k ∈ (Finset.univ.erase j).erase i, cubeDist (a k) x
      have hg : ContDiff ℝ 1 g :=
        contDiff_const.mul (contDiff_prod fun k _ => cubeDist_smooth (a k))
      have hcg : coefficient p a j = fun x => g x * cubeDist (a i) x := by
        funext x
        rw [coefficient, ← Finset.prod_erase_mul _ _ hi]
        exact (mul_assoc _ _ _).symm
      have hz : HasFDerivAt (coefficient p a j) (0 : E →L[ℝ] ℝ) (a i) := by
        rw [hcg]
        simpa [cubeDist] using ((hg.differentiable one_ne_zero (a i)).hasFDerivAt.fun_mul
          (cubeDist_deriv_site (a i)))
      simpa [F, L, h, coefficient_zero p a h] using hz.fun_smul hs
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hF j)).fderiv
  change fderiv ℝ (cleared p a) (a i) = _ at h
  rw [h]
  simp [L]

private lemma cleared_grad_deriv {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∈ equilibria q a) :
    fderiv ℝ (cleared (fun j => -q j) a) x = multiplier a x • fderiv ℝ (gradient (potential q a)) x := by
  have hh : cleared (fun j => -q j) a =ᶠ[𝓝 x] fun y => multiplier a y • ∇ (potential q a) y :=
    (away_nhds hx.1).mono fun y hy => by
      change cleared (fun j => -q j) a y = multiplier a y • ∇ (potential q a) y
      rw [cleared_off_sites _ _ hy, gradient_eq_field q a hy]
  have hm : ContDiff ℝ 1 (multiplier a) := contDiff_prod fun j _ => cubeDist_smooth (a j)
  have hd := ((hm.differentiable one_ne_zero x).hasFDerivAt.fun_smul
    ((gradient_smooth q a hx.1).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [hh.fderiv_eq, hd]
  simp [hx.2]

private def inversion (x : E) : E := (‖x‖ ^ 2)⁻¹ • x

private lemma norm_inversion {x : E} (hx : x ≠ 0) : ‖inversion x‖ = ‖x‖⁻¹ := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [inversion, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

private def scaledDist (y a : E) : ℝ :=
  Real.sqrt (1 - 2 * ⟪y, a⟫_ℝ + ‖y‖ ^ 2 * ‖a‖ ^ 2)

private lemma scaledDist_inversion {x : E} (hx : x ≠ 0) (a : E) :
    ‖x‖ * scaledDist (inversion x) a = ‖x-a‖ := by
  have hn := norm_ne_zero_iff.mpr hx
  have hv : 1 - 2 * ⟪inversion x, a⟫_ℝ + ‖inversion x‖ ^ 2 * ‖a‖ ^ 2 =
      (‖x-a‖ / ‖x‖) ^ 2 := by
    rw [norm_inversion hx, show ⟪inversion x, a⟫_ℝ = (‖x‖ ^ 2)⁻¹ * ⟪x, a⟫_ℝ by
      exact real_inner_smul_left .., div_pow, norm_sub_sq_real]
    field_simp
  rw [scaledDist, hv, Real.sqrt_sq (by positivity)]
  field_simp

private def radialCoefficient {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) (y : E) : ℝ :=
  ∑ j, p j * (∏ k ∈ Finset.univ.erase j, scaledDist y (a k) ^ 3) * (1 - ⟪y, a j⟫_ℝ)

private lemma continuous_radialCoefficient {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) :
    Continuous (radialCoefficient p a) := by
  unfold radialCoefficient
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul _ (by fun_prop)
  apply continuous_const.mul
  apply continuous_finsetProd
  intro k _
  unfold scaledDist
  fun_prop

private lemma radial_pairing {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ≠ 0) :
    ⟪x, cleared p a x⟫_ℝ = ((‖x‖ ^ 3) ^ (n-1) * ‖x‖ ^ 2) * radialCoefficient p a (inversion x) := by
  classical
  have hn := norm_ne_zero_iff.mpr hx
  have hin (j : Fin n) : ⟪x, x-a j⟫_ℝ =
      ‖x‖ ^ 2 * (1 - ⟪inversion x, a j⟫_ℝ) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, inversion, real_inner_smul_left]
    field_simp
  rw [cleared, radialCoefficient, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_smul_right, hin]
  have hp : (∏ k ∈ Finset.univ.erase j, cubeDist (a k) x) =
      (‖x‖ ^ 3) ^ (n-1) * ∏ k ∈ Finset.univ.erase j, scaledDist (inversion x) (a k) ^ 3 := by
    simp only [cubeDist, ← scaledDist_inversion hx, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_erase_of_mem hj, Finset.card_univ, Fintype.card_fin]
  unfold coefficient
  rw [hp]
  ring

private lemma cleared_radial {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E) (hQ : (∑ j, p j) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, R ≤ ‖x‖ → 0 < (∑ j, p j) * ⟪x, cleared p a x⟫_ℝ := by
  let Q : ℝ := ∑ j, p j
  have hc : Continuous (fun y => Q * radialCoefficient p a y) :=
    continuous_const.mul (continuous_radialCoefficient p a)
  have hc0 : radialCoefficient p a 0 = Q := by simp [radialCoefficient, scaledDist, Q]
  have hpos : 0 < Q * radialCoefficient p a 0 := by
    rw [hc0]
    exact mul_self_pos.mpr hQ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hc).mem_nhds hpos)
  refine ⟨r⁻¹ + 1, by positivity, ?_⟩
  intro x hx
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  have hxn : x ≠ 0 := norm_pos_iff.mp hxp
  have hmem : inversion x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_inversion hxn]
    exact (inv_lt_comm₀ hxp hr).mpr (by linarith)
  have h := hball hmem
  change 0 < Q * radialCoefficient p a (inversion x) at h
  change 0 < Q * ⟪x, cleared p a x⟫_ℝ
  rw [radial_pairing p a hxn]
  rw [mul_left_comm]
  exact mul_pos (by positivity) h

/-- Interpolate with the radial map where both fields have the same strict
sign of their radial component. -/
private lemma join_radial {F : E → E} {Q R : ℝ} (hR : 0 < R) (hQ : Q ≠ 0)
    (hout : ∀ x : E, R ≤ ‖x‖ → 0 < Q * ⟪x, F x⟫_ℝ) :
    ∃ G : E → E, (ContDiff ℝ 1 F → ContDiff ℝ 1 G) ∧
      (∀ x, ContDiffAt ℝ 2 F x → ContDiffAt ℝ 2 G x) ∧
      (∀ x, G x = 0 ↔ F x = 0) ∧
      (∀ x, F x = 0 → ‖x‖ < R ∧ G =ᶠ[𝓝 x] F) ∧
      (∀ x, R + 1 < ‖x‖ → G =ᶠ[𝓝 x] fun y => Q • y) := by
  let b : ContDiffBump (0 : E) := ⟨R, R+1, hR, by linarith⟩
  let L : E → E := fun x => Q • x
  let G : E → E := fun x => b x • F x + (1 - b x) • L x
  have hL (m : ℕ∞ω) : ContDiff ℝ m L :=
    (contDiff_id (𝕜 := ℝ) (E := E)).const_smul Q
  have hb₁ : ContDiff ℝ 1 b := b.contDiff (n := 1)
  have hb₂ : ContDiff ℝ 2 b := b.contDiff (n := 2)
  have hnear (x : E) (hx : ‖x‖ < R) : G =ᶠ[𝓝 x] F := by
    have H := b.eventuallyEq_one_of_mem_ball (x := x) (by simpa [b] using hx)
    filter_upwards [H] with y hy
    change b y = 1 at hy
    simp [G, hy]
  have hFar (x : E) (hx : R + 1 < ‖x‖) : G =ᶠ[𝓝 x] L := by
    have H : ∀ᶠ y : E in 𝓝 x, R+1 < ‖y‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    filter_upwards [H] with y hy
    have hz : b y = 0 := b.zero_of_le_dist (by simpa [b, dist_zero_right] using hy.le)
    simp [G, hz]
  refine ⟨G, ?_, ?_, ?_, ?_, hFar⟩
  · intro hF
    exact (hb₁.smul hF).add ((contDiff_const.sub hb₁).smul (hL 1))
  · intro x hF
    exact (hb₂.contDiffAt.smul hF).add
      ((contDiffAt_const.sub hb₂.contDiffAt).smul (hL 2).contDiffAt)
  · intro x
    by_cases h : ‖x‖ < R
    · rw [(hnear x h).eq_of_nhds]
    have hF := hout x (le_of_not_gt h)
    have hL0 : 0 < Q * ⟪x, L x⟫_ℝ := by
      change 0 < Q * ⟪x, Q • x⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hQ) (pow_pos (hR.trans_le (le_of_not_gt h)) 2)
    have hG : 0 < Q * ⟪x, G x⟫_ℝ := by
      change 0 < Q * ⟪x, b x • F x + (1 - b x) • L x⟫_ℝ
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hbb := b.nonneg (x := x)
      have hle := b.le_one (x := x)
      calc
        0 < b x * (Q * ⟪x, F x⟫_ℝ) + (1 - b x) * (Q * ⟪x, L x⟫_ℝ) := by
          rcases eq_or_lt_of_le hbb with hz | hp
          · simpa [← hz] using hL0
          · exact add_pos_of_pos_of_nonneg (mul_pos hp hF)
              (mul_nonneg (sub_nonneg.mpr hle) hL0.le)
        _ = _ := by ring
    constructor
    · intro hz
      simp [hz] at hG
    · intro hz
      simp [hz] at hF
  · intro x hx
    have h : ‖x‖ < R := by
      by_contra! h
      simpa [hx] using hout x h
    exact ⟨h, hnear x h⟩

private abbrev coords : E ≃L[ℝ] X :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private def inCoords (G : E → E) : X → X := coords ∘ G ∘ coords.symm

private lemma norm_coords_le (x : E) : ‖coords x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i => PiLp.norm_apply_le x i)

private lemma det_inCoords {G : E → E} {x : E} (hG : DifferentiableAt ℝ G x) :
    (fderiv ℝ (inCoords G) (coords x)).det = (fderiv ℝ G x).det := by
  have hd : HasFDerivAt (inCoords G)
      (coords.toContinuousLinearMap.comp ((fderiv ℝ G x).comp coords.symm.toContinuousLinearMap))
      (coords x) := by
    have H := hG.hasFDerivAt
    rw [← coords.symm_apply_apply x] at H
    exact coords.hasFDerivAt.comp (coords x) (H.comp (coords x) coords.symm.hasFDerivAt)
  rw [hd.fderiv]
  exact LinearMap.det_conj (fderiv ℝ G x).toLinearMap coords.toLinearEquiv

private lemma sign_abs_le_one (z : ℝ) : |Real.sign z| ≤ 1 := by
  rcases Real.sign_apply_eq z with h | h | h <;> simp [h]

private lemma site_regular {n : ℕ} (p : Fin n → ℝ) (a : Fin n → E)
    (hp : ∀ j, p j ≠ 0) (ha : Function.Injective a) (i : Fin n) :
    (fderiv ℝ (cleared p a) (a i)).det ≠ 0 := by
  have hc : coefficient p a i (a i) ≠ 0 :=
    mul_ne_zero (hp i) (Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (ha h).symm)))
  rw [cleared_site_deriv]
  change ((coefficient p a i (a i)) • (LinearMap.id : E →ₗ[ℝ] E)).det ≠ 0
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_ne_zero _ hc

private lemma gradient_regular {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∈ equilibria q a) (hnd : HasNondegenerateHessianAt (potential q a) x) :
    (fderiv ℝ (gradient (potential q a)) x).det ≠ 0 := by
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
    (LinearMap.ker_eq_bot.mpr (gradient_deriv_injective q a hx.1 hnd))

private lemma det_cleared_grad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : x ∈ equilibria q a) :
    (fderiv ℝ (cleared (fun j => -q j) a) x).det =
      (multiplier a x) ^ Module.finrank ℝ E * (fderiv ℝ (gradient (potential q a)) x).det := by
  rw [cleared_grad_deriv q a hx]
  exact LinearMap.det_smul _ _

private lemma splitting_signs {α : Type*} (T : Set α) (hT : T.Finite) (d : α → ℝ)
    (hnd : ∀ x ∈ T, d x ≠ 0) :
    let P := {x ∈ T | 0 < d x}
    ∃ hp : P.Finite, ∃ hm : (T \ P).Finite,
      (∑ x ∈ hT.toFinset, Real.sign (d x)) = (hp.toFinset.card : ℝ) - hm.toFinset.card := by
  classical
  let P := {x ∈ T | 0 < d x}
  have hp : P.Finite := hT.subset fun _ hx => hx.1
  have hm : (T \ P).Finite := hT.sdiff
  refine ⟨hp, hm, ?_⟩
  have hU : hT.toFinset = hp.toFinset ∪ hm.toFinset := by
    ext x
    simp only [Finset.mem_union, Finite.mem_toFinset, Set.mem_sdiff]
    exact ⟨fun h => if H : x ∈ P then Or.inl H else Or.inr ⟨h,H⟩,
      fun h => h.elim (fun H => H.1) And.left⟩
  have hdis : Disjoint hp.toFinset hm.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    exact (hm.mem_toFinset.mp h₂).2 (hp.mem_toFinset.mp h₁)
  have hplus (x : α) (hx : x ∈ hp.toFinset) : Real.sign (d x) = 1 :=
    Real.sign_of_pos (hp.mem_toFinset.mp hx).2
  have hminus (x : α) (hx : x ∈ hm.toFinset) : Real.sign (d x) = -1 := by
    obtain ⟨hxT, hxP⟩ := hm.mem_toFinset.mp hx
    apply Real.sign_of_neg
    rcases (hnd x hxT).lt_or_gt with h | h
    · exact h
    · exact (hxP ⟨hxT, h⟩).elim
  calc
    _ = (∑ x ∈ hp.toFinset, Real.sign (d x)) + ∑ x ∈ hm.toFinset, Real.sign (d x) := by
      rw [hU, Finset.sum_union hdis]
    _ = _ := by
      rw [Finset.sum_congr rfl hplus, Finset.sum_congr rfl hminus]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
private theorem balance :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2_H2_R1.H2 := by
  classical
  intro n _hn q a ha hq hnd _hspan htotal
  let p : Fin n → ℝ := fun j => -q j
  let Q : ℝ := ∑ j, p j
  let T := equilibria q a
  let A := range a
  let d : E → ℝ := fun x => (fderiv ℝ (gradient (potential q a)) x).det
  have hQ : Q ≠ 0 := by
    simpa [Q, p, Finset.sum_neg_distrib] using neg_ne_zero.mpr htotal
  have hp : ∀ j, p j ≠ 0 := fun j => neg_ne_zero.mpr (hq j)
  have hdT (x : E) (hx : x ∈ T) : d x ≠ 0 := gradient_regular q a hx (hnd x hx)
  obtain ⟨R, hR, hrad⟩ := cleared_radial p a hQ
  obtain ⟨G, hG₁, hG₂, hGzero, hGnear, hGfar⟩ := join_radial hR hQ hrad
  have hG : ContDiff ℝ 1 G := hG₁ (cleared_smooth p a)
  let f := inCoords G
  have hf : ContDiff ℝ 1 f := coords.contDiff.comp (hG.comp coords.symm.contDiff)
  have hf₂ : ∀ y ∉ coords '' A, ContDiffAt ℝ 2 f y := by
    intro y hy
    have hxa : coords.symm y ∉ range a := fun h => hy ⟨coords.symm y, h, coords.apply_symm_apply y⟩
    exact coords.contDiff.contDiffAt.comp y
      ((hG₂ _ (cleared_smooth_off p a hxa)).comp y coords.symm.contDiff.contDiffAt)
  have hclear (x : E) : cleared p a x = 0 ↔ x ∈ T ∪ A := by
    by_cases h : x ∈ A
    · rcases h with ⟨i, rfl⟩
      exact iff_of_true (cleared_site p a i) (Or.inr (mem_range_self i))
    · rw [cleared_off_sites p a h, smul_eq_zero]
      have hM := (multiplier_pos a h).ne'
      rw [or_iff_right hM, ← gradient_eq_field q a h]
      exact ⟨fun H => Or.inl ⟨h, H⟩, fun H => (H.resolve_right h).2⟩
  have hZ (x : E) : coords x ∈ zeros f ↔ x ∈ T ∪ A := by
    change coords (G (coords.symm (coords x))) = 0 ↔ _
    rw [coords.symm_apply_apply, map_eq_zero_iff _ coords.injective, hGzero, hclear]
  have hfdet (x : E) (hx : x ∈ T ∪ A) :
      (fderiv ℝ f (coords x)).det = (fderiv ℝ (cleared p a) x).det := by
    rw [det_inCoords (hG.differentiable one_ne_zero x),
      (hGnear x ((hclear x).mpr hx)).2.fderiv_eq]
  have hfreg (y : X) (hy : y ∈ zeros f) : (fderiv ℝ f y).det ≠ 0 := by
    let x := coords.symm y
    have hyx : coords x = y := coords.apply_symm_apply y
    have hx : x ∈ T ∪ A := (hZ x).mp (hyx.symm ▸ hy)
    rw [← hyx, hfdet x hx]
    rcases hx with hx | ⟨i, he⟩
    · rw [det_cleared_grad q a hx]
      exact mul_ne_zero (pow_ne_zero _ (multiplier_pos a hx.1).ne') (hdT x hx)
    · rw [← he]
      exact site_regular p a hp ha i
  have hfzero (y : X) (hy : y ∈ zeros f) : ‖y‖ < R+2 := by
    let x := coords.symm y
    have hyx : coords x = y := coords.apply_symm_apply y
    have hx : x ∈ T ∪ A := (hZ x).mp (hyx.symm ▸ hy)
    have hxR := (hGnear x ((hclear x).mpr hx)).1
    have hle : ‖y‖ ≤ ‖x‖ := hyx ▸ norm_coords_le x
    linarith
  have hfb (y : X) (hy : R+2 ≤ ‖y‖) : f =ᶠ[𝓝 y] fun x => Q • x := by
    have hn : ‖y‖ ≤ ‖coords.symm y‖ := by
      simpa only [coords.apply_symm_apply] using norm_coords_le (coords.symm y)
    have hb := (hGfar (coords.symm y) (by linarith)).comp_tendsto
      coords.symm.continuous.continuousAt
    filter_upwards [hb] with x hx
    change G (coords.symm x) = Q • coords.symm x at hx
    change coords (G (coords.symm x)) = Q • x
    rw [hx, map_smul, coords.apply_symm_apply]
  obtain ⟨hfFin, hfSum⟩ := radial_degree (f := f) (by linarith : 0 < R+2) hQ hf
    ((Set.finite_range a).image coords).countable hf₂ hfzero hfreg hfb
  have hfin : (T ∪ A).Finite :=
    hfFin.of_injOn (fun x hx => (hZ x).mpr hx) coords.injective.injOn
  have hT : T.Finite := hfin.subset subset_union_left
  have hA : A.Finite := Set.finite_range a
  have hfinset : hfFin.toFinset = hfin.toFinset.image coords := by
    ext y
    rw [← coords.apply_symm_apply y, Finite.mem_toFinset, Finset.mem_image]
    exact ⟨fun h => ⟨coords.symm y, hfin.mem_toFinset.mpr ((hZ _).mp h), rfl⟩,
      fun ⟨x, hx, he⟩ => coords.injective he ▸ (hZ x).mpr (hfin.mem_toFinset.mp hx)⟩
  rw [hfinset, Finset.sum_image (fun x _ y _ h => coords.injective h)] at hfSum
  have hSum' : |∑ x ∈ hfin.toFinset, Real.sign (fderiv ℝ (cleared p a) x).det| = 1 := by
    convert hfSum using 2
    exact Finset.sum_congr rfl (fun x hx =>
      congrArg Real.sign (hfdet x (hfin.mem_toFinset.mp hx)).symm)
  have hsplit : hfin.toFinset = hT.toFinset ∪ hA.toFinset := by
    ext x
    simp only [Finite.mem_toFinset, Finset.mem_union, Set.mem_union]
  have hdis : Disjoint hT.toFinset hA.toFinset :=
    Finset.disjoint_left.mpr (fun x hx hx' => (hT.mem_toFinset.mp hx).1 (hA.mem_toFinset.mp hx'))
  rw [hsplit, Finset.sum_union hdis] at hSum'
  have hsgn (x : E) (hx : x ∈ hT.toFinset) : Real.sign (fderiv ℝ (cleared p a) x).det = Real.sign (d x) := by
    have hxT := hT.mem_toFinset.mp hx
    apply sign_of_mul_pos
    rw [det_cleared_grad q a hxT, ← show d x = (fderiv ℝ (gradient (potential q a)) x).det from rfl, mul_assoc]
    exact mul_pos (pow_pos (multiplier_pos a hxT.1) _) (mul_self_pos.mpr (hdT x hxT))
  rw [Finset.sum_congr rfl hsgn] at hSum'
  let S : ℝ := ∑ x ∈ hA.toFinset, Real.sign (fderiv ℝ (cleared p a) x).det
  have hAcard : hA.toFinset.card = n := by
    rw [← Set.ncard_eq_toFinset_card A hA]
    simpa using Set.ncard_range_of_injective ha
  have hS : |S| ≤ (n : ℝ) := calc
    |S| ≤ ∑ x ∈ hA.toFinset, |Real.sign (fderiv ℝ (cleared p a) x).det| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ hA.toFinset, (1 : ℝ) := Finset.sum_le_sum (fun x _ => sign_abs_le_one _)
    _ = n := by rw [Finset.sum_const, hAcard]; simp
  obtain ⟨hP, hM, hPM⟩ := splitting_signs T hT d hdT
  rw [hPM] at hSum'
  let u := hP.toFinset.card
  let v := hM.toFinset.card
  change |((u : ℝ) - (v : ℝ)) + S| = 1 at hSum'
  have hbound : |(u : ℝ) - (v : ℝ)| ≤ (n : ℝ) + 1 := calc
    _ = |((u : ℝ) - (v : ℝ) + S) - S| := by rw [add_sub_cancel_right]
    _ ≤ |(u : ℝ) - (v : ℝ) + S| + |S| := abs_sub _ _
    _ ≤ _ := by linarith
  obtain ⟨hle, hge⟩ := abs_le.mp hbound
  refine ⟨u, v, hP.encard_eq_coe_toFinset_card, hM.encard_eq_coe_toFinset_card, ?_, ?_⟩
  · have h : (u : ℝ) ≤ (v : ℝ) + ((n : ℝ) + 1) := by linarith
    exact_mod_cast h
  · have h : (v : ℝ) ≤ (u : ℝ) + ((n : ℝ) + 1) := by linarith
    exact_mod_cast h

end OMA.MaxwellBalance

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R2_H2_R1.H2 :=
  OMA.MaxwellBalance.balance
