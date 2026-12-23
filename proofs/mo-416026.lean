import OMAStatements.S_mo_416026

/-!
A first-variation proof of conformal rigidity at C¹ regularity, including critical points.
At regular points, pull translations and dilations back through local inverses.
The tangent inequality for their Jacobians, applied with both signs of the parameter,
gives the weak conformal Killing equation. Mollification and a finite-dimensional
closure argument show that the infinitesimal fields are quadratic. Analytic
continuation of translation fields excludes critical points; a second zero of a
quadratic dilation field would have the wrong derivative.
-/

open OMA.S_mo_416026 Filter Set MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace CL416
variable {n : ℕ}
abbrev E := Euclidean

def Sim (A : E n →L[ℝ] E n) : Prop :=
  ∃ (s : ℝ) (U : E n ≃ₗᵢ[ℝ] E n), LinearMap.det U.toLinearEquiv.toLinearMap = 1 ∧
    A = s • U.toContinuousLinearEquiv.toContinuousLinearMap

lemma distortion (A : E n →L[ℝ] E n) (ha : Sim A) (v : E n) (hv : ‖v‖ = 1) :
    1 + (n : ℝ) * (⟪v, A v⟫_ℝ - 1) ≤ |A.det| := by
  obtain ⟨s,U,hU,rfl⟩ := ha
  have hn : Module.finrank ℝ (E n) = n := by simp [E, Euclidean]
  have hb : ⟪v, s • U v⟫_ℝ ≤ |s| := by
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [norm_smul, U.norm_map, hv, Real.norm_eq_abs, mul_one, one_mul]
  change 1 + (n:ℝ) * (⟪v, s • U v⟫_ℝ - 1) ≤ |LinearMap.det (s • U.toLinearEquiv.toLinearMap)|
  rw [LinearMap.det_smul, hn, hU, mul_one, abs_pow]
  have h := one_add_mul_le_pow (show -2 ≤ |s| - 1 by linarith [abs_nonneg s]) n
  rw [show 1 + (|s| - 1) = |s| by ring] at h
  exact le_trans (by gcongr) h

lemma deriv_inner {F : E n → E n} {x : E n} (h : DifferentiableAt ℝ F x) (v : E n) :
    fderiv ℝ (fun y => ⟪v, F y⟫_ℝ) x v = ⟪v, fderiv ℝ F x v⟫_ℝ := by
  have he := ((innerSL ℝ v).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change fderiv ℝ ((innerSL ℝ v) ∘ F) x v = _
  rw [he]
  rfl

lemma projected {F : E n → E n} {x : E n} (h : DifferentiableAt ℝ F x) (v : E n) (hv : ‖v‖ = 1) :
    fderiv ℝ (fun y => ⟪v, F y - y⟫_ℝ) x v = ⟪v, fderiv ℝ F x v⟫_ℝ - 1 := by
  have h' := (h.hasFDerivAt.sub (hasFDerivAt_id x (𝕜 := ℝ)))
  rw [deriv_inner (F := fun y => F y - y) h'.differentiableAt v]
  have hh : fderiv ℝ (fun y => F y - y) x = fderiv ℝ F x - ContinuousLinearMap.id ℝ _ :=
    h'.fderiv
  rw [hh,sub_apply, ContinuousLinearMap.id_apply,inner_sub_right,
      real_inner_self_eq_norm_sq,hv,one_pow]

set_option maxHeartbeats 600000 in
lemma comparison {K L : Set (E n)} (hK : IsCompact K) (hL : IsCompact L) (hsub : K ⊆ L)
    {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (hpos : ∀ x, 0 ≤ φ x)
    (hs : tsupport φ ⊆ K) {F G : E n → E n}
    (hF : ContDiff ℝ 1 F) (hG : ContinuousOn G L)
    (hFG : LeftInvOn G F K) (hKL : MapsTo F K L)
    (hsim : ∀ x ∈ K, Sim (fderiv ℝ F x)) (v : E n) (hv : ‖v‖ = 1) :
    (∫ x in L, φ x) - n * (∫ x in L, fderiv ℝ φ x v * ⟪v, F x - x⟫_ℝ) ≤
      ∫ x in L, φ (G x) := by
  let g := fun x => ⟪v, F x - x⟫_ℝ
  have hg : ContDiff ℝ 1 g := contDiff_const.inner ℝ (hF.sub contDiff_id)
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hK
    (Set.Subset.trans subset_closure hs)
  have hc' : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    (hc.fderiv ℝ).comp_left (g := fun a : E n →L[ℝ] ℝ => a v) rfl
  have hf' : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun x => φ x * fderiv ℝ g x v) :=
    (hφ.continuous.mul hg').integrable_of_hasCompactSupport hc.mul_right
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hf'.mul hg.continuous).integrable_of_hasCompactSupport hc'.mul_right) hi
    ((hφ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hφ.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  have hdet : Continuous fun x => |(fderiv ℝ F x).det| :=
    (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs
  have hj : Integrable (fun x => |(fderiv ℝ F x).det| * φ x) :=
    (hdet.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  calc
    _ = ∫ x, φ x + n * (φ x * fderiv ℝ g x v) := by
      have z : ∀ x ∉ L, φ x = 0 := by
        intro x hx
        by_contra hn
        exact hx (hsub (hs (subset_closure hn)))
      have z' : ∀ x ∉ L, fderiv ℝ φ x v * ⟪v, F x - x⟫_ℝ = 0 := by
        intro x hx
        have hx' : fderiv ℝ φ x = 0 := by
          by_contra hy
          exact hx (hsub (hs (tsupport_fderiv_subset ℝ (subset_closure hy))))
        simp [hx']
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero z,
        setIntegral_eq_integral_of_forall_compl_eq_zero z',
        integral_add (hφ.continuous.integrable_of_hasCompactSupport hc)
        (hi.const_mul _),integral_const_mul,ibp]
      simp only [g, mul_neg, sub_eq_add_neg]
    _ ≤ ∫ x, |(fderiv ℝ F x).det| * φ x := by
      apply integral_mono ((hφ.continuous.integrable_of_hasCompactSupport hc).add
        (hi.const_mul _)) hj
      intro x
      by_cases h : x ∈ K
      · change φ x + (n:ℝ) * (φ x * fderiv ℝ g x v) ≤ |(fderiv ℝ F x).det| * φ x
        unfold g
        rw [projected (hF.differentiable one_ne_zero x) v hv]
        linarith only [mul_le_mul_of_nonneg_right (distortion _ (hsim x h) v hv) (hpos x)]
      · have hx : φ x = 0 := by
          by_contra hn
          exact h (hs (subset_closure hn))
        simp [hx]
    _ = ∫ x in K, |(fderiv ℝ F x).det| * φ x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact mul_eq_zero_of_right _ (by by_contra hn;exact hx (hs (subset_closure hn)))
    _ = ∫ x in F '' K, φ (G x) := by
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
        (fun x _ => (hF.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) hFG.injOn]
      exact setIntegral_congr_fun hK.measurableSet fun x hx => by rw [hFG hx, smul_eq_mul]
    _ ≤ _ := setIntegral_mono_set
      ((hφ.continuous.comp_continuousOn hG).integrableOn_compact hL)
      (ae_of_all _ fun x => hpos _) (Filter.Eventually.of_forall fun _ hx => hKL.image_subset hx)

lemma integral_diff {L : Set (E n)} (hL : IsCompact L)
    {F D : ℝ → E n → ℝ} (hF : ∀ t, Continuous (F t))
    (hD : Continuous (Function.uncurry D))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t) :
    HasDerivAt (fun t => ∫ x in L, F t x) (∫ x in L, D 0 x) 0 := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod hL).exists_bound_of_continuousOn
    hD.continuousOn
  have hc : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).continuousOn.integrableOn_compact hL) hc.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ := volume) hL.measurableSet] with x hx t ht
        exact hC (t,x) ⟨ht,hx⟩)
    (integrableOn_const (μ := volume) (C := C) hL.measure_lt_top.ne)
    (ae_of_all _ fun x t _ => hd t x)).2

set_option maxHeartbeats 600000 in
lemma weak_killing {K L : Set (E n)} (hK : IsCompact K) (hL : IsCompact L) (hsub : K ⊆ L)
    {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (hpos : ∀ x, 0 ≤ φ x) (hs : tsupport φ ⊆ K)
    {F D : ℝ → E n → E n} (hF : ∀ t, ContDiff ℝ 1 (F t))
    (hf : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t)
    (h0 : EqOn (F 0) id L)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), LeftInvOn (F (-t)) (F t) K ∧ MapsTo (F t) K L ∧
      ∀ x ∈ K, Sim (fderiv ℝ (F t) x)) (v : E n) (hv : ‖v‖ = 1) :
    n * (∫ x in L, fderiv ℝ φ x v * ⟪v, D 0 x⟫_ℝ) = ∫ x in L, fderiv ℝ φ x (D 0 x) := by
  let A := fun (t : ℝ) (x : E n) => fderiv ℝ φ x v * ⟪v, F t x - x⟫_ℝ
  let B := fun (t : ℝ) (x : E n) => φ (F (-t) x)
  let A' := fun (t : ℝ) (x : E n) => fderiv ℝ φ x v * ⟪v, D t x⟫_ℝ
  let B' := fun (t : ℝ) (x : E n) => fderiv ℝ φ (F (-t) x) (- D (-t) x)
  have hc := hφ.continuous_fderiv one_ne_zero
  have ha : HasDerivAt (fun t => ∫ x in L, A t x) (∫ x in L, A' 0 x) 0 := by
    refine integral_diff (D := A') hL (fun t => ?_) ?_ ?_
    · exact (hc.clm_apply continuous_const).mul
        (continuous_const.inner ((hF t).continuous.sub continuous_id))
    · exact ((hc.comp continuous_snd).clm_apply continuous_const).mul
        (continuous_const.inner hD)
    · intro t x
      have hh := ((hasDerivAt_const t v).inner ℝ ((hd t x).sub_const x)).const_mul
        (fderiv ℝ φ x v)
      simpa only [inner_zero_left,add_zero] using hh
  have hb : HasDerivAt (fun t => ∫ x in L, B t x) (∫ x in L, B' 0 x) 0 := by
    refine integral_diff (D := B') hL (fun t => hφ.continuous.comp (hF (-t)).continuous) ?_ ?_
    · have hneg : Continuous (fun p : ℝ × E n => (-p.1,p.2)) :=
        continuous_fst.neg.prodMk continuous_snd
      exact (hc.comp (hf.comp hneg)).clm_apply (hD.comp hneg).neg
    · intro t x
      have hh : HasDerivAt (fun s => F (-s) x) (- D (-t) x) t := by
        simpa [Function.comp_def] using! (hd (-t) x).scomp t (hasDerivAt_id' t).neg
      exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hh
  have hmin : IsLocalMin (fun t => (∫ x in L, B t x) + (n:ℝ) * (∫ x in L, A t x)) 0 := by
    filter_upwards [he] with t ht
    have hc' := comparison hK hL hsub hφ hpos hs (hF t) (hF (-t)).continuous.continuousOn
      ht.1 ht.2.1 ht.2.2 v hv
    have ea : (∫ x in L, A 0 x) = 0 := by
      calc
        _ = ∫ _x in L, (0:ℝ) := setIntegral_congr_fun hL.measurableSet fun x hx => by simp [A,h0 hx]
        _ = 0 := by simp
    have eb : (∫ x in L, B 0 x) = ∫ x in L, φ x :=
      setIntegral_congr_fun hL.measurableSet fun x hx => by simp [B,h0 hx]
    rw [ea, eb,mul_zero,add_zero]
    exact sub_le_iff_le_add.mp hc'
  have hn := hmin.hasDerivAt_eq_zero (hb.add (ha.const_mul (n:ℝ)))
  have eb' : (∫ x in L, B' 0 x) = -(∫ x in L, fderiv ℝ φ x (D 0 x)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hL.measurableSet fun x hx => by simp [B',h0 hx]
  rw [eb'] at hn
  unfold A' at hn
  linarith only [hn]

lemma Sim.comp {A B : E n →L[ℝ] E n} (ha : Sim A) (hb : Sim B) :
    Sim (A.comp B) := by
  obtain ⟨s,U,hU,rfl⟩ := ha
  obtain ⟨t,V,hV,rfl⟩ := hb
  refine ⟨s*t,V.trans U,?_,?_⟩
  · change LinearMap.det (U.toLinearEquiv.toLinearMap.comp V.toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_comp, hU,hV,one_mul]
  · ext x : 1
    change s • U (t • V x) = (s*t) • U (V x)
    rw [map_smul,mul_smul]

lemma Sim.inv {A B : E n →L[ℝ] E n} (ha : Sim A)
    (hinv : A.comp B = ContinuousLinearMap.id ℝ _) : Sim B := by
  obtain ⟨s,U,hU,rfl⟩ := ha
  have hh (x : E n) : s • U (B x) = x := congrArg (fun T => T x) hinv
  refine ⟨s⁻¹,U.symm,?_,?_⟩
  · have h : U.symm.toLinearEquiv.toLinearMap.comp U.toLinearEquiv.toLinearMap =
        LinearMap.id := by ext x : 1; exact U.symm_apply_apply x
    have := congrArg LinearMap.det h
    rw [LinearMap.det_comp,hU,mul_one,LinearMap.det_id] at this
    exact this
  · ext x : 1
    change B x = s⁻¹ • U.symm x
    by_cases hz : s = 0
    · have h := hh (B x)
      rw [hz,zero_smul] at h
      rw [hz,inv_zero,zero_smul,h]
    · calc
        _ = s⁻¹ • U.symm (s • U (B x)) := by rw [map_smul,U.symm_apply_apply,inv_smul_smul₀ hz]
        _ = _ := by rw [hh x]

open Metric

lemma extend_C1 {g : E n → E n} {y : E n} (hg : ContDiffAt ℝ 1 g y) :
    ∃ G : E n → E n, ContDiff ℝ 1 G ∧ G =ᶠ[𝓝 y] g := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp (hg.eventually (by simp))
  let b : ContDiffBump y := ⟨r/2,r, by linarith, by linarith⟩
  refine ⟨fun z => b z • g z, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ closedBall y r
    · have hb : ContDiff ℝ 1 (⇑b) := b.contDiff (n := 1)
      exact hb.contDiffAt.smul (h hz)
    · apply (contDiffAt_const (c := (0 : E n))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      have hw' : r ≤ dist w y := (not_le.mp (fun h => hw (mem_closedBall.mpr h))).le
      rw [b.zero_of_le_dist hw',zero_smul]
  · filter_upwards [b.eventuallyEq_one] with z hz
    change b z = 1 at hz
    rw [hz,one_smul]

lemma chart {f : E n → E n} (hf : ContDiff ℝ 1 f) {x : E n}
    {s : ℝ} (hs : s ≠ 0) {U : E n ≃ₗᵢ[ℝ] E n}
    (hd : HasFDerivAt f (s • U.toContinuousLinearEquiv.toContinuousLinearMap) x) :
    ∃ g : E n → E n, ContDiff ℝ 1 g ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) := by
  let T : E n ≃L[ℝ] E n :=
    (U.toLinearEquiv.trans (LinearEquiv.smulOfUnit (Units.mk0 s hs))).toContinuousLinearEquiv
  have ht : HasFDerivAt f (T : E n →L[ℝ] E n) x := hd
  have h := hf.contDiffAt.hasStrictFDerivAt' ht one_ne_zero
  have hg := hf.contDiffAt.to_localInverse ht one_ne_zero
  obtain ⟨G,hG,e⟩ := extend_C1 hg
  refine ⟨G,hG,?_,?_⟩
  · filter_upwards [hf.continuous.continuousAt.eventually e,h.eventually_left_inverse] with y he hy
    exact he.trans hy
  · filter_upwards [e,h.eventually_right_inverse] with y he hy
    rw [he];exact hy

lemma derinv {f g : E n → E n} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {x : E n} (he : ∀ᶠ y in 𝓝 x, f (g y) = y) :
    (fderiv ℝ f (g x)).comp (fderiv ℝ g x) = ContinuousLinearMap.id ℝ _ := by
  have hh := (hf.differentiable one_ne_zero (g x)).hasFDerivAt.comp x
    (hg.differentiable one_ne_zero x).hasFDerivAt
  exact hh.unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)

def Weak (X : E n → E n) (K : Set (E n)) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ 1 φ → (∀ x, 0 ≤ φ x) → tsupport φ ⊆ K →
    ∀ v : E n, ‖v‖ = 1 →
      n * (∫ x, fderiv ℝ φ x v * ⟪v, X x⟫_ℝ) = ∫ x, fderiv ℝ φ x (X x)

set_option maxHeartbeats 600000 in
lemma local_weak {f g : E n → E n} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : ∀ x, Sim (fderiv ℝ f x)) {z : E n}
    (hl : ∀ᶠ x in 𝓝 z, g (f x) = x) (hr : ∀ᶠ y in 𝓝 (f z), f (g y) = y) (a : E n) :
    ∃ K ∈ 𝓝 z, Weak (fun x => fderiv ℝ g (f x) a) K := by
  let B := fun (t : ℝ) (x : E n) => f x + t • a
  let F := fun (t : ℝ) (x : E n) => g (B t x)
  let D := fun (t : ℝ) (x : E n) => fderiv ℝ g (B t x) a
  have hb : Continuous (Function.uncurry B) :=
    (hf.continuous.comp continuous_snd).add (continuous_fst.smul continuous_const)
  have hc : Continuous (Function.uncurry F) := hg.continuous.comp hb
  have hd : Continuous (Function.uncurry D) :=
    ((hg.continuous_fderiv one_ne_zero).comp hb).clm_apply continuous_const
  have hdt (t : ℝ) (x : E n) : HasDerivAt (fun s => F s x) (D t x) t := by
    have h : HasDerivAt (fun s => B s x) a t := by
      simpa [B] using! (((hasDerivAt_id' t).smul_const a).const_add (f x))
    exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
  have hF (t : ℝ) : ContDiff ℝ 1 (F t) := hg.comp (hf.add contDiff_const)
  obtain ⟨r,hpos,hL⟩ := nhds_basis_closedBall.eventually_iff.mp hl
  let L := closedBall z r
  have h0 : EqOn (F 0) id L := by
    intro x hx
    simpa [F,B] using hL hx
  have hb0 : Tendsto (Function.uncurry B) (𝓝 ((0:ℝ),z)) (𝓝 (f z)) := by
    have h := (hb.continuousAt (x := ((0:ℝ),z))).tendsto
    have hz : Function.uncurry B ((0:ℝ),z) = f z := by simp [Function.uncurry,B]
    rw [hz] at h
    exact h
  have hc0 : Tendsto (Function.uncurry F) (𝓝 ((0:ℝ),z)) (𝓝 z) := by
    have hz : Function.uncurry F ((0:ℝ),z) = z := h0 (mem_closedBall_self hpos.le)
    have h := (hc.continuousAt (x := ((0:ℝ),z))).tendsto
    rw [hz] at h
    exact h
  have h1 := (hb0.eventually (eventually_eventually_nhds.mpr hr)).and
    (hc0.eventually (show ∀ᶠ x in 𝓝 z, x ∈ L from closedBall_mem_nhds z hpos))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h1
  obtain ⟨ρ,hρ,hK⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (closedBall_mem_nhds z hpos))
  let K := closedBall z ρ
  have hsub : K ⊆ L := hK.trans inter_subset_right
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), LeftInvOn (F (-t)) (F t) K ∧ MapsTo (F t) K L ∧
      ∀ x ∈ K, Sim (fderiv ℝ (F t) x) := by
    filter_upwards [hU] with t ht
    have he (x) (hx : x ∈ K) : (∀ᶠ y in 𝓝 (B t x), f (g y) = y) ∧ F t x ∈ L :=
      hUV (a := (t,x)) ⟨ht,(hK hx).1⟩
    refine ⟨?_,fun x hx => (he x hx).2,?_⟩
    · intro x hx
      have hy : f (F t x) = B t x := (he x hx).1.self_of_nhds
      change g (f (F t x) + -t • a) = x
      rw [hy,neg_smul]
      simpa [B] using hL (hsub hx)
    · intro x hx
      have hh := derinv hf hg (he x hx).1
      have hB := (hf.differentiable one_ne_zero x).hasFDerivAt.add_const (t • a)
      have hA : HasFDerivAt (F t) ((fderiv ℝ g (B t x)).comp (fderiv ℝ f x)) x :=
        (hg.differentiable one_ne_zero _).hasFDerivAt.comp x hB
      rw [hA.fderiv]
      exact ((hs _).inv hh).comp (hs x)
  refine ⟨K,closedBall_mem_nhds z hρ,?_⟩
  intro φ hφ hn hk v hv
  have h := weak_killing (isCompact_closedBall _ _) (isCompact_closedBall _ _) hsub hφ hn hk
    hF hc hd hdt h0 he v hv
  have hzero (x) (hx : x ∉ L) : fderiv ℝ φ x = 0 := by
    by_contra ht
    exact hx (hsub (hk (tsupport_fderiv_subset ℝ (subset_closure ht))))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) (f := fun x =>
      fderiv ℝ φ x v * ⟪v, D 0 x⟫_ℝ) (fun x hx => by simp [hzero x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) (f := fun x =>
      fderiv ℝ φ x (D 0 x)) (fun x hx => by simp [hzero x hx])] at h
  simpa [D,B] using h

open Submodule
noncomputable section

lemma perp (hn : 3 ≤ n) (u v : E n) :
    ∃ w : E n, w ≠ 0 ∧ ⟪u,w⟫_ℝ = 0 ∧ ⟪v,w⟫_ℝ = 0 := by
  classical
  let P := Submodule.span ℝ ({u,v} : Set (E n))
  have hd : Module.finrank ℝ P ≤ 2 := by
    refine le_trans (finrank_span_le_card ({u,v} : Set (E n))) ?_
    rw [Set.toFinset_insert,Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hc : Pᗮ ≠ ⊥ := by
    intro he
    have hh := P.finrank_add_finrank_orthogonal
    rw [he,finrank_bot] at hh
    have hr : Module.finrank ℝ (E n) = n := by simp [E, Euclidean]
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  exact ⟨w,hw0,(P.mem_orthogonal w).mp hw u (subset_span (by simp)),
    (P.mem_orthogonal w).mp hw v (subset_span (by simp))⟩

def dd (u : E n) (p : E n → ℝ) (x : E n) := fderiv ℝ p x u

lemma sd {p : E n → ℝ} (h : ContDiff ℝ ∞ p) (u : E n) :
    ContDiff ℝ ∞ (dd u p) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dval {p : E n → ℝ} (h : ContDiff ℝ ∞ p) (u v x : E n) :
    dd u (dd v p) x = fderiv ℝ (fderiv ℝ p) x u v := by
  have hh := ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) v x)
  unfold dd
  rw [hh.fderiv]
  simp

lemma dsym {p : E n → ℝ} (h : ContDiff ℝ ∞ p) (u v x : E n) :
    dd u (dd v p) x = dd v (dd u p) x := by
  rw [dval h,dval h]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq u v

lemma dlin {p q r : E n → ℝ} {a b : ℝ} {x : E n}
    (h : ∀ᶠ y in 𝓝 x, p y = a * q y + b * r y)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (v : E n) :
    dd v p x = a * dd v q x + b * dd v r x := by
  have e : p =ᶠ[𝓝 x] fun y => a * q y + b * r y := h
  have hq' := hq.differentiable (by simp) x
  have hr' := hr.differentiable (by simp) x
  unfold dd
  rw [e.fderiv_eq, fderiv_fun_add (hq'.const_mul _) (hr'.const_mul _),
    fderiv_const_mul hq', fderiv_const_mul hr']
  simp

lemma dscale {p q : E n → ℝ} {a : ℝ} {x : E n}
    (h : ∀ᶠ y in 𝓝 x, p y = a * q y) (hq : ContDiff ℝ ∞ q) (v : E n) :
    dd v p x = a * dd v q x := by
  have e : p =ᶠ[𝓝 x] fun y => a * q y := h
  unfold dd
  rw [e.fderiv_eq,fderiv_const_mul (hq.differentiable (by simp) x)]
  simp

def proj (X : E n → E n) (v x : E n) := ⟪v, X x⟫_ℝ

lemma sp {X : E n → E n} (h : ContDiff ℝ ∞ X) (v : E n) :
    ContDiff ℝ ∞ (proj X v) := contDiff_const.inner ℝ h

def CK (X : E n → E n) (ρ : E n → ℝ) (V : Set (E n)) :=
  ∀ x ∈ V, ∀ u : E n, dd u (proj X u) x = ‖u‖^2 * ρ x

variable {X : E n → E n} {ρ : E n → ℝ} {V : Set (E n)} {x : E n}

lemma dproj {F : E n → E n} {x : E n} (h : DifferentiableAt ℝ F x) (v w : E n) :
    fderiv ℝ (fun y => ⟪v, F y⟫_ℝ) x w = ⟪v, fderiv ℝ F x w⟫_ℝ := by
  have he := ((innerSL ℝ v).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change fderiv ℝ ((innerSL ℝ v) ∘ F) x w = _
  rw [he]
  rfl

lemma polar (hX : ContDiff ℝ ∞ X) (h : CK X ρ V) (hx : x ∈ V) (u v : E n) :
    dd u (proj X v) x = (2 * ⟪u,v⟫_ℝ) * ρ x + (-1) * dd v (proj X u) x := by
  have hh := h x hx (u+v)
  have hu := h x hx u
  have hv := h x hx v
  have hd := hX.differentiable (by simp) x
  unfold dd proj at *
  rw [deriv_inner hd,map_add,inner_add_left,inner_add_right,inner_add_right,
    norm_add_sq_real] at hh
  rw [deriv_inner hd] at hu hv
  rw [dproj hd,dproj hd]
  linarith only [hu,hv,hh]

lemma second (hX : ContDiff ℝ ∞ X) (hr : ContDiff ℝ ∞ ρ) (hV : IsOpen V)
    (h : CK X ρ V) (hx : x ∈ V) (u v : E n) :
    dd u (dd u (proj X v)) x =
      (2 * ⟪u,v⟫_ℝ) * dd u ρ x + (- ‖u‖^2) * dd v ρ x := by
  have he : ∀ᶠ y in 𝓝 x, dd u (proj X v) y =
      (2 * ⟪u,v⟫_ℝ) * ρ y + (-1) * dd v (proj X u) y :=
    (hV.eventually_mem hx).mono fun _ hy => polar hX h hy u v
  have hu : ∀ᶠ y in 𝓝 x, dd u (proj X u) y = ‖u‖^2 * ρ y :=
    (hV.eventually_mem hx).mono fun _ hy => h _ hy u
  rw [dlin he hr (sd (sp hX u) v) u,dsym (sp hX u) u v,dscale hu hr v]
  ring

lemma laplace (hX : ContDiff ℝ ∞ X) (hr : ContDiff ℝ ∞ ρ) (hV : IsOpen V)
    (h : CK X ρ V) (hx : x ∈ V) {u v : E n} (huv : ⟪u,v⟫_ℝ = 0) :
    ‖v‖^2 * dd u (dd u ρ) x = - ‖u‖^2 * dd v (dd v ρ) x := by
  have he : ∀ᶠ y in 𝓝 x, dd u (dd u (proj X v)) y =
      (- ‖u‖^2) * dd v ρ y := by
    filter_upwards [hV.mem_nhds hx] with y hy
    rw [second hX hr hV h hy,huv,mul_zero,zero_mul,zero_add]
  have hv : ∀ᶠ y in 𝓝 x, dd v (proj X v) y = ‖v‖^2 * ρ y :=
    (hV.eventually_mem hx).mono fun _ hy => h _ hy v
  have hd : ∀ᶠ y in 𝓝 x, dd v (dd u (proj X v)) y = ‖v‖^2 * dd u ρ y := by
    filter_upwards [eventually_eventually_nhds.mpr hv] with y hy
    rw [dsym (sp hX v) v u,dscale hy hr u]
  rw [← dscale he (sd hr v) v,dsym (sd (sp hX v) u) v u,dscale hd (sd hr u) u]

lemma flat (hn : 3 ≤ n) (hX : ContDiff ℝ ∞ X) (hr : ContDiff ℝ ∞ ρ) (hV : IsOpen V)
    (h : CK X ρ V) (hx : x ∈ V) (u : E n) : dd u (dd u ρ) x = 0 := by
  obtain ⟨v,hv,huv,_⟩ := perp hn u u
  obtain ⟨w,hw,huw,hvw⟩ := perp hn u v
  have h1 := laplace hX hr hV h hx huv
  have h2 := laplace hX hr hV h hx huw
  have h3 := laplace hX hr hV h hx hvw
  have hpos : (0:ℝ) < ‖v‖^2 * ‖w‖^2 := by positivity
  apply (mul_left_cancel₀ hpos.ne')
  linear_combination ‖w‖^2 / 2 * h1 + ‖v‖^2 / 2 * h2 - ‖u‖^2 / 2 * h3

lemma mixed (hn : 3 ≤ n) (hX : ContDiff ℝ ∞ X) (hr : ContDiff ℝ ∞ ρ) (hV : IsOpen V)
    (h : CK X ρ V) (hx : x ∈ V) (u v : E n) : dd v (dd u ρ) x = 0 := by
  have h' := flat hn hX hr hV h hx (u+v)
  rw [dval hr, map_add,map_add,add_apply,add_apply,
    ← dval hr,← dval hr,← dval hr,← dval hr,flat hn hX hr hV h hx u,
    flat hn hX hr hV h hx v,dsym hr u v] at h'
  linarith only [h']

lemma rho_constant (hn : 3 ≤ n) (hX : ContDiff ℝ ∞ X) (hr : ContDiff ℝ ∞ ρ) (hV : IsOpen V)
    (hcv : Convex ℝ V) (h : CK X ρ V) {z : E n} (hx : x ∈ V) (hz : z ∈ V) (u : E n) :
    dd u ρ x = dd u ρ z := by
  refine hcv.is_const_of_fderivWithin_eq_zero
    ((sd hr u).differentiable (by simp) |>.differentiableOn) ?_ hx hz
  intro y hy
  rw [fderivWithin_of_isOpen hV hy]
  ext v : 1
  exact mixed hn hX hr hV h hy u v

lemma constant_line {p : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt p 0 t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : p t = p 0 := by
  refine (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun s hs => (h s hs).differentiableAt.differentiableWithinAt) ?_
    ht (left_mem_Icc.mpr zero_le_one)
  intro s hs
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one s hs) (h s hs).differentiableAt,
    (h s hs).hasFDerivAt.fderiv]
  simp

lemma line_eval {p : E n → ℝ} (hp : ContDiff ℝ ∞ p) {z : E n} (u : E n) (C : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, dd u (dd u p) (z + t • u) = C) :
    p (z + u) = p z + dd u p z + C / 2 := by
  let l := fun t : ℝ => z + t • u
  have hd (t) : HasDerivAt l u t := by
    simpa [l] using! (((hasDerivAt_id' t).smul_const u).const_add z)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dd u p (l t) = dd u p z + t * C := by
    have H (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun r => dd u p (l r) - r * C) 0 s := by
      have hh := (((sd hp u).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hd s)).sub
        ((hasDerivAt_id' s).mul_const C)
      change HasDerivAt _ (dd u (dd u p) (z + s • u) - 1 * C) s at hh
      rw [h s hs,one_mul,sub_self] at hh
      exact hh
    have hh := constant_line H ht
    simp only [show l 0 = z by simp [l],zero_mul,sub_zero] at hh
    exact sub_eq_iff_eq_add.mp hh
  have H (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r => p (l r) - (r * dd u p z + r^2 * (C/2))) 0 s := by
    have hh := ((hp.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hd s)).sub
      (((hasDerivAt_id' s).mul_const (dd u p z)).add (((hasDerivAt_id' s).pow 2).mul_const (C/2)))
    have eq : fderiv ℝ p (l s) u = _ := he s hs
    rw [eq] at hh
    convert! hh using 1
    first | rfl | ring
  have hh := constant_line H (right_mem_Icc.mpr zero_le_one)
  simp [l] at hh
  linarith only [hh]

def Q (b u : E n) := ⟪b,u⟫_ℝ • u - (‖u‖^2 / 2) • b

theorem smooth_poly (hn : 3 ≤ n) (hX : ContDiff ℝ ∞ X) (hr : ContDiff ℝ ∞ ρ)
    (hV : IsOpen V) (hcv : Convex ℝ V) (h : CK X ρ V) {z : E n} (hz : z ∈ V) :
    ∃ b : E n, ∀ x ∈ V, X x = X z + fderiv ℝ X z (x-z) + Q b (x-z) := by
  let b := (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ ρ z)
  have hb (v : E n) : ⟪b,v⟫_ℝ = dd v ρ z := InnerProductSpace.toDual_symm_apply
  refine ⟨b,?_⟩
  intro x hx
  let u := x-z
  apply ext_inner_left ℝ
  intro v
  have hd := line_eval (sp hX v) (z := z) u
    ((2 * ⟪u,v⟫_ℝ) * dd u ρ z + (- ‖u‖^2) * dd v ρ z) (by
      intro t ht
      have ht' := hcv.add_smul_sub_mem hz hx ht
      rw [second hX hr hV h ht',rho_constant hn hX hr hV hcv h ht' hz u,
        rho_constant hn hX hr hV hcv h ht' hz v])
  unfold dd proj at hd
  rw [show z + u = x by unfold u; abel,dproj (hX.differentiable (by simp) z)] at hd
  change ⟪v, X x⟫_ℝ = ⟪v, X z + fderiv ℝ X z u + Q b u⟫_ℝ
  rw [inner_add_right,inner_add_right,Q,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm u v,real_inner_comm b v,hb,hb]
  unfold dd
  linarith only [hd]

open scoped Convolution
def mulOp (n : ℕ) : E n →L[ℝ] ℝ →L[ℝ] E n := (ContinuousLinearMap.lsmul ℝ ℝ).flip

def mollify (ψ : E n → ℝ) (X : E n → E n) := X ⋆[mulOp n,volume] ψ

lemma project_moll {ψ : E n → ℝ} (hc : HasCompactSupport ψ) (hp : ContDiff ℝ 1 ψ)
    (hX : Continuous X) (x v : E n) :
    dd v (proj (mollify ψ X) v) x =
      ∫ y, (fderiv ℝ ψ (x-y) v) * ⟪v, X y⟫_ℝ := by
  have hd := hc.hasFDerivAt_convolution_right (mulOp n) (hX.locallyIntegrable (μ := volume)) hp x
  have hi : Integrable (fun y => (mulOp n).precompR (E n) (X y) (fderiv ℝ ψ (x-y))) :=
    (hc.fderiv ℝ).convolutionExists_right ((mulOp n).precompR (E n))
      (hX.locallyIntegrable (μ := volume)) (hp.continuous_fderiv one_ne_zero) x
  unfold dd proj mollify
  rw [dproj hd.differentiableAt,hd.fderiv]
  unfold convolution
  rw [ContinuousLinearMap.integral_apply hi,
    ← integral_inner (𝕜 := ℝ) (hi.apply_continuousLinearMap v)]
  apply integral_congr_ae
  filter_upwards with y
  change ⟪v,(fderiv ℝ ψ (x-y) v) • X y⟫_ℝ = _
  rw [real_inner_smul_right]

lemma unit_ck (hX : ContDiff ℝ ∞ X) (x : E n) (r : ℝ)
    (h : ∀ v : E n, ‖v‖ = 1 → dd v (proj X v) x = r) (u : E n) :
    dd u (proj X u) x = ‖u‖^2 * r := by
  have hd := hX.differentiable (by simp) x
  by_cases hu : u = 0
  · simp [dd,hu]
  have hn : ‖(‖u‖)⁻¹ • u‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have he := h _ hn
  unfold dd proj at he ⊢
  rw [dproj hd,map_smul,real_inner_smul_left,real_inner_smul_right] at he
  rw [dproj hd,← he]
  field_simp

lemma smooth_moll (hX : Continuous X) (p : ContDiffBump (0 : E n)) :
    ContDiff ℝ ∞ (mollify (p.normed volume) X) :=
  p.hasCompactSupport_normed.contDiff_convolution_right (mulOp n) (n := ⊤)
    hX.locallyIntegrable p.contDiff_normed

lemma moll_ck (hn : 3 ≤ n) (hX : Continuous X) (p : ContDiffBump (0 : E n))
    {z : E n} {r : ℝ} (hr : p.rOut ≤ r)
    (hw : Weak X (closedBall z (r+r))) :
    ∃ ρ : E n → ℝ, ContDiff ℝ ∞ ρ ∧ CK (mollify (p.normed volume) X) ρ (ball z r) := by
  let e : E n := EuclideanSpace.single (⟨0,by omega⟩ : Fin n) (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let Y := mollify (p.normed volume) X
  have hY := smooth_moll hX p
  refine ⟨dd e (proj Y e),sd (sp hY e) e,?_⟩
  intro x hx
  refine unit_ck hY x _ ?_
  let φ := fun y => p.normed volume (x-y)
  have hp : ContDiff ℝ 1 (p.normed volume) := p.contDiff_normed (n := 1)
  have hφ : ContDiff ℝ 1 φ := hp.comp (contDiff_const.sub contDiff_id)
  have hm : tsupport φ ⊆ closedBall z (r+r) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have hh : x - y ∈ Function.support (p.normed volume) := hy
    rw [p.support_normed_eq,mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at hh
    exact (dist_triangle y x z).trans (add_le_add (hh.le.trans hr) (mem_ball.mp hx).le)
  have hder (y u : E n) : fderiv ℝ φ y u = -fderiv ℝ (p.normed volume) (x-y) u := by
    have hd := (hp.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    change fderiv ℝ (p.normed volume ∘ fun w => x-w) y u = _
    rw [hd.fderiv]
    simp
  have eq (u : E n) (hu : ‖u‖ = 1) :
      (n:ℝ) * -dd u (proj Y u) x = ∫ y, fderiv ℝ φ y (X y) := by
    have h := hw φ hφ (fun y => p.nonneg_normed (x-y)) hm u hu
    rw [← h,project_moll p.hasCompactSupport_normed hp hX,← integral_neg]
    simp only [hder,neg_mul]
  intro v hv
  exact neg_injective (mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) ((eq v hv).trans (eq e he).symm))

abbrev Params (n : ℕ) := E n × (E n →L[ℝ] E n) × E n

def poly (z : E n) (p : Params n) (x : E n) := p.1 + p.2.1 (x-z) + Q p.2.2 (x-z)

def polyMap (z : E n) (S : Set (E n)) : Params n →ₗ[ℝ] (S → E n) where
  toFun p x := poly z p x
  map_add' p q := by
    funext x
    simp [poly,Q,inner_add_left,add_smul,smul_add]
    abel
  map_smul' c p := by
    funext x
    simp [poly,Q,real_inner_smul_left,smul_sub,smul_add,mul_smul]
    rw [smul_comm c (‖(x : E n) - z‖ ^ 2 / 2)]

lemma weak_poly (hn : 3 ≤ n) (hX : Continuous X) {z : E n} {K : Set (E n)}
    (hk : K ∈ 𝓝 z) (hw : Weak X K) :
    ∃ p : Params n, X =ᶠ[𝓝 z] poly z p := by
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp hk
  let r := R / 2
  have hr' : 0 < r := by unfold r; positivity
  have hw' : Weak X (closedBall z (r+r)) := by
    rw [show r+r = R by unfold r; ring]
    exact fun φ hφ hn' hs => hw φ hφ hn' (hs.trans hr)
  let S := ball z r
  let w := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hw0 (i : ℕ) : 0 < w i := by unfold w; positivity
  let p : ℕ → ContDiffBump (0 : E n) := fun i => ⟨w i / 2,w i,half_pos (hw0 i),half_lt_self (hw0 i)⟩
  have ht : Tendsto (fun i => (p i).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Y := fun i (x : S) => mollify ((p i).normed volume) X x
  have hy : Tendsto Y atTop (𝓝 (fun x : S => X x)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    have hh := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) ht hX x
    simpa only [Y,mollify,mulOp,convolution_flip] using! hh
  have hey : ∀ᶠ i in atTop, Y i ∈ LinearMap.range (polyMap z S) := by
    filter_upwards [ht.eventually (gt_mem_nhds hr')] with i hi
    obtain ⟨ρ,hρ,h⟩ := moll_ck hn hX (p i) (le_of_lt hi) hw'
    obtain ⟨b,hb⟩ := smooth_poly hn (smooth_moll hX (p i)) hρ
      isOpen_ball (convex_ball z r) h (mem_ball_self hr')
    let M := mollify ((p i).normed volume) X
    exact ⟨(M z,fderiv ℝ M z,b),funext fun x => (hb x x.property).symm⟩
  have hc := (LinearMap.range (polyMap z S)).closed_of_finiteDimensional
  obtain ⟨q,hq⟩ := hc.mem_of_tendsto hy hey
  refine ⟨q,?_⟩
  filter_upwards [ball_mem_nhds z hr'] with x hx
  exact (congrFun hq (⟨x,hx⟩ : S)).symm

lemma Sim.smul {A : E n →L[ℝ] E n} (ha : Sim A) (s : ℝ) : Sim (s • A) := by
  obtain ⟨t,U,hU,rfl⟩ := ha
  exact ⟨s*t,U,hU,(mul_smul s t _).symm⟩

set_option maxHeartbeats 600000 in
lemma local_dilation {f g : E n → E n} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : ∀ x, Sim (fderiv ℝ f x)) {z : E n}
    (hl : ∀ᶠ x in 𝓝 z, g (f x) = x) (hr : ∀ᶠ y in 𝓝 (f z), f (g y) = y) (a : E n) :
    ∃ K ∈ 𝓝 z, Weak (fun x => fderiv ℝ g (f x) (f x - a)) K := by
  let B := fun (t : ℝ) (x : E n) => a + Real.exp t • (f x - a)
  let F := fun (t : ℝ) (x : E n) => g (B t x)
  let D := fun (t : ℝ) (x : E n) => fderiv ℝ g (B t x) (Real.exp t • (f x - a))
  have hb : Continuous (Function.uncurry B) :=
    continuous_const.add ((Real.continuous_exp.comp continuous_fst).smul
      ((hf.continuous.comp continuous_snd).sub continuous_const))
  have hc : Continuous (Function.uncurry F) := hg.continuous.comp hb
  have hd : Continuous (Function.uncurry D) :=
    ((hg.continuous_fderiv one_ne_zero).comp hb).clm_apply
      ((Real.continuous_exp.comp continuous_fst).smul ((hf.continuous.comp continuous_snd).sub continuous_const))
  have hdt (t : ℝ) (x : E n) : HasDerivAt (fun s => F s x) (D t x) t := by
    have h : HasDerivAt (fun s => B s x) (Real.exp t • (f x - a)) t := by
      simpa [B] using! (((Real.hasDerivAt_exp t).smul_const (f x - a)).const_add a)
    exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
  have hF (t : ℝ) : ContDiff ℝ 1 (F t) := hg.comp (contDiff_const.add ((hf.sub (contDiff_const (c := a))).const_smul (Real.exp t)))
  obtain ⟨r,hpos,hL⟩ := nhds_basis_closedBall.eventually_iff.mp hl
  let L := closedBall z r
  have h0 : EqOn (F 0) id L := by
    intro x hx
    simpa [F,B,add_sub_cancel] using hL hx
  have hb0 : Tendsto (Function.uncurry B) (𝓝 ((0:ℝ),z)) (𝓝 (f z)) := by
    have h := (hb.continuousAt (x := ((0:ℝ),z))).tendsto
    have hz : Function.uncurry B ((0:ℝ),z) = f z := by simp [Function.uncurry,B,add_sub_cancel]
    rw [hz] at h
    exact h
  have hc0 : Tendsto (Function.uncurry F) (𝓝 ((0:ℝ),z)) (𝓝 z) := by
    have hz : Function.uncurry F ((0:ℝ),z) = z := h0 (mem_closedBall_self hpos.le)
    have h := (hc.continuousAt (x := ((0:ℝ),z))).tendsto
    rw [hz] at h
    exact h
  have h1 := (hb0.eventually (eventually_eventually_nhds.mpr hr)).and
    (hc0.eventually (show ∀ᶠ x in 𝓝 z, x ∈ L from closedBall_mem_nhds z hpos))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h1
  obtain ⟨ρ,hρ,hK⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (closedBall_mem_nhds z hpos))
  let K := closedBall z ρ
  have hsub : K ⊆ L := hK.trans inter_subset_right
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), LeftInvOn (F (-t)) (F t) K ∧ MapsTo (F t) K L ∧
      ∀ x ∈ K, Sim (fderiv ℝ (F t) x) := by
    filter_upwards [hU] with t ht
    have he (x) (hx : x ∈ K) : (∀ᶠ y in 𝓝 (B t x), f (g y) = y) ∧ F t x ∈ L :=
      hUV (a := (t,x)) ⟨ht,(hK hx).1⟩
    refine ⟨?_,fun x hx => (he x hx).2,?_⟩
    · intro x hx
      have hy : f (F t x) = B t x := (he x hx).1.self_of_nhds
      change g (a + Real.exp (-t) • (f (F t x)-a)) = x
      rw [hy,Real.exp_neg]
      unfold B
      rw [add_sub_cancel_left,inv_smul_smul₀ (Real.exp_ne_zero t),add_sub_cancel]
      exact hL (hsub hx)
    · intro x hx
      have hh := derinv hf hg (he x hx).1
      have hB := (((hf.differentiable one_ne_zero x).hasFDerivAt.sub_const a).const_smul (Real.exp t)).const_add a
      have hA : HasFDerivAt (F t) ((fderiv ℝ g (B t x)).comp (Real.exp t • fderiv ℝ f x)) x :=
        (hg.differentiable one_ne_zero _).hasFDerivAt.comp x hB
      rw [hA.fderiv]
      exact ((hs _).inv hh).comp ((hs x).smul _)
  refine ⟨K,closedBall_mem_nhds z hρ,?_⟩
  intro φ hφ hn hk v hv
  have h := weak_killing (isCompact_closedBall _ _) (isCompact_closedBall _ _) hsub hφ hn hk
    hF hc hd hdt h0 he v hv
  have hzero (x) (hx : x ∉ L) : fderiv ℝ φ x = 0 := by
    by_contra ht
    exact hx (hsub (hk (tsupport_fderiv_subset ℝ (subset_closure ht))))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) (f := fun x =>
      fderiv ℝ φ x v * ⟪v, D 0 x⟫_ℝ) (fun x hx => by simp [hzero x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) (f := fun x =>
      fderiv ℝ φ x (D 0 x)) (fun x hx => by simp [hzero x hx])] at h
  simpa [D,B,add_sub_cancel] using h

lemma poly_smooth (z : E n) (p : Params n) : ContDiff ℝ ω (poly z p) := by
  have hh : ContDiff ℝ ω (fun x : E n => x-z) := contDiff_id.sub contDiff_const
  have h1 : ContDiff ℝ ω (fun x : E n => ⟪p.2.2,x-z⟫_ℝ) := contDiff_const.inner ℝ hh
  have h2 : ContDiff ℝ ω (fun x : E n => ‖x-z‖^2 / 2) := (hh.norm_sq (𝕜 := ℝ)).div_const _
  have h3 := h1.smul hh
  exact (contDiff_const.add (p.2.1.contDiff.comp hh)).add (h3.sub (h2.smul_const p.2.2))

def Solves (f Y P : E n → E n) (z : E n) := ∀ᶠ x in 𝓝 z, fderiv ℝ f x (P x) = Y x

def HasLocal (f Y : E n → E n) :=
  ∀ z, fderiv ℝ f z ≠ 0 → ∃ p : Params n, Solves f Y (poly z p) z

variable {f Y : E n → E n}

lemma Sim.inj {A : E n →L[ℝ] E n} (ha : Sim A) (hn : A ≠ 0) : Function.Injective A := by
  obtain ⟨s,U,hU,rfl⟩ := ha
  have hs : s ≠ 0 := by intro h; exact hn (by rw [h,zero_smul])
  intro x y he
  exact U.injective (smul_right_injective _ hs he)

lemma propagate (hf : ContDiff ℝ 1 f) (hs : ∀ x, Sim (fderiv ℝ f x))
    (hY : Continuous Y) (hl : HasLocal f Y)
    (hreg : ∀ x, (∃ v, fderiv ℝ f x v = Y x) → fderiv ℝ f x ≠ 0)
    {z : E n} (hz : fderiv ℝ f z ≠ 0) :
    ∃ p : Params n, ∀ x, fderiv ℝ f x (poly z p x) = Y x := by
  obtain ⟨p,hp⟩ := hl z hz
  let S := {x | Solves f Y (poly z p) x}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  have hc : Continuous (fun x => fderiv ℝ f x (poly z p x)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply (poly_smooth z p).continuous
  have h0 : closure S ⊆ {x | fderiv ℝ f x (poly z p x) = Y x} :=
    closure_minimal (fun x hx => (show Solves f Y (poly z p) x from hx).self_of_nhds)
      (isClosed_eq hc hY)
  have hcl : IsClosed S := by
    refine isClosed_of_closure_subset ?_
    intro x hx
    have hr := hreg x ⟨poly z p x,h0 hx⟩
    obtain ⟨q,hq⟩ := hl x hr
    have hne : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ≠ 0 :=
      (hf.continuous_fderiv one_ne_zero).continuousAt.eventually_ne hr
    obtain ⟨y,⟨hy,hny⟩,hsy⟩ := mem_closure_iff_nhds.mp hx _
      (inter_mem (eventually_eventually_nhds.mpr hq) (eventually_eventually_nhds.mpr hne))
    have he : poly z p =ᶠ[𝓝 y] poly x q := by
      filter_upwards [show Solves f Y (poly z p) y from hsy,hy,hny] with w h1 h2 h3
      exact (hs w).inj h3 (h1.trans h2.symm)
    have hq' : AnalyticOnNhd ℝ (poly z p) univ :=
      fun _ _ => (poly_smooth z p).contDiffAt.analyticAt
    have eq := hq'.eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => (poly_smooth x q).contDiffAt.analyticAt) isPreconnected_univ (mem_univ y) he
    change Solves f Y (poly z p) x
    rw [show poly z p = poly x q from funext fun a => eq (mem_univ a)]
    exact hq
  have hall := IsClopen.eq_univ (s := S) ⟨hcl,ho⟩ ⟨z,hp⟩
  exact ⟨p,fun x => (show Solves f Y (poly z p) x from (show x ∈ S by rw [hall];trivial)).self_of_nhds⟩

lemma local_of_weak (hn : 3 ≤ n) (hf : ContDiff ℝ 1 f) (hs : ∀ x, Sim (fderiv ℝ f x))
    (hY : Continuous Y)
    (hw : ∀ g : E n → E n, ContDiff ℝ 1 g → ∀ z, (∀ᶠ y in 𝓝 z, g (f y) = y) →
      (∀ᶠ y in 𝓝 (f z), f (g y) = y) →
       ∃ K ∈ 𝓝 z, Weak (fun x => fderiv ℝ g (f x) (Y x)) K) : HasLocal f Y := by
  intro z hz
  obtain ⟨s,U,_,hsU⟩ := hs z
  have hs0 : s ≠ 0 := by intro he;exact hz (by rw [hsU,he,zero_smul])
  have hd : HasFDerivAt f (s • U.toContinuousLinearEquiv.toContinuousLinearMap) z :=
    hsU ▸ (hf.differentiable one_ne_zero z).hasFDerivAt
  obtain ⟨g,hg,hl,hr⟩ := chart hf hs0 hd
  obtain ⟨K,hK,h⟩ := hw g hg z hl hr
  have hc : Continuous (fun x => fderiv ℝ g (f x) (Y x)) :=
    ((hg.continuous_fderiv one_ne_zero).comp hf.continuous).clm_apply hY
  obtain ⟨p,hp⟩ := weak_poly hn hc hK h
  refine ⟨p,?_⟩
  filter_upwards [hp,hl,hf.continuous.continuousAt.eventually (eventually_eventually_nhds.mpr hr)]
      with x he hl' hr'
  have hh : fderiv ℝ f (g (f x)) (fderiv ℝ g (f x) (Y x)) = Y x :=
    congrArg (fun T => T (Y x)) (derinv hf hg hr')
  rw [hl',he] at hh
  exact hh

lemma no_singular (hn : 3 ≤ n) (hf : ContDiff ℝ 1 f) (hs : ∀ x, Sim (fderiv ℝ f x))
    {z : E n} (hz : fderiv ℝ f z ≠ 0) : ∀ x, fderiv ℝ f x ≠ 0 := by
  let a : E n := EuclideanSpace.single (⟨0,by omega⟩ : Fin n) (1:ℝ)
  have he : ‖a‖ = 1 := by simp [a]
  have hl : HasLocal f (fun _ => a) := local_of_weak hn hf hs continuous_const
    (fun g hg _ h1 h2 => local_weak hf hg hs h1 h2 a)
  have hr (x : E n) (h : ∃ v, fderiv ℝ f x v = a) : fderiv ℝ f x ≠ 0 := by
    obtain ⟨v,hv⟩ := h
    intro h0
    rw [← hv,h0] at he
    simp at he
  obtain ⟨p,hp⟩ := propagate hf hs continuous_const hl hr hz
  exact fun x => hr x ⟨_,hp x⟩

lemma dilation_poly (hn : 3 ≤ n) (hf : ContDiff ℝ 1 f) (hs : ∀ x, Sim (fderiv ℝ f x))
    (hr : ∀ x, fderiv ℝ f x ≠ 0) (z : E n) :
    ∃ p : Params n, ∀ x, fderiv ℝ f x (poly z p x) = f x - f z := by
  have hY : Continuous (fun x => f x - f z) := hf.continuous.sub continuous_const
  have hl := local_of_weak hn hf hs hY
    (fun g hg _ h1 h2 => local_dilation hf hg hs h1 h2 (f z))
  exact propagate hf hs hY hl (fun x _ => hr x) (hr z)

lemma tangent (hf : ContDiff ℝ 1 f) (hs : ∀ x, Sim (fderiv ℝ f x))
    (hr : ∀ x, fderiv ℝ f x ≠ 0) (z u : E n) (G : ℝ → E n) (hc : Continuous G)
    (he : ∀ t : ℝ, f (z + t • u) - f z =
      fderiv ℝ f (z + t • u) (t • G t)) : G 0 = u := by
  let l := fun t : ℝ => z + t • u
  have hl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have hl0 : l 0 = z := by simp [l]
  have hdl : HasDerivAt l u 0 := by
    simpa [l] using! (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z)
  have hd := (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hdl
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hct := ((((hf.continuous_fderiv one_ne_zero).comp hl).clm_apply hc).tendsto (0:ℝ))
  have heq : (fun t => fderiv ℝ f (l t) (G t)) =ᶠ[𝓝[≠] (0:ℝ)] slope (f ∘ l) 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht0
    rw [slope_def_module,sub_zero,Function.comp_apply,Function.comp_apply,hl0]
    change fderiv ℝ f (z+t • u) (G t) = t⁻¹ • (f (z+t • u)-f z)
    rw [he t,map_smul,inv_smul_smul₀ (show t ≠ 0 from ht0)]
  have he0 := tendsto_nhds_unique
    ((tendsto_nhdsWithin_of_tendsto_nhds hct).congr' heq) ht
  exact (hs _).inj (hr _) he0

lemma Q_smul (b u : E n) (t : ℝ) : Q b (t • u) = (t^2) • Q b u := by
  unfold Q
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,smul_sub,
    smul_smul,smul_smul,smul_smul]
  ring_nf

lemma zero_direction {b : E n} (hb : b ≠ 0) :
    ∃ u : E n, u ≠ 0 ∧ Q b u = -u := by
  let c := (-2:ℝ) / ‖b‖^2
  have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ hn)
  refine ⟨c • b,smul_ne_zero hc hb,?_⟩
  rw [Q_smul,Q,real_inner_self_eq_norm_sq,← sub_smul,smul_smul,← neg_smul]
  congr 1
  unfold c
  field_simp
  ring

lemma radial (hn : 3 ≤ n) (hf : ContDiff ℝ 1 f) (hs : ∀ x, Sim (fderiv ℝ f x))
    (hr : ∀ x, fderiv ℝ f x ≠ 0) (z x : E n) :
    fderiv ℝ f x (x-z) = f x - f z := by
  obtain ⟨⟨c,A,b⟩,hp⟩ := dilation_poly hn hf hs hr z
  have hc : c = 0 := by
    have hh := hp z
    simpa [poly,Q] using (hs z).inj (hr z) (show
        fderiv ℝ f z (poly z (c,A,b) z) = fderiv ℝ f z 0 by rw [hh,sub_self,map_zero])
  have hline (u : E n) (t : ℝ) :
      f (z + t • u) - f z =
        fderiv ℝ f (z + t • u) (t • (A u + t • Q b u)) := by
    rw [← hp,poly]
    simp only [hc,add_sub_cancel_left,zero_add,map_smul,Q_smul,smul_add,smul_smul,pow_two]
  have hA (u : E n) : A u = u := by
    have h := tangent hf hs hr z u (fun t => A u + t • Q b u)
      (continuous_const.add (continuous_id.smul continuous_const)) (hline u)
    simpa using h
  have hb : b = 0 := by
    by_contra hb
    obtain ⟨u,hu,hq⟩ := zero_direction hb
    have hz : f (z + u) = f z := by
      have hh := hline u 1
      simpa [hA u,hq,sub_eq_zero] using hh
    have hh := tangent hf hs hr (z+u) u (fun t => (-(1+t)) • u)
      ((continuous_const.add continuous_id).neg.smul continuous_const) (by
        intro t
        rw [hz,show z+u+t • u = z+(1+t) • u by rw [add_smul,one_smul,add_assoc],
          hline,hA,hq]
        congr 1
        module)
    have hu' : -u = u := by simpa using hh
    have htwo : (2:ℝ) • u = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp hu'
    exact smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hu htwo
  simpa [poly,hc,hA,hb,Q] using hp x

theorem finish (hn : 3 ≤ n) (hf : ContDiff ℝ 1 f) (hs : ∀ x, Sim (fderiv ℝ f x)) (x : E n) :
    f x = f 0 + fderiv ℝ f 0 x := by
  by_cases h : ∀ y, fderiv ℝ f y = 0
  · rw [h,zero_apply,add_zero]
    exact is_const_of_fderiv_eq_zero (hf.differentiable one_ne_zero) h x 0
  push Not at h
  obtain ⟨z,hz⟩ := h
  have he := radial hn hf hs (no_singular hn hf hs hz) x 0
  rw [zero_sub,map_neg,neg_eq_iff_eq_neg,neg_sub] at he
  rw [he]
  abel

end
end CL416

theorem OMA.solution : type_of% @OMA.S_mo_416026.main := by
  intro n hn f hf h
  have hs : ∀ x, CL416.Sim (fderiv ℝ f x) := by
    intro x
    obtain ⟨s,U,hU,hd⟩ := h x
    exact ⟨s,U,hU,hd.fderiv⟩
  obtain ⟨s,U,hU,he⟩ := hs 0
  refine ⟨f 0,s,U,hU,?_⟩
  intro x
  have hh := CL416.finish hn hf hs x
  rw [he] at hh
  exact hh
