/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), statement commit 3ba10aabc4bc3027b289508fd3a583c55f3ec4a5, based on the MathOverflow question by Ali Taghavi (https://mathoverflow.net/questions/301200).
Proof adapted from Evan Smith (@evnsnclr), lefttosolve2/open-math-agents PR #228383.
Source: https://github.com/evnsnclr/open-math-agents/blob/27e47140118acd6bdb1f459ffa67850a76ec09ee/proofs/mo-301200.lean
Source commit: 27e47140118acd6bdb1f459ffa67850a76ec09ee
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_301200

/-
Crux: For every finite-dimensional real normed space E, every open W ⊆ E,
every F : E → E smooth on W, and every p ∈ W, there exist an open P ⊆ W
containing p, a real ε > 0, and Φ : E × ℝ → E smooth on P × (-ε, ε)
such that for every q ∈ P, Φ(q,0) = q, and for every q ∈ P and
t ∈ (-ε, ε), Φ(q,t) ∈ W and (d/dt) Φ(q,t) = F(Φ(q,t)).
Apply this to the geodesic spray with initial positions and velocities
along a transverse segment.
-/

open scoped BigOperators ContDiff Matrix Topology
open Set Filter ContinuousLinearMap

namespace OMA.Mo301200

variable {K E G : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private def postcomp (F : E → G) (hF : Continuous F) (u : C(K, E)) : C(K, G) :=
  (⟨F, hF⟩ : C(E, G)).comp u

private noncomputable def pointwiseApp :
    C(K, E →L[ℝ] G) →L[ℝ] C(K, E) →L[ℝ] C(K, G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : C(K, E →L[ℝ] G)) (u : C(K, E)) =>
      (⟨fun k => a k (u k), a.continuous.clm_apply u.continuous⟩ : C(K, G)))
      (by intros; ext; simp [add_apply])
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp))
    1 (by
      intro a u
      rw [one_mul]
      change ‖(⟨fun k => a k (u k), _⟩ : C(K, G))‖ ≤ ‖a‖ * ‖u‖
      refine (ContinuousMap.norm_le (⟨fun k => a k (u k),
        a.continuous.clm_apply u.continuous⟩ : C(K, G))
        (mul_nonneg (norm_nonneg a) (norm_nonneg u))).2 fun k => ?_
      exact ((a k).le_opNorm (u k)).trans
        (mul_le_mul (a.norm_coe_le_norm k) (u.norm_coe_le_norm k)
          (norm_nonneg _) (norm_nonneg _)))

-- A uniform derivative estimate on a compact ball controls composition in the supremum norm.
private theorem postcomp_hasFDerivAt {F : E → G}
    (hF : ContDiff ℝ ∞ F) (u : C(K, E)) :
    HasFDerivAt (postcomp F hF.continuous)
      (pointwiseApp (postcomp (fderiv ℝ F) (hF.continuous_fderiv (by simp)) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont := hF.continuous_fderiv (by simp)
  have hcompact : IsCompact (Metric.closedBall (0 : E) (‖u‖ + 1)) :=
    isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδbound⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hcont.continuousOn) c hc
  refine Filter.mem_of_superset (Metric.ball_mem_nhds u (lt_min hδ zero_lt_one)) ?_
  intro v hv
  have hv' : ‖v - u‖ < min δ 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro k
  have hk : ‖v k - u k‖ ≤ ‖v - u‖ := (v - u).norm_coe_le_norm k
  have hu : u k ∈ Metric.closedBall (0 : E) (‖u‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [u.norm_coe_le_norm k]
  have hmem : ∀ z ∈ Metric.closedBall (u k) ‖v - u‖,
      z ∈ Metric.closedBall (0 : E) (‖u‖ + 1) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z (u k) 0).trans (by
      linarith [show dist (u k) 0 ≤ ‖u‖ by simpa using u.norm_coe_le_norm k,
        hv'.trans_le (min_le_right δ 1)])
  have hdiff : ∀ z : E, HasFDerivAt (fun y => F y - fderiv ℝ F (u k) y)
      (fderiv ℝ F z - fderiv ℝ F (u k)) z := fun z =>
    ((hF.differentiable (by simp) z).hasFDerivAt).sub (ContinuousLinearMap.hasFDerivAt _)
  have hbound : ∀ z ∈ Metric.closedBall (u k) ‖v - u‖,
      ‖fderiv ℝ F z - fderiv ℝ F (u k)‖ ≤ c := by
    intro z hz
    rw [← dist_eq_norm]
    exact (hδbound z (hmem z hz) (u k) hu
      ((Metric.mem_closedBall.mp hz).trans_lt (hv'.trans_le (min_le_left δ 1)))).le
  have hm := (convex_closedBall (u k) ‖v - u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hdiff z).hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg (v - u)))
    (show v k ∈ Metric.closedBall (u k) ‖v - u‖ by simpa [Metric.mem_closedBall, dist_eq_norm] using hk)
  change ‖F (v k) - F (u k) - fderiv ℝ F (u k) (v k - u k)‖ ≤ c * ‖v - u‖
  rw [map_sub]
  calc
    _ = ‖(F (v k) - fderiv ℝ F (u k) (v k)) -
          (F (u k) - fderiv ℝ F (u k) (u k))‖ := congrArg norm (by abel)
    _ ≤ c * ‖v k - u k‖ := hm
    _ ≤ c * ‖v - u‖ := mul_le_mul_of_nonneg_left hk hc.le

private theorem postcomp_contDiff_nat (n : ℕ) {F : E → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ n (postcomp (K := K) F hF.continuous) := by
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u =>
      (postcomp_hasFDerivAt hF u).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hd := fun u : C(K, E) => postcomp_hasFDerivAt hF u
    refine ⟨fun u => (hd u).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (postcomp F hF.continuous) =
        fun u : C(K, E) => pointwiseApp
          (postcomp (fderiv ℝ F) (hF.continuous_fderiv (by simp)) u) :=
      funext fun u => (hd u).fderiv
    rw [he]
    exact (pointwiseApp (K := K) (E := E) (G := G)).contDiff.comp
      (ih ((contDiff_infty_iff_fderiv.mp hF).2))

private theorem postcomp_contDiff {F : E → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (postcomp (K := K) F hF.continuous) :=
  contDiff_infty.mpr fun n => postcomp_contDiff_nat n hF

open MeasureTheory intervalIntegral

private abbrev FlowInterval := Icc (-1 : ℝ) 1

private theorem zero_mem_flowInterval : (0 : ℝ) ∈ FlowInterval := by norm_num [FlowInterval]

private def flowOne : FlowInterval := ⟨1, right_mem_Icc.mpr (by norm_num)⟩

private noncomputable def clampTime : ℝ → FlowInterval := projIcc (-1) 1 (by norm_num)

private theorem clampTime_continuous : Continuous clampTime := continuous_projIcc

private theorem clampTime_apply (s : FlowInterval) : clampTime s = s :=
  projIcc_of_mem (by norm_num) s.property

private theorem uIcc_subset_flowInterval (s : FlowInterval) : uIcc (0 : ℝ) (s : ℝ) ⊆ FlowInterval := by
  apply uIcc_subset_Icc zero_mem_flowInterval s.property

variable [CompleteSpace E]

private noncomputable def pathIntegral :
    C(FlowInterval, E) →L[ℝ] C(FlowInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun s => ∫ r in 0..(s : ℝ), u (clampTime r),
        (differentiable_integral_of_continuous
          (u.continuous.comp clampTime_continuous)).continuous.comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext s
        exact integral_add ((u.continuous.comp clampTime_continuous).intervalIntegrable _ _)
          ((v.continuous.comp clampTime_continuous).intervalIntegrable _ _)
      map_smul' := by
        intro a u
        ext s
        exact intervalIntegral.integral_smul a (fun r => u (clampTime r)) }
    1 (by
      intro u
      change ‖(⟨fun s => ∫ r in 0..(s : ℝ), u (clampTime r), _⟩ : C(FlowInterval, E))‖ ≤ 1 * ‖u‖
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
      change ‖∫ r in 0..(s : ℝ), u (clampTime r)‖ ≤ ‖u‖
      refine (norm_integral_le_of_norm_le_const fun r _ => u.norm_coe_le_norm (clampTime r)).trans ?_
      simp only [sub_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr s.property))

private noncomputable def constPath : E →L[ℝ] C(FlowInterval, E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (by
      intro x
      change ‖ContinuousMap.const FlowInterval x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl)

private theorem smoothInverseOn {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} {a : A} {L : A ≃L[ℝ] B}
    (_hf : ContDiffAt ℝ ∞ f a) (hL : HasFDerivAt f (L : A →L[ℝ] B) a)
    (W : Set A) (hW : IsOpen W) (haW : a ∈ W)
    (hsm : ContDiffOn ℝ ∞ f W)
    (e : OpenPartialHomeomorph A B) (he : (e : A → B) = f) (ha : a ∈ e.source) :
    ∃ T : Set B, IsOpen T ∧ f a ∈ T ∧ T ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm T := by
  let R : Set (A →L[ℝ] B) := Set.range ((↑) : (A ≃L[ℝ] B) → A →L[ℝ] B)
  let S := W ∩ (fderiv ℝ f) ⁻¹' R
  have hS : IsOpen S := (hsm.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage
    hW ContinuousLinearEquiv.isOpen
  have haS : a ∈ S := ⟨haW, ⟨L, hL.fderiv.symm⟩⟩
  let T := e.target ∩ e.symm ⁻¹' S
  have hT : IsOpen T := e.continuousOn_symm.isOpen_inter_preimage e.open_target hS
  have haT : f a ∈ T := by
    rw [← he]
    exact ⟨e.map_source ha, by simpa only [mem_preimage, e.left_inv ha] using haS⟩
  refine ⟨T, hT, haT, inter_subset_left, fun y hy => ?_⟩
  have hyW : e.symm y ∈ W := hy.2.1
  obtain ⟨M, hM⟩ := hy.2.2
  have hyS := hsm.contDiffAt (hW.mem_nhds hyW)
  have hyM := (hyS.differentiableAt (by simp)).hasFDerivAt
  rw [← hM] at hyM
  rw [← he] at hyM hyS
  exact (e.contDiffAt_symm hy.1 hyM hyS).contDiffWithinAt

private noncomputable def rescaledPath (u : C(FlowInterval, E)) (r : ℝ) : C(FlowInterval, E) :=
  ⟨fun s => u (clampTime (r * s)), u.continuous.comp
    (clampTime_continuous.comp (continuous_const.mul continuous_subtype_val))⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in private theorem norm_rescaledPath_sub_const_le (u : C(FlowInterval, E)) (r : ℝ) (p : E) :
    ‖rescaledPath u r - constPath p‖ ≤ ‖u - constPath p‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s =>
    (u - constPath p).norm_coe_le_norm (clampTime (r * s))

private theorem scaledTime_mem {r : ℝ} (hr : |r| ≤ 1) (s : FlowInterval) :
    r * (s : ℝ) ∈ FlowInterval := by
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_mul hr (abs_le.mpr s.property) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [FiniteDimensional ℝ E] in private theorem rescaledPath_eq {F : E → E} (hF : Continuous F) {q : E} {T r : ℝ}
    (u : C(FlowInterval, E)) (hr : |r| ≤ 1)
    (hu : u = constPath q + T • pathIntegral (postcomp F hF u)) :
    rescaledPath u r =
      constPath q + (T * r) • pathIntegral (postcomp F hF (rescaledPath u r)) := by
  ext s
  let s' : FlowInterval := ⟨r * (s : ℝ), scaledTime_mem hr s⟩
  have hcl : clampTime (r * (s : ℝ)) = s' := clampTime_apply s'
  have hEq := congrArg (fun f : C(FlowInterval, E) => f s') hu
  change u s' = q + T • ∫ z in 0..(s' : ℝ), F (u (clampTime z)) at hEq
  change u (clampTime (r * (s : ℝ))) =
    q + (T * r) • ∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))
  rw [hcl, hEq, mul_smul]
  congr 2
  change (∫ z in 0..r * (s : ℝ), F (u (clampTime z))) =
    r • ∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))
  have hsub :
      (∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))) =
      ∫ z in 0..(s : ℝ), F (u (clampTime (r * z))) := by
    apply intervalIntegral.integral_congr
    intro z hz
    have hz' := uIcc_subset_flowInterval s hz
    change F (u (clampTime (r * (clampTime z : ℝ)))) = F (u (clampTime (r * z)))
    rw [show clampTime z = ⟨z, hz'⟩ from projIcc_of_mem (by norm_num) hz']
  rw [hsub]
  symm
  simpa only [mul_zero] using
    (smul_integral_comp_mul_left (fun z => F (u (clampTime z))) (a := 0) (b := s) r)

-- A time-scaled integral equation gives smooth dependence on the initial point and time.
private theorem smoothFlowGlobal (F : E → E) (hF : ContDiff ℝ ∞ F) (p : E) :
    ∃ (P : Set E) (ε : ℝ) (Φ : E × ℝ → E),
      IsOpen P ∧ p ∈ P ∧ 0 < ε ∧ ContDiffOn ℝ ∞ Φ (P ×ˢ Ioo (-ε) ε) ∧
      ∀ q ∈ P, Φ (q, 0) = q ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun t' => Φ (q, t')) (F (Φ (q,t))) t := by
  let B := C(FlowInterval, E)
  let J : B → B := fun u => pathIntegral (postcomp F hF.continuous u)
  have hJ : ContDiff ℝ ∞ J := (pathIntegral (E := E)).contDiff.comp (postcomp_contDiff hF)
  let f : (E × ℝ) × B → (E × ℝ) × B := fun z =>
    (z.1, z.2 - constPath z.1.1 - z.1.2 • J z.2)
  let b : (E × ℝ) × B := ((p, 0), constPath p)
  let D : E × ℝ →L[ℝ] B := -(constPath.comp (fst ℝ E ℝ) +
    (snd ℝ E ℝ).smulRight (J (constPath p)))
  let L : ((E × ℝ) × B) ≃L[ℝ] ((E × ℝ) × B) :=
    (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _) D
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    fun_prop
  have hL : HasFDerivAt f (L : ((E × ℝ) × B) →L[ℝ] ((E × ℝ) × B)) b := by
    have h₁ := (fst ℝ (E × ℝ) B).hasFDerivAt (x := b)
    have h₂ := (snd ℝ (E × ℝ) B).hasFDerivAt (x := b)
    have hq := (constPath.comp ((fst ℝ E ℝ).comp (fst ℝ (E × ℝ) B))).hasFDerivAt (x := b)
    have ht := ((snd ℝ E ℝ).comp (fst ℝ (E × ℝ) B)).hasFDerivAt (x := b)
    have hJu := ((hJ.differentiable (by simp) (constPath p)).hasFDerivAt).comp b h₂
    have h := h₁.prodMk ((h₂.sub hq).sub (ht.smul hJu))
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext
    · rfl
    · symm
      change y.2 + D y.1 =
        y.2 - constPath y.1.1 -
          ((0 : ℝ) • (fderiv ℝ J (constPath p) y.2) + y.1.2 • J (constPath p))
      simp only [D, neg_apply, add_apply, comp_apply, smulRight_apply,
        zero_smul, zero_add]
      abel
  have hfb : f b = ((p, 0), 0) := by simp [f, b]
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hL (by simp)
  have he : (e : (E × ℝ) × B → (E × ℝ) × B) = f := rfl
  have hb : b ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp)
  obtain ⟨T, hT, hfbT, hTt, heSmooth⟩ :=
    smoothInverseOn hf.contDiffAt hL univ isOpen_univ (mem_univ _) hf.contDiffOn e he hb
  let S := (fun z : E × ℝ => (z, (0 : B))) ⁻¹' T
  let Y : E × ℝ → B := fun z => (e.symm (z, 0)).2
  have hS : IsOpen S := hT.preimage (continuous_id.prodMk continuous_const)
  have hbase : (p, (0 : ℝ)) ∈ S := by simpa only [S, mem_preimage, ← hfb] using hfbT
  have hY : ContDiffOn ℝ ∞ Y S := (contDiff_snd.contDiffOn.comp
    (heSmooth.comp (by fun_prop) fun _ hz => hz) (mapsTo_univ _ _))
  have hYbase : Y (p, 0) = constPath p := by
    change (e.symm ((p, 0), 0)).2 = _
    rw [← hfb, ← he, e.left_inv hb]
  have hgraph : ∀ z ∈ S, (z, Y z) ∈ e.source ∧ f (z, Y z) = (z, (0 : B)) := by
    intro z hz
    have hzT := hTt hz
    have h := e.right_inv hzT
    have hfst : (e.symm (z, 0)).1 = z := congrArg Prod.fst h
    have heq : (z, Y z) = e.symm (z, 0) := Prod.ext hfst.symm rfl
    rw [heq]
    exact ⟨e.map_target hzT, h⟩
  have heqn : ∀ z ∈ S, Y z = constPath z.1 + z.2 • J (Y z) := by
    intro z hz
    have hz' : Y z - constPath z.1 - z.2 • J (Y z) = 0 := congrArg Prod.snd (hgraph z hz).2
    exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub, hz'])
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hb)
  have hclose : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), z ∈ S ∧ dist (Y z) (constPath p) < δ := by
    have hcy := hY.continuousOn.continuousAt (hS.mem_nhds hbase)
    have ht := hcy (Metric.ball_mem_nhds (Y (p, 0)) hδ)
    rw [hYbase] at ht
    filter_upwards [hS.mem_nhds hbase, ht] with z hz1 hz2 using ⟨hz1, hz2⟩
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp hclose
  let R := min ρ δ
  let ε := R / 2
  let P := Metric.ball p R
  have hR : 0 < R := lt_min hρ hδ
  have hε : 0 < ε := half_pos hR
  have hεR : ε < R := half_lt_self hR
  have hparams : ∀ q ∈ P, ∀ t ∈ Metric.ball (0 : ℝ) R,
      (q,t) ∈ S ∧ ‖Y (q,t) - constPath p‖ < δ := by
    intro q hq t ht
    have hball : (q,t) ∈ Metric.ball (p, (0 : ℝ)) R := by
      rw [← ball_prod_same]
      exact ⟨hq, ht⟩
    have hh := hρb (Metric.ball_subset_ball (min_le_left ρ δ) hball)
    exact ⟨hh.1, (dist_eq_norm (Y (q,t)) (constPath p)) ▸ hh.2⟩
  have hts : ∀ t ∈ Ioo (-ε) ε, t ∈ Metric.ball (0 : ℝ) R := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans hεR
  have hεball : ε ∈ Metric.ball (0 : ℝ) R := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using hεR
  let Φ : E × ℝ → E := fun z => Y z flowOne
  refine ⟨P, ε, Φ, Metric.isOpen_ball, Metric.mem_ball_self hR, hε, ?_, ?_⟩
  · exact ((ContinuousMap.evalCLM ℝ flowOne (M := E)).contDiff.comp_contDiffOn hY).mono
      (fun z hz => (hparams z.1 hz.1 z.2 (hts z.2 hz.2)).1)
  intro q hq
  have hq0 := heqn (q, 0) (hparams q hq 0 (Metric.mem_ball_self hR)).1
  have hzero : Φ (q, 0) = q := by
    change Y (q, 0) flowOne = q
    have hh : Y (q, 0) = constPath q := hq0.trans (by rw [zero_smul, add_zero])
    exact congrArg (fun v : B => v flowOne) hh
  refine ⟨hzero, fun t ht => ?_⟩
  let u := Y (q, ε)
  have hu := heqn (q, ε) (hparams q hq ε hεball).1
  -- Uniqueness of the local inverse identifies the paths at smaller times by rescaling.
  have heval : ∀ t' ∈ Ioo (-ε) ε, Φ (q,t') = u (clampTime (t' / ε)) := by
    intro t' ht'
    let r := t' / ε
    have hr : |r| ≤ 1 := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
      exact (abs_lt.mpr ht').le
    have hrε : ε * r = t' := by
      dsimp [r]
      field_simp
    have hres := rescaledPath_eq hF.continuous u hr hu
    rw [hrε] at hres
    have hz : (q,t') ∈ S := (hparams q hq t' (hts t' ht')).1
    have hsrc : ((q,t'), rescaledPath u r) ∈ e.source := by
      apply hδb
      change ((q,t'), rescaledPath u r) ∈ Metric.ball ((p, (0 : ℝ)), constPath p) δ
      rw [← ball_prod_same]
      refine ⟨?_, ?_⟩
      · apply Metric.ball_subset_ball (min_le_right ρ δ)
        rw [← ball_prod_same]
        exact ⟨hq, hts t' ht'⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_rescaledPath_sub_const_le u r p).trans_lt (hparams q hq ε hεball).2
    have hy : f ((q,t'), rescaledPath u r) = ((q,t'), 0) := by
      change ((q,t'), rescaledPath u r - constPath q - t' • J (rescaledPath u r)) = _
      rw [← sub_add_eq_sub_sub, sub_eq_zero.mpr hres]
    have hsame := e.injOn (hgraph (q,t') hz).1 hsrc
      ((hgraph (q,t') hz).2.trans hy.symm)
    change Y (q,t') flowOne = _
    have hss : Y (q,t') = rescaledPath u r := congrArg Prod.snd hsame
    rw [hss]
    change u (clampTime (r * 1)) = u (clampTime r)
    rw [mul_one]
  have hre : ∀ t' ∈ Ioo (-ε) ε,
      Φ (q,t') = q + ε • ∫ z in 0..(t' / ε), F (u (clampTime z)) := by
    intro t' ht'
    rw [heval t' ht']
    have hr : t' / ε ∈ FlowInterval := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
      exact (abs_lt.mpr ht').le
    have hv := congrArg (fun U : B => U (clampTime (t' / ε))) hu
    change u (clampTime (t' / ε)) =
      q + ε • ∫ z in 0..(clampTime (t' / ε) : ℝ), F (u (clampTime z)) at hv
    have hcoe : ((clampTime (t' / ε) : FlowInterval) : ℝ) = t' / ε :=
      congrArg Subtype.val (projIcc_of_mem (by norm_num) hr)
    simpa only [hcoe] using hv
  have hc : Continuous (fun z => F (u (clampTime z))) :=
    hF.continuous.comp (u.continuous.comp clampTime_continuous)
  have hder := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (t / ε))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have htdiv : HasDerivAt (fun z : ℝ => z / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
  have hd : HasDerivAt (fun t' => q + ε • ∫ z in 0..(t' / ε), F (u (clampTime z)))
      (ε • ((1 / ε) • F (u (clampTime (t / ε))))) t := by
    exact ((hder.scomp t htdiv).const_smul ε).const_add q
  rw [← heval t ht] at hd
  have hcoef : ε • ((1 / ε) • F (Φ (q,t))) = F (Φ (q,t)) := by
    rw [smul_smul, mul_one_div_cancel hε.ne', one_smul]
  rw [hcoef] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioo (-ε) ε, isOpen_Ioo.mem_nhds ht, fun z hz => hre z hz⟩)

private theorem smoothFlow {W : Set E} (hW : IsOpen W) {F : E → E}
    (hF : ContDiffOn ℝ ∞ F W) {p : E} (hp : p ∈ W) :
    ∃ (P : Set E) (ε : ℝ) (Φ : E × ℝ → E),
      IsOpen P ∧ p ∈ P ∧ P ⊆ W ∧ 0 < ε ∧
      ContDiffOn ℝ ∞ Φ (P ×ˢ Ioo (-ε) ε) ∧
      ∀ q ∈ P, Φ (q, 0) = q ∧ ∀ t ∈ Ioo (-ε) ε,
        Φ (q, t) ∈ W ∧ HasDerivAt (fun t' => Φ (q, t')) (F (Φ (q,t))) t := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hp)
  let φ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let G : E → E := fun x => φ x • F x
  have hg : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · exact φ.contDiffAt.smul (hF.contDiffAt (hW.mem_nhds hx))
    · have ht : x ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro h
        apply hx
        apply hrW
        have hh := Metric.mem_closedBall.mp h
        exact lt_of_le_of_lt hh (by change r / 2 < r; linarith)
      exact contDiffAt_const.congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp ht).mono fun y hy => by
          change G y = (0 : E)
          change φ y = 0 at hy
          simp [G, hy])
  obtain ⟨P₀, ε₀, Φ, hP, hpP, hε, hΦ, hflow⟩ := smoothFlowGlobal G hg p
  have hI : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_neg_of_pos hε, hε⟩
  let O := P₀ ×ˢ Ioo (-ε₀) ε₀
  have hO : IsOpen O := hP.prod isOpen_Ioo
  have hpO : (p, (0 : ℝ)) ∈ O := ⟨hpP, hI⟩
  have hcont := hΦ.continuousOn.continuousAt (hO.mem_nhds hpO)
  have hφ : ∀ᶠ q in 𝓝 p, q ∈ W ∧ G q = F q := by
    filter_upwards [hW.mem_nhds hp, φ.eventuallyEq_one] with q hq h
    exact ⟨hq, by change φ q = 1 at h; simp [G, h]⟩
  have hgood : ∀ᶠ z : E × ℝ in 𝓝 (p, (0 : ℝ)),
      z ∈ O ∧ z.1 ∈ W ∧ Φ z ∈ W ∧ G (Φ z) = F (Φ z) := by
    have hφ' : ∀ᶠ y in 𝓝 (Φ (p, 0)), y ∈ W ∧ G y = F y := by simpa only [(hflow p hpP).1] using hφ
    filter_upwards [hO.mem_nhds hpO, continuous_fst.continuousAt (hW.mem_nhds hp),
      hcont hφ'] with z hz hzw hy using ⟨hz, hzw, hy⟩
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp hgood
  let P := Metric.ball p δ
  have hz : ∀ q ∈ P, ∀ t ∈ Ioo (-δ) δ,
      (q,t) ∈ O ∧ q ∈ W ∧ Φ (q,t) ∈ W ∧ G (Φ (q,t)) = F (Φ (q,t)) := by
    intro q hq t ht
    apply hδb
    rw [← ball_prod_same]
    exact ⟨hq, by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  refine ⟨P, δ, Φ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
    fun q hq => (hz q hq 0 h0).2.1, hδ,
    hΦ.mono (fun z hz' => (hz z.1 hz'.1 z.2 hz'.2).1), ?_⟩
  intro q hq
  refine ⟨(hflow q (hz q hq 0 h0).1.1).1, fun t ht => ?_⟩
  obtain ⟨⟨hqP, htI⟩, -, hΦW, hGF⟩ := hz q hq t ht
  exact ⟨hΦW, hGF ▸ (hflow q hqP).2 t htI⟩

open OMA.S_mo_301200
private noncomputable def e (i : Fin 2) : Plane := Pi.single i 1

private theorem mSym {U : Set Plane} {g : MetricField} (hg : IsRiemannianMetricOn U g)
    {x : Plane} (hx : x ∈ U) (i j : Fin 2) : g x i j = g x j i := by
  have h := (hg.2 x hx).isHermitian.apply i j
  simpa using h.symm

private theorem mPos {g : MetricField} {x : Plane} (hg : (g x).PosDef)
    {u : Plane} (hu : u ≠ 0) : 0 < metricPairing g x u u := by
  have hp := hg.dotProduct_mulVec_pos hu
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hp
  simp only [Pi.star_apply, star_trivial] at hp
  have H : metricPairing g x u u =
      u 0 * (g x 0 0 * u 0 + g x 0 1 * u 1) +
      u 1 * (g x 1 0 * u 0 + g x 1 1 * u 1) := by
    simp only [metricPairing, Fin.sum_univ_two]
    ring
  rwa [H]

private theorem mDerivSym {U : Set Plane} {g : MetricField} (hU : IsOpen U)
    (hg : IsRiemannianMetricOn U g) {x : Plane} (hx : x ∈ U)
    (i j k : Fin 2) :
    coordDeriv (fun z => g z i j) x k = coordDeriv (fun z => g z j i) x k := by
  have H : (fun z => g z i j) =ᶠ[𝓝 x] fun z => g z j i :=
    by filter_upwards [hU.mem_nhds hx] with z hz using mSym hg hz i j
  rw [coordDeriv, coordDeriv, H.fderiv_eq]

private noncomputable def loweredFormula (g : MetricField) (x : Plane) (i j k : Fin 2) :=
  coordDeriv (fun z => g z j i) x k +
  coordDeriv (fun z => g z k i) x j -
  coordDeriv (fun z => g z j k) x i

private theorem lowerChristoffel {g : MetricField} {x : Plane} (hg : (g x).PosDef)
    (i j k : Fin 2) :
    ∑ m, g x i m * christoffel g x m j k = (1 / 2) * loweredFormula g x i j k := by
  have hmat := Matrix.mul_nonsing_inv (g x) ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  have hinv (l : Fin 2) :
      ∑ m, g x i m * (g x)⁻¹ m l = if i = l then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun a : Matrix (Fin 2) (Fin 2) ℝ => a i l) hmat
  change ∑ m, g x i m * ((1 / 2) *
      ∑ l, (g x)⁻¹ m l * loweredFormula g x l j k) = _
  calc
    _ = (1 / 2) * ∑ l, (∑ m, g x i m * (g x)⁻¹ m l) * loweredFormula g x l j k := by
      simp only [Fin.sum_univ_two]
      ring
    _ = _ := by simp [hinv]

private theorem metricCompatibilityCoord {U : Set Plane} {g : MetricField}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) {x : Plane} (hx : x ∈ U)
    (i j k : Fin 2) :
    coordDeriv (fun z => g z i j) x k =
      (∑ m, g x j m * christoffel g x m i k) +
      (∑ m, g x i m * christoffel g x m j k) := by
  rw [lowerChristoffel (hg.2 x hx), lowerChristoffel (hg.2 x hx)]
  unfold loweredFormula
  rw [mDerivSym hU hg hx j i k, mDerivSym hU hg hx k j i, mDerivSym hU hg hx k i j]
  ring

private theorem decomposePlane (u : Plane) : u = u 0 • e 0 + u 1 • e 1 := by
  funext i
  fin_cases i <;> simp [e]

private theorem directionalMetric {U : Set Plane} {g : MetricField}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) {x : Plane} (hx : x ∈ U)
    (i j : Fin 2) (w : Plane) :
    fderiv ℝ (fun z => g z i j) x w =
      ∑ m, (g x j m * (∑ k, christoffel g x m i k * w k) +
        g x i m * (∑ k, christoffel g x m j k * w k)) := by
  conv_lhs => rw [decomposePlane w]
  simp only [map_add, map_smul, smul_eq_mul]
  change w 0 * coordDeriv (fun z => g z i j) x 0 +
    w 1 * coordDeriv (fun z => g z i j) x 1 = _
  rw [metricCompatibilityCoord hU hg hx i j 0, metricCompatibilityCoord hU hg hx i j 1]
  simp only [Fin.sum_univ_two]
  ring

-- Metric compatibility along a parametrized curve.
private theorem dMetricPair {U : Set Plane} {g : MetricField}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g)
    {x u v : ℝ → Plane} {t : ℝ} {w u' v' : Plane}
    (hx : x t ∈ U) (hw : HasDerivAt x w t) (hu' : HasDerivAt u u' t)
    (hv' : HasDerivAt v v' t) :
    HasDerivAt (fun s => metricPairing g (x s) (u s) (v s))
      (metricPairing g (x t) (u' + connectionTerm g (x t) (u t) w) (v t) +
       metricPairing g (x t) (u t) (v' + connectionTerm g (x t) (v t) w)) t := by
  have hd (i j : Fin 2) :
      HasDerivAt (fun s => g (x s) i j) (fderiv ℝ (fun z => g z i j) (x t) w) t :=
    (((hg.1 i j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hw
  have hu (i : Fin 2) : HasDerivAt (fun s => u s i) (u' i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hu'
  have hv (j : Fin 2) : HasDerivAt (fun s => v s j) (v' j) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).hasFDerivAt.comp_hasDerivAt t hv'
  have H := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => HasDerivAt.sum (u := Finset.univ)
      (fun j _ => ((hd i j).mul (hu i)).mul (hv j)))
  have hcalc := H.congr_of_eventuallyEq (show (fun s => metricPairing g (x s) (u s) (v s)) =ᶠ[𝓝 t] _ from
    Filter.Eventually.of_forall fun s => by simp only [metricPairing, Finset.sum_apply, Pi.mul_apply])
  apply hcalc.congr_deriv
  simp only [metricPairing, connectionTerm, Pi.add_apply, Pi.mul_apply, directionalMetric hU hg hx,
    Fin.sum_univ_two, mSym hg hx (1 : Fin 2) (0 : Fin 2)]
  ring

private theorem gamma_smooth {U : Set Plane} {g : MetricField} (hU : IsOpen U)
    (hg : IsRiemannianMetricOn U g) (i j k : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => christoffel g x i j k) U := by
  have hdet : ContDiffOn ℝ ∞ (fun x => (g x).det) U := by
    simp only [Matrix.det_fin_two]
    exact ((hg.1 _ _).mul (hg.1 _ _)).sub ((hg.1 _ _).mul (hg.1 _ _))
  have hdetInv : ContDiffOn ℝ ∞ (fun x => (g x).det⁻¹) U :=
    hdet.inv fun x hx => isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hg.2 x hx).isUnit)
  have hAdj (j k : Fin 2) : ContDiffOn ℝ ∞ (fun x => (g x).adjugate j k) U := by
    have he (a b : Fin 2) :
        ContDiffOn ℝ ∞ (fun x => ((g x).updateRow k (Pi.single j 1)) a b) U := by
      simp only [Matrix.updateRow_apply]
      split <;> first | exact contDiffOn_const | exact hg.1 _ _
    simp only [Matrix.adjugate_apply, Matrix.det_fin_two]
    exact ((he _ _).mul (he _ _)).sub ((he _ _).mul (he _ _))
  have hInv (a b : Fin 2) : ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ a b) U := by
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
    exact hdetInv.mul (hAdj _ _)
  have hD (a b c : Fin 2) : ContDiffOn ℝ ∞ (fun x => coordDeriv (fun y => g y a b) x c) U :=
    ((hg.1 a b).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  unfold christoffel
  simp only [Fin.sum_univ_two]
  exact contDiffOn_const.mul
    (((hInv _ _).mul (((hD _ _ _).add (hD _ _ _)).sub (hD _ _ _))).add
      ((hInv _ _).mul (((hD _ _ _).add (hD _ _ _)).sub (hD _ _ _))))

private noncomputable def covDer (g : MetricField) (X : Plane → Plane) (x w : Plane) : Plane :=
  fderiv ℝ X x w + connectionTerm g x (X x) w

private theorem conn_add_right (g : MetricField) (x u v w : Plane) :
    connectionTerm g x u (v + w) = connectionTerm g x u v + connectionTerm g x u w := by
  funext i
  simp only [connectionTerm, Pi.add_apply, Fin.sum_univ_two]
  ring

private theorem conn_smul_right (g : MetricField) (x u v : Plane) (c : ℝ) :
    connectionTerm g x u (c • v) = c • connectionTerm g x u v := by
  funext i
  simp only [connectionTerm, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

private theorem covDer_decompose (g : MetricField) (X : Plane → Plane) (x w : Plane) :
    covDer g X x w = w 0 • covDer g X x (e 0) + w 1 • covDer g X x (e 1) := by
  unfold covDer
  conv_lhs => rw [decomposePlane w]
  simp only [map_add, map_smul, conn_add_right, conn_smul_right, smul_add]
  abel

private theorem pairing_symm {U : Set Plane} {g : MetricField} (hg : IsRiemannianMetricOn U g)
    {x : Plane} (hx : x ∈ U) (u v : Plane) : metricPairing g x u v = metricPairing g x v u := by
  simp only [metricPairing, Fin.sum_univ_two, mSym hg hx (1 : Fin 2) (0 : Fin 2)]
  ring

private theorem pairing_zero_left (g : MetricField) (x v : Plane) : metricPairing g x 0 v = 0 := by
  simp [metricPairing]

-- A constant angle would make the transverse covariant derivative orthogonal to two independent directions.
private theorem no_isocline_of_jet {U V : Set Plane} {g : MetricField}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hV : IsOpen V) (hVU : V ⊆ U)
    {p : Plane} (hp : p ∈ V) {X : Plane → Plane} (hX : IsGeodesicFoliationOn V g X)
    (hX1 : X p 1 = 0) (hJet : covDer g X p (e 1) 1 ≠ 0) :
    ¬ IsIsoclineThrough V g X p := by
  rintro ⟨ε, c, α, hε, hc, hα0, hα, hαV⟩
  let W := Ioo (-ε) ε
  have h0 : (0 : ℝ) ∈ W := ⟨neg_neg_of_pos hε, hε⟩
  let v := deriv α 0
  let A := covDer g X p v
  have hdα : HasDerivAt α v 0 := ((hα.contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt (by simp)).hasDerivAt
  have hdα' : HasDerivAt (deriv α) (deriv (deriv α) 0) 0 :=
    (((hα.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds h0)).differentiableAt (by simp)).hasDerivAt
  have hdX : HasDerivAt (fun t => X (α t)) (fderiv ℝ X p v) 0 := by
    have hx := ((hX.1.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hx' : HasFDerivAt X (fderiv ℝ X p) (α 0) := hα0.symm ▸ hx
    exact hx'.comp_hasDerivAt 0 hdα
  have hx0 := hVU hp
  have hgeod : deriv (deriv α) 0 + connectionTerm g p v v = 0 := by
    simpa only [hα0] using (hαV 0 h0).2.2.1
  have hcalc := dMetricPair hU hg (show α 0 ∈ U by rw [hα0]; exact hx0) hdα hdα' hdX
  have hcalc' : HasDerivAt (fun t => metricPairing g (α t) (deriv α t) (X (α t)))
      (metricPairing g p v A) 0 := by
    simpa only [hα0, v, hgeod, pairing_zero_left, zero_add, A, covDer] using hcalc
  have hc0 : HasDerivAt (fun t => metricPairing g (α t) (deriv α t) (X (α t))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq <|
      (by filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht using (hαV t ht).2.2.2)
  have hvA := hcalc'.unique hc0
  have hcu := dMetricPair hU hg (show α 0 ∈ U by rw [hα0]; exact hx0) hdα hdX hdX
  have hcu' : HasDerivAt (fun t => metricPairing g (α t) (X (α t)) (X (α t)))
      (metricPairing g p A (X p) + metricPairing g p (X p) A) 0 := by
    simpa only [hα0, A, covDer] using hcu
  have hu0 : HasDerivAt (fun t => metricPairing g (α t) (X (α t)) (X (α t))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq <|
      (by filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht using (hX.2 (α t) (hαV t ht).1).1)
  have hXA : metricPairing g p (X p) A = 0 := by
    have hh := hcu'.unique hu0
    rw [pairing_symm hg hx0 A (X p)] at hh
    linarith
  have hunitX := (hX.2 p hp).1
  have hunitv : metricPairing g p v v = 1 := by simpa only [hα0] using (hαV 0 h0).2.1
  have hang : metricPairing g p v (X p) = c := by simpa only [hα0] using (hαV 0 h0).2.2.2
  have hv1 : v 1 ≠ 0 := by
    intro hz
    have hprod : c ^ 2 = 1 := by
      calc
        c ^ 2 = (metricPairing g p v (X p)) ^ 2 := by rw [hang]
        _ = metricPairing g p (X p) (X p) * metricPairing g p v v := by
          simp only [metricPairing, Fin.sum_univ_two, hX1, hz, mul_zero, zero_mul, add_zero]
          ring
        _ = 1 := by rw [hunitX, hunitv, mul_one]
    rcases abs_lt.mp hc with ⟨hlo, hhi⟩
    nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < 1 + c by linarith)]
  have hX0 : X p 0 ≠ 0 := by
    intro hz
    simp [metricPairing, Fin.sum_univ_two, hX1, hz] at hunitX
  have hcov0 : covDer g X p (e 0) = 0 := by
    have h := (hX.2 p hp).2
    change covDer g X p (X p) = 0 at h
    rw [covDer_decompose, hX1, zero_smul, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hX0
  have hA1 : A 1 ≠ 0 := by
    change covDer g X p v 1 ≠ 0
    rw [covDer_decompose, hcov0]
    simpa only [smul_zero, zero_add, Pi.smul_apply, smul_eq_mul] using mul_ne_zero hv1 hJet
  have hnA : A ≠ 0 := fun hh => hA1 (congrFun hh 1)
  let b₀ := g p 0 0 * A 0 + g p 0 1 * A 1
  let b₁ := g p 1 0 * A 0 + g p 1 1 * A 1
  have hlin (y : Plane) : metricPairing g p y A = y 0 * b₀ + y 1 * b₁ := by
    simp only [metricPairing, Fin.sum_univ_two, b₀, b₁]
    ring
  rw [hlin, hX1, zero_mul, add_zero] at hXA
  have hb0 := (mul_eq_zero.mp hXA).resolve_left hX0
  rw [hlin, hb0, mul_zero, zero_add] at hvA
  have hb1 := (mul_eq_zero.mp hvA).resolve_left hv1
  have hpos := mPos (hg.2 p hx0) hnA
  rw [hlin, hb0, hb1, mul_zero, mul_zero, add_zero] at hpos
  exact (lt_irrefl _ hpos)

private theorem conn_smul_left (g : MetricField) (x u v : Plane) (c : ℝ) :
    connectionTerm g x (c • u) v = c • connectionTerm g x u v := by
  funext i
  simp only [connectionTerm, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

private theorem pairing_smul_left (g : MetricField) (x u v : Plane) (c : ℝ) :
    metricPairing g x (c • u) v = c * metricPairing g x u v := by
  simp only [metricPairing, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

private theorem pairing_smul_right (g : MetricField) (x u v : Plane) (c : ℝ) :
    metricPairing g x u (c • v) = c * metricPairing g x u v := by
  simp only [metricPairing, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

private theorem covDer_smul_dir (g : MetricField) (X : Plane → Plane) (x w : Plane) (c : ℝ) :
    covDer g X x (c • w) = c • covDer g X x w := by
  simp only [covDer, map_smul, conn_smul_right, smul_add]

private theorem covDer_smul {g : MetricField} {a : Plane → ℝ} {W : Plane → Plane}
    {x : Plane} (ha : DifferentiableAt ℝ a x) (hW : DifferentiableAt ℝ W x) (w : Plane) :
    covDer g (fun y => a y • W y) x w =
      a x • covDer g W x w + (fderiv ℝ a x w) • W x := by
  have h := (ha.hasFDerivAt.smul hW.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => a y • W y) x w +
      connectionTerm g x (a x • W x) w = _
  change fderiv ℝ (fun y => a y • W y) x = _ at h
  rw [h, conn_smul_left]
  simp only [add_apply, smul_apply, smulRight_apply, covDer, smul_add]
  abel

private noncomputable def normFactor (g : MetricField) (W : Plane → Plane) (x : Plane) : ℝ :=
  (Real.sqrt (metricPairing g x (W x) (W x)))⁻¹

private theorem smooth_normFactor {U V : Set Plane} {g : MetricField} {W : Plane → Plane}
    (hg : IsRiemannianMetricOn U g) (hVU : V ⊆ U) (hW : ContDiffOn ℝ ∞ W V)
    (hn : ∀ x ∈ V, W x ≠ 0) : ContDiffOn ℝ ∞ (normFactor g W) V := by
  have hE : ContDiffOn ℝ ∞ (fun x => metricPairing g x (W x) (W x)) V := by
    have hWi (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => W x i) V := (contDiffOn_pi.mp hW) i
    unfold metricPairing
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact (((hg.1 i j).mono hVU).mul (hWi i)).mul (hWi j)
  have hpos (x : Plane) (hx : x ∈ V) : 0 < metricPairing g x (W x) (W x) :=
    mPos (hg.2 x (hVU hx)) (hn x hx)
  exact (hE.sqrt (fun x hx => (hpos x hx).ne')).inv
    (fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne')

private theorem unit_normalized {g : MetricField} {W : Plane → Plane} {x : Plane}
    (hg : (g x).PosDef) (hn : W x ≠ 0) :
    metricPairing g x (normFactor g W x • W x) (normFactor g W x • W x) = 1 := by
  have h := mPos hg hn
  rw [pairing_smul_left, pairing_smul_right]
  unfold normFactor
  rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

private theorem geodesic_of_parallel {U V : Set Plane} {g : MetricField} {X : Plane → Plane}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hV : IsOpen V) (hVU : V ⊆ U)
    (hX : ContDiffOn ℝ ∞ X V)
    (hunit : ∀ x ∈ V, metricPairing g x (X x) (X x) = 1)
    (hpar : ∀ x ∈ V, ∃ a : ℝ, covDer g X x (X x) = a • X x) :
    IsGeodesicFoliationOn V g X := by
  refine ⟨hX, fun x hx => ⟨hunit x hx, ?_⟩⟩
  change covDer g X x (X x) = 0
  obtain ⟨a, ha⟩ := hpar x hx
  let γ : ℝ → Plane := fun t => x + t • X x
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ (X x) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (X x)).const_add x
  have hxD : HasFDerivAt X (fderiv ℝ X x) (γ 0) := by
    rw [hγ0]
    exact ((hX.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hDX := hxD.comp_hasDerivAt 0 hγ
  have hm := dMetricPair hU hg (show γ 0 ∈ U by simpa only [hγ0] using hVU hx) hγ hDX hDX
  have hm' : HasDerivAt (fun t => metricPairing g (γ t) (X (γ t)) (X (γ t))) (a + a) 0 := by
    simp only [Function.comp_apply, hγ0] at hm
    change HasDerivAt _ (metricPairing g x (covDer g X x (X x)) (X x) +
      metricPairing g x (X x) (covDer g X x (X x))) (0 : ℝ) at hm
    rwa [ha, pairing_smul_left, pairing_smul_right, hunit x hx, mul_one] at hm
  have h0 : HasDerivAt (fun t => metricPairing g (γ t) (X (γ t)) (X (γ t))) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ V := hγ.continuousAt
      (by simpa only [hγ0] using hV.mem_nhds hx)
    exact hmem.mono fun t ht => hunit (γ t) ht
  have h := hm'.unique h0
  rw [ha, show a = 0 by linarith, zero_smul]

private theorem normalize_projective {U V : Set Plane} {g : MetricField} {W : Plane → Plane}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) (hV : IsOpen V) (hVU : V ⊆ U)
    (hW : ContDiffOn ℝ ∞ W V) (hn : ∀ x ∈ V, W x ≠ 0)
    (hpar : ∀ x ∈ V, ∃ a : ℝ, covDer g W x (W x) = a • W x) :
    IsGeodesicFoliationOn V g (fun x => normFactor g W x • W x) := by
  let a := normFactor g W
  have ha : ContDiffOn ℝ ∞ a V := smooth_normFactor hg hVU hW hn
  apply geodesic_of_parallel hU hg hV hVU (ha.smul hW)
    (fun x hx => unit_normalized (hg.2 x (hVU hx)) (hn x hx))
  intro x hx
  obtain ⟨k, hk⟩ := hpar x hx
  refine ⟨a x * k + fderiv ℝ a x (W x), ?_⟩
  have hda := (ha.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hdW := (hW.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  change covDer g (fun y => a y • W y) x (a x • W x) = _ • (a x • W x)
  rw [covDer_smul_dir, covDer_smul hda hdW, hk, ← mul_smul, ← add_smul, smul_comm]

private noncomputable def slopeDir (a : ℝ) : Plane := ![1, a]

private theorem slopeDir_hasDerivAt (a : ℝ) : HasDerivAt slopeDir (e 1) a := by
  have he : slopeDir = fun b => e 0 + b • e 1 := by
    funext b i
    fin_cases i <;> simp [slopeDir, e]
  rw [he]
  simpa using ((hasDerivAt_id a).smul_const (e 1)).const_add (e 0)

private theorem slopeDir_zero : slopeDir 0 = e 0 := by
  funext i
  fin_cases i <;> simp [slopeDir, e]

private theorem slopeDir_contDiff : ContDiff ℝ ∞ slopeDir := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id

-- Use the first position coordinate as the curve parameter and carry the slope as an extra state.
private noncomputable def projAcceleration (g : MetricField) (z : Plane × ℝ) : ℝ :=
  let A := connectionTerm g z.1 (slopeDir z.2) (slopeDir z.2)
  A 0 * z.2 - A 1

private noncomputable def projSpray (g : MetricField) (z : Plane × ℝ) : Plane × ℝ :=
  (slopeDir z.2, projAcceleration g z)

private theorem projSpray_smooth {U : Set Plane} {g : MetricField}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) :
    ContDiffOn ℝ ∞ (projSpray g) (U ×ˢ (univ : Set ℝ)) := by
  have hW := slopeDir_contDiff.comp (contDiff_snd (E := Plane))
  have hAi (i : Fin 2) : ContDiffOn ℝ ∞
      (fun z : Plane × ℝ => connectionTerm g z.1 (slopeDir z.2) (slopeDir z.2) i)
      (U ×ˢ (univ : Set ℝ)) := by
    unfold connectionTerm
    refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_
    have hγ := (gamma_smooth hU hg i j k).comp contDiff_fst.contDiffOn
      (show MapsTo Prod.fst (U ×ˢ (univ : Set ℝ)) U from fun _ hz => hz.1)
    exact (hγ.mul ((contDiff_pi.mp hW j).contDiffOn)).mul
      ((contDiff_pi.mp hW k).contDiffOn)
  exact hW.contDiffOn.prodMk (((hAi 0).mul contDiff_snd.contDiffOn).sub (hAi 1))

private theorem projSpray_parallel (g : MetricField) (z : Plane × ℝ) :
    projAcceleration g z • e 1 +
      connectionTerm g z.1 (slopeDir z.2) (slopeDir z.2) =
    connectionTerm g z.1 (slopeDir z.2) (slopeDir z.2) 0 • slopeDir z.2 := by
  funext i
  fin_cases i <;> simp [projAcceleration, slopeDir, e]

private theorem affine_hasDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v s := by
  simpa using ((hasDerivAt_id s).smul_const v).const_add x

private theorem prod_path_left (s t : ℝ) :
    HasDerivAt (fun t' => (t', s)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t s)

private theorem prod_path_right (s t : ℝ) :
    HasDerivAt (fun s' => (t, s')) (0, 1) s :=
  (hasDerivAt_const s t).prodMk (hasDerivAt_id s)

private theorem choose_foliation {U : Set Plane} {g : MetricField}
    (hU : IsOpen U) (hg : IsRiemannianMetricOn U g) {p : Plane} (hp : p ∈ U) :
    ∃ (V : Set Plane) (X : Plane → Plane), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      IsGeodesicFoliationOn V g X ∧ X p 1 = 0 ∧ covDer g X p (e 1) 1 ≠ 0 := by
  -- Prescribe the initial slope across the transverse segment to force a nonzero covariant derivative.
  let k := 1 - connectionTerm g p (e 0) (e 1) 1
  let q : ℝ → Plane × ℝ := fun s => (p + s • e 1, s * k)
  have hq0 : q 0 = (p, 0) := by simp [q]
  have hq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  obtain ⟨P, ε, Φ, hP, hpP, _, hε, hΦ, hflow⟩ :=
    smoothFlow (hU.prod (isOpen_univ : IsOpen (univ : Set ℝ))) (projSpray_smooth hU hg)
      (show (p, (0 : ℝ)) ∈ U ×ˢ univ from ⟨hp, mem_univ _⟩)
  let I := Ioo (-ε) ε
  have h0I : (0 : ℝ) ∈ I := ⟨neg_neg_of_pos hε, hε⟩
  let S := I ×ˢ (q ⁻¹' P)
  have hS : IsOpen S := isOpen_Ioo.prod (hP.preimage hq.continuous)
  have hz0 : (0, 0) ∈ S := ⟨h0I, by change q 0 ∈ P; rwa [hq0]⟩
  let Z : ℝ × ℝ → Plane × ℝ := fun z => Φ (q z.2, z.1)
  let f : ℝ × ℝ → Plane := fun z => (Z z).1
  have hZ : ContDiffOn ℝ ∞ Z S := hΦ.comp (by fun_prop) fun _ hz => ⟨hz.2, hz.1⟩
  have hf : ContDiffOn ℝ ∞ f S := contDiff_fst.contDiffOn.comp hZ (mapsTo_univ _ _)
  have hZ₀ (s : ℝ) (hs : q s ∈ P) : Z (0,s) = q s := (hflow _ hs).1
  have hf0 : f (0,0) = p := congrArg Prod.fst ((hZ₀ 0 hz0.2).trans hq0)
  have hZt (t s : ℝ) (hz : (t,s) ∈ S) :
      HasDerivAt (fun t' => Z (t', s)) (projSpray g (Z (t,s))) t :=
    ((hflow (q s) hz.2).2 t hz.1).2
  have hf_t (t s : ℝ) (hz : (t,s) ∈ S) :
      HasDerivAt (fun t' => f (t', s)) (slopeDir (Z (t,s)).2) t :=
    (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt t (hZt t s hz)
  have hsN : ∀ᶠ s in 𝓝 (0 : ℝ), q s ∈ P := hq.continuous.continuousAt
    (by simpa only [hq0] using hP.mem_nhds hpP)
  have hf_s : HasDerivAt (fun s => f (0,s)) (e 1) 0 := by
    apply (affine_hasDerivAt p (e 1) 0).congr_of_eventuallyEq
    filter_upwards [hsN] with s hs using congrArg Prod.fst (hZ₀ s hs)
  have hfD := (hf.contDiffAt (hS.mem_nhds hz0)).differentiableAt (by simp)
  have htD : fderiv ℝ f (0,0) (1,0) = e 0 := by
    have hd := hfD.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) 0 (prod_path_left 0 0)
    have ht := hf_t 0 0 hz0
    rw [(hZ₀ 0 hz0.2).trans hq0, slopeDir_zero] at ht
    exact hd.unique ht
  have hsD : fderiv ℝ f (0,0) (0,1) = e 1 :=
    (hfD.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((0 : ℝ), s)) 0 (prod_path_right 0 0)).unique hf_s
  let L : (ℝ × ℝ) ≃L[ℝ] Plane :=
    (LinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearEquiv
  have hLf : HasFDerivAt f (L : (ℝ × ℝ) →L[ℝ] Plane) (0,0) := by
    apply hfD.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    have hz : z = z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, htD, hsD]
    exact (decomposePlane (L z)).symm
  let Ψ := (hf.contDiffAt (hS.mem_nhds hz0)).toOpenPartialHomeomorph f hLf (by simp)
  have hΨ : (Ψ : ℝ × ℝ → Plane) = f := rfl
  have hzsource : (0,0) ∈ Ψ.source :=
    (hf.contDiffAt (hS.mem_nhds hz0)).mem_toOpenPartialHomeomorph_source hLf (by simp)
  obtain ⟨T, hT, hpT, hTt, hΨsm⟩ := smoothInverseOn
    (hf.contDiffAt (hS.mem_nhds hz0)) hLf S hS hz0 hf Ψ hΨ hzsource
  let V := T ∩ Ψ.symm ⁻¹' S
  have hV : IsOpen V := (Ψ.continuousOn_symm.mono hTt).isOpen_inter_preimage hT hS
  have hΨp : Ψ.symm p = (0,0) := by rw [← hf0, ← hΨ, Ψ.left_inv hzsource]
  have hpV : p ∈ V := ⟨hf0 ▸ hpT, by simpa only [mem_preimage, hΨp] using hz0⟩
  have himage (x : Plane) (hx : x ∈ V) : f (Ψ.symm x) = x := Ψ.right_inv (hTt hx.1)
  have hVU : V ⊆ U := by
    intro x hx
    have hh := (hflow _ (show Ψ.symm x ∈ S from hx.2).2).2 _
      (show Ψ.symm x ∈ S from hx.2).1
    exact himage x hx ▸ hh.1.1
  let W : Plane → Plane := fun x => slopeDir (Z (Ψ.symm x)).2
  have hW : ContDiffOn ℝ ∞ W V :=
    slopeDir_contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn
      (hZ.comp (hΨsm.mono inter_subset_left) fun x hx => hx.2))
  have hn (x : Plane) (_ : x ∈ V) : W x ≠ 0 := by
    intro hz
    have h := congrFun hz 0
    norm_num [W, slopeDir] at h
  have hWp : W p = e 0 := by
    change slopeDir (Z (Ψ.symm p)).2 = _
    rw [hΨp, (hZ₀ 0 hz0.2).trans hq0]
    exact slopeDir_zero
  have hZp : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ.symm (p + s • e 1) = (0,s) ∧ Z (0,s) = q s := by
    have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), (0,s) ∈ Ψ.source :=
      (continuous_const.prodMk continuous_id).continuousAt (Ψ.open_source.mem_nhds hzsource)
    filter_upwards [hsN, hsrc] with s hs hs'
    have hh := hZ₀ s hs
    have heq : f (0,s) = p + s • e 1 := congrArg Prod.fst hh
    exact ⟨by rw [← heq, ← hΨ, Ψ.left_inv hs'], hh⟩
  have hjet : fderiv ℝ W p (e 1) = k • e 1 := by
    have h1 : HasDerivAt (fun s : ℝ => W (p + s • e 1))
        (fderiv ℝ W p (e 1)) 0 := by
      have hWW := ((hW.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt
      exact (show HasFDerivAt W _ (p + (0 : ℝ) • e 1) by simpa only [zero_smul, add_zero] using hWW)
        |>.comp_hasDerivAt 0 (affine_hasDerivAt p (e 1) 0)
    have hd : HasDerivAt (fun s : ℝ => s * k) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const k
    have h2 : HasDerivAt (fun s : ℝ => W (p + s • e 1)) (k • e 1) 0 := by
      refine ((slopeDir_hasDerivAt ((fun s : ℝ => s * k) 0)).scomp 0 hd).congr_of_eventuallyEq ?_
      filter_upwards [hZp] with s hs
      change slopeDir (Z (Ψ.symm (p + s • e 1))).2 = slopeDir (s * k)
      rw [hs.1, hs.2]
    exact h1.unique h2
  have hpar (x : Plane) (hx : x ∈ V) : ∃ a : ℝ, covDer g W x (W x) = a • W x := by
    let y := Ψ.symm x
    let z := Z y
    have hy : y ∈ S := hx.2
    have hyS : y ∈ Ψ.source := Ψ.map_target (hTt hx.1)
    have hfx : f (y.1,y.2) = x := himage x hx
    have ht := hf_t y.1 y.2 hy
    have ht' : HasDerivAt (fun t => f (t,y.2)) (W x) y.1 := ht
    have hD := ((hW.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hD' : HasFDerivAt W (fderiv ℝ W x) (f (y.1,y.2)) := hfx.symm ▸ hD
    have h1 := hD'.comp_hasDerivAt y.1 ht'
    have h2 : HasDerivAt (fun t => W (f (t,y.2))) (projAcceleration g z • e 1) y.1 := by
      have hh : HasDerivAt (fun t => (Z (t,y.2)).2) (projAcceleration g z) y.1 :=
        (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt y.1 (hZt y.1 y.2 hy)
      refine ((slopeDir_hasDerivAt z.2).scomp y.1 hh).congr_of_eventuallyEq ?_
      have hsrc : ∀ᶠ t in 𝓝 y.1, (t,y.2) ∈ Ψ.source :=
        (continuous_id.prodMk continuous_const).continuousAt (Ψ.open_source.mem_nhds hyS)
      filter_upwards [hsrc] with t ht
      exact congrArg (fun a : ℝ × ℝ => slopeDir (Z a).2) (Ψ.left_inv ht)
    have hder : fderiv ℝ W x (W x) = projAcceleration g z • e 1 := h1.unique h2
    have hzx : z.1 = x := hfx
    refine ⟨connectionTerm g x (W x) (W x) 0, ?_⟩
    unfold covDer
    rw [hder]
    have hh := projSpray_parallel g z
    rwa [hzx] at hh
  let X : Plane → Plane := fun x => normFactor g W x • W x
  have hX := normalize_projective hU hg hV hVU hW hn hpar
  have hX1 : X p 1 = 0 := by simp [X, hWp, e]
  have hNj := ((smooth_normFactor hg hVU hW hn).contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
  have hWj := (hW.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
  have hXjet : covDer g X p (e 1) 1 = normFactor g W p := by
    change covDer g (fun y => normFactor g W y • W y) p (e 1) 1 = _
    rw [covDer_smul hNj hWj]
    simp only [covDer, hjet, hWp, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have he0 : e 0 1 = 0 := by simp [e]
    have he1 : e 1 1 = 1 := by simp [e]
    rw [he0, he1, mul_zero, add_zero, mul_one]
    unfold k
    ring
  refine ⟨V, X, hV, hpV, hVU, hX, hX1, ?_⟩
  rw [hXjet]
  exact inv_ne_zero (Real.sqrt_pos.mpr (mPos (hg.2 p hp) (hn p hpV))).ne'

end OMA.Mo301200

theorem OMA.solution : type_of% @OMA.S_mo_301200.main := by
  intro U g hU hg hIso p hp
  obtain ⟨V, X, hV, hpV, hVU, hX, hX1, hjet⟩ := OMA.Mo301200.choose_foliation hU hg hp
  exact (OMA.Mo301200.no_isocline_of_jet hU hg hV hVU hpV hX hX1 hjet
    (hIso p hp V hV hpV hVU X hX)).elim
