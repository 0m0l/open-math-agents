import OMAReductions.R_mo_37942_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-37942.lean (author @deetilya)
-- The merged proof of the full statement, shortened: Mathlib's smooth Icc inclusion,
-- PreconnectedSpace.induction₂' and Homeomorph.contDiff_symm replace hand-made helpers;
-- both clauses of the step follow from the two directions of that equivalence.

-- Crux
-- ∀ (F : Sphere 1 × Interval → Sphere 3),
--   ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ F →
--   (∀ s : Interval, SmoothKnot (fun x : Sphere 1 => F (x, s))) →
--   ∀ s : Interval, ∀ᶠ t in 𝓝 s,
--     AmbientlyIsotopic (fun x : Sphere 1 => F (x, s)) (fun x : Sphere 1 => F (x, t)) ∧
--     AmbientlyIsotopic (fun x : Sphere 1 => F (x, t)) (fun x : Sphere 1 => F (x, s)).

open scoped Manifold ContDiff unitInterval
open Set Function Filter Topology Manifold
open OMA.S_mo_37942

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev Iₑ := 𝓘(ℝ, E)
private abbrev Iₜ := 𝓡∂ 1
private instance : Fact (Module.finrank ℝ E = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem sphere_coe_smooth : ContMDiff (𝓡 3) Iₑ ∞ (Subtype.val : Sphere 3 → E) :=
  contMDiff_coe_sphere

private theorem sphere_norm (y : Sphere 3) : ‖(y : E)‖ = 1 := by
  simpa using y.property

private theorem normalized_mem_sphere {y : E} (hy : y ≠ 0) :
    ‖y‖⁻¹ • y ∈ Sphere 3 := by
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
    using inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)

private noncomputable def sphereProjection (y : E) : Sphere 3 :=
  if hy : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, normalized_mem_sphere hy⟩

private theorem projection_coe (y : Sphere 3) : sphereProjection (y : E) = y := by
  have hy : (y : E) ≠ 0 := norm_ne_zero_iff.mp (by simp [sphere_norm y])
  apply Subtype.ext
  simp [sphereProjection, hy, sphere_norm y]

private theorem projection_smooth_on :
    ContMDiffOn Iₑ (𝓡 3) ∞ sphereProjection ({0}ᶜ : Set E) := by
  let U : TopologicalSpace.Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hv : ContMDiff Iₑ Iₑ ∞ (Subtype.val : U → E) := contMDiff_subtype_val
  have hs : ContMDiff Iₑ Iₑ ∞ (fun y : U => ‖(y : E)‖⁻¹ • (y : E)) := by
    intro y
    have hy : (y : E) ≠ 0 := y.prop
    have hn : ContMDiffAt Iₑ 𝓘(ℝ) ∞ (fun z : E => ‖z‖) (y : E) :=
      (contDiffAt_norm ℝ hy).contMDiffAt
    exact ((hn.comp y (hv y)).inv₀ (norm_ne_zero_iff.mpr hy)).smul (hv y)
  have h := hs.codRestrict_sphere (n := 3) (fun y : U => normalized_mem_sphere y.prop)
  have he : (fun y : U => sphereProjection (y : E)) =
      (Set.codRestrict _ _ (fun y : U => normalized_mem_sphere y.prop)) := by
    funext y
    apply Subtype.ext
    simp [sphereProjection, show (y : E) ≠ 0 from y.prop, Set.codRestrict]
  rw [← he] at h
  intro y hy
  exact (contMDiffAt_subtype_iff.mp (h (⟨y, hy⟩ : U))).contMDiffWithinAt

-- An immersion chart straightens the knot so that projection recovers its parameter.
private theorem local_retract (k : Sphere 1 → Sphere 3) (hk : SmoothKnot k) (x : Sphere 1) :
    ∃ (U : Set E) (r : E → Sphere 1), IsOpen U ∧ (k x : E) ∈ U ∧
      U ⊆ (Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2)) ∧
      ContMDiffOn Iₑ (𝓡 1) ∞ r U ∧ ∀ z : Sphere 1, (k z : E) ∈ U → r (k z : E) = z := by
  have h := hk.isImmersion.isImmersionAt x
  let q : Sphere 3 → EuclideanSpace ℝ (Fin 1) :=
    fun y => (h.equiv.symm ((h.codChart.extend (𝓡 3)) y)).1
  have hq : ContMDiffOn (𝓡 3) (𝓡 1) ∞ q h.codChart.source := by
    have hlin : ContDiff ℝ ∞ (fun y => (h.equiv.symm y).1) :=
      contDiff_fst.comp h.equiv.symm.contDiff
    exact hlin.contMDiff.comp_contMDiffOn
      (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas)
  have hqk : ∀ z ∈ h.domChart.source, q (k z) = (h.domChart.extend (𝓡 1)) z := by
    intro z hz
    have hz' : z ∈ (h.domChart.extend (𝓡 1)).source := by simpa using hz
    have H := h.writtenInCharts ((h.domChart.extend (𝓡 1)).map_source hz')
    dsimp only [Function.comp_apply] at H
    rw [(h.domChart.extend (𝓡 1)).left_inv hz'] at H
    change (h.equiv.symm ((h.codChart.extend (𝓡 3)) (k z))).1 = _
    rw [H, h.equiv.symm_apply_apply]
  have hd := h.domChart.open_source
  obtain ⟨W, hW, hWd⟩ := hk.isEmbedding.isInducing.isOpen_iff.mp hd
  let V : Set (Sphere 3) := W ∩ h.codChart.source ∩ q ⁻¹' (h.domChart.extend (𝓡 1)).target
  have hdtarget : IsOpen (h.domChart.extend (𝓡 1)).target := by
    simpa using h.domChart.open_target
  have hV : IsOpen V := by
    rw [show V = W ∩ (h.codChart.source ∩ q ⁻¹' (h.domChart.extend (𝓡 1)).target) from
      Set.inter_assoc ..]
    exact hW.inter (hq.continuousOn.isOpen_inter_preimage h.codChart.open_source hdtarget)
  have hxV : k x ∈ V := by
    refine ⟨⟨?_, h.mem_codChart_source⟩, ?_⟩
    · change x ∈ k ⁻¹' W
      rw [hWd]
      exact h.mem_domChart_source
    · change q (k x) ∈ (h.domChart.extend (𝓡 1)).target
      rw [hqk x h.mem_domChart_source]
      exact (h.domChart.extend (𝓡 1)).map_source (by simpa using h.mem_domChart_source)
  let A : Set E := Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2)
  have hA : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hAne : A ⊆ ({0}ᶜ : Set E) := by
    intro y hy
    change y ≠ 0
    rintro rfl
    exact hy.2 (by norm_num)
  let U := A ∩ sphereProjection ⁻¹' V
  let r := fun y : E => (h.domChart.extend (𝓡 1)).symm (q (sphereProjection y))
  refine ⟨U, r, ?_, ?_, inter_subset_left, ?_, ?_⟩
  · exact (projection_smooth_on.continuousOn.mono hAne).isOpen_inter_preimage hA hV
  · refine ⟨?_, ?_⟩
    · exact ⟨by simpa [Metric.mem_ball, dist_zero_right, sphere_norm] using
          (show (1 : ℝ) < 2 by norm_num),
        by simpa [Metric.mem_closedBall, dist_zero_right, sphere_norm] using
          (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)⟩
    · simpa [projection_coe] using hxV
  · apply (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).comp
      (hq.comp (projection_smooth_on.mono (inter_subset_left.trans hAne)) ?_) ?_
    · exact fun y hy => hy.2.1.2
    · intro y hy
      simpa using hy.2.2
  · intro z hz
    have hzV : k z ∈ V := by simpa [projection_coe] using hz.2
    have hzd : z ∈ h.domChart.source := by
      rw [← hWd]
      exact hzV.1.1
    dsimp only [r]
    rw [projection_coe, hqk z hzd]
    exact (h.domChart.extend (𝓡 1)).left_inv (by simpa using hzd)

-- Patch the local displacement functions on an annulus containing the unit sphere.
private theorem extend_displacement (F : Sphere 1 × Interval → Sphere 3)
    (hF : ContMDiff ((𝓡 1).prod Iₜ) (𝓡 3) ∞ F) (s : Interval)
    (hk : SmoothKnot (fun x => F (x, s))) :
    ∃ u : E × Interval → E, ContMDiff (Iₑ.prod Iₜ) Iₑ ∞ u ∧
      (∀ y : E, u (y, s) = 0) ∧
      (∀ p : E × Interval, p.1 ∉ Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2) → u p = 0) ∧
      (∀ (x : Sphere 1) (t : Interval),
        u (↑(F (x, s)), t) = (F (x, t) : E) - (F (x, s) : E)) := by
  classical
  let k : Sphere 1 → Sphere 3 := fun x => F (x, s)
  choose U r Uopen Uk UA hr hleft using fun x => local_retract k hk x
  let K : Set (E × Interval) := (range (fun x => (k x : E))) ×ˢ univ
  have hK : IsClosed K :=
    ((isCompact_range (continuous_subtype_val.comp hk.contMDiff.continuous)).isClosed).prod
      isClosed_univ
  let V : Sphere 1 → Set (E × Interval) := fun x => U x ×ˢ univ
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (Iₑ.prod Iₜ) hK V
    (fun x => (Uopen x).prod isOpen_univ) (by
      rintro ⟨y, t⟩ ⟨⟨x, rfl⟩, _⟩
      exact mem_iUnion.mpr ⟨x, Uk x, mem_univ t⟩)
  let g : Sphere 1 → E × Interval → E :=
    fun x p => (F (r x p.1, p.2) : E) - (F (r x p.1, s) : E)
  have hg : ∀ x, ContMDiffOn (Iₑ.prod Iₜ) Iₑ ∞ (g x) (V x) := by
    intro x
    have hR : ContMDiffOn (Iₑ.prod Iₜ) (𝓡 1) ∞ (fun p => r x p.1) (V x) :=
      (hr x).comp contMDiff_fst.contMDiffOn (fun p (hp : p ∈ V x) => hp.1)
    exact ((sphere_coe_smooth.comp hF).comp_contMDiffOn
      (hR.prodMk contMDiff_snd.contMDiffOn)).sub
      ((sphere_coe_smooth.comp hF).comp_contMDiffOn
        (hR.prodMk contMDiffOn_const))
  refine ⟨fun p => ∑ᶠ x, ρ x p • g x p,
    hρ.contMDiff_finsum_smul (fun x => (Uopen x).prod isOpen_univ) hg, ?_, ?_, ?_⟩
  · intro y
    simp [g]
  · intro p hp
    have hzero : ∀ i, ρ i p = 0 := by
      intro i
      by_contra hn
      exact hp (UA i ((hρ i (subset_tsupport _ hn)).1))
    simp [hzero]
  · intro x t
    change (∑ᶠ i, ρ i (k x, t) • g i (k x, t)) = _
    have hg' : ∀ i, ρ i (k x, t) • g i (k x, t) =
        ρ i (k x, t) • ((F (x, t) : E) - (F (x, s) : E)) := by
      intro i
      by_cases hn : ρ i (k x, t) = 0
      · simp [hn]
      · dsimp only [g]
        rw [hleft i x ((hρ i (subset_tsupport _ hn)).1)]
    simp_rw [hg', ← finsum_smul, ρ.sum_eq_one (show (↑(k x), t) ∈ K from
      ⟨mem_range_self _, mem_univ _⟩), one_smul]

private def intervalLine (a b u : Interval) : Interval :=
  ⟨_, convex_Icc (0 : ℝ) 1 a.2 b.2 (sub_nonneg.2 u.2.2) u.2.1 (by ring)⟩

private theorem intervalLine_smooth (a b : Interval) :
    ContMDiff Iₜ Iₜ ∞ (intervalLine a b) :=
  contMDiff_iff_comp_subtypeVal_Icc.2 ⟨.subtype_mk (by fun_prop) _,
    ((contMDiff_const.sub contMDiff_subtypeVal_Icc).smul contMDiff_const).add
      (contMDiff_subtypeVal_Icc.smul contMDiff_const)⟩

private theorem intervalLine_zero (a b : Interval) : intervalLine a b 0 = a :=
  Subtype.ext (by simp [intervalLine])

private theorem intervalLine_one (a b : Interval) : intervalLine a b 1 = b :=
  Subtype.ext (by simp [intervalLine])

private theorem intervalLine_mem_ball {s a b : Interval} {ε : ℝ}
    (ha : a ∈ Metric.ball s ε) (hb : b ∈ Metric.ball s ε) (u : Interval) :
    intervalLine a b u ∈ Metric.ball s ε :=
  convex_ball (s : ℝ) ε ha hb (sub_nonneg.2 u.2.2) u.2.1 (by ring)

private theorem small_perturbation (f : E → E) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ y, ‖fderiv ℝ f y - ContinuousLinearMap.id ℝ E‖ < 1/2) :
    ∃ e : E ≃ E, (∀ y, e y = f y) ∧ ContDiff ℝ ∞ e.symm := by
  let L := ContinuousLinearEquiv.refl ℝ E
  have hdiff : ∀ y, DifferentiableAt ℝ f y :=
    fun y => (hf.differentiable (by simp)).differentiableAt
  have hApprox : ApproximatesLinearOn f (L : E →L[ℝ] E) univ (1/2) := by
    intro x hx y hy
    apply Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ => hdiff x) (fun x _ => (hb x).le) convex_univ hy hx
  have hc : Subsingleton E ∨ (1/2 : NNReal) < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ :=
    .inr (by norm_num [L])
  let h := hApprox.toHomeomorph f hc
  exact ⟨h.toEquiv, fun _ => rfl, h.contDiff_symm (f₀' := fun x => .ofUnit (.oneSub
    (1 - fderiv ℝ f x) (by rw [norm_sub_rev]; exact (hb x).trans (by norm_num))))
    (fun x => (hdiff x).hasFDerivAt.congr_fderiv (sub_sub_cancel 1 _).symm) hf⟩

private theorem spatial_derivative_continuous {G : E × Interval → E} {p : E × Interval}
    (hG : ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G p) :
    ContinuousAt (fun z : E × Interval => fderiv ℝ (fun x => G (x, z.2)) z.1) p := by
  have hh : ContMDiff ((Iₑ.prod Iₜ).prod Iₑ) (Iₑ.prod Iₜ) ∞
      (fun z : (E × Interval) × E => (z.2, z.1.2)) :=
    contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
  have hg := hG.comp (p, p.1) (hh (p, p.1))
  have hfst : ContMDiffAt (Iₑ.prod Iₜ) Iₑ 0 (Prod.fst : E × Interval → E) p :=
    contMDiffAt_fst
  have h := ContMDiffAt.mfderiv («I» := Iₑ) (I' := Iₑ)
    (fun (z : E × Interval) (x : E) => G (x, z.2)) Prod.fst hg hfst (by simp)
  simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using h.continuousAt

private theorem scale_norm_self (y : E) : (‖y‖ / ‖y‖) • y = y := by
  by_cases h : y = 0 <;> simp [h]

private theorem restrict_sphere_equiv (e : E ≃ E) (hn : ∀ y, ‖e y‖ = ‖y‖)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) :
    ∃ d : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3, ∀ y : Sphere 3, (d y : E) = e (y : E) := by
  have hh (y : E) : y ∈ Sphere 3 ↔ e y ∈ Sphere 3 := by
    simp [Sphere, hn y]
  let d := e.subtypeEquiv hh
  have h1 := (he.contMDiff.comp sphere_coe_smooth).codRestrict_sphere
    (n := 3) (fun y : Sphere 3 => (hh y).mp y.prop)
  have h2 := (hi.contMDiff.comp sphere_coe_smooth).codRestrict_sphere
    (n := 3) (fun y : Sphere 3 => (hh (e.symm y)).mpr (by simpa using y.prop))
  exact ⟨⟨d, h1, h2⟩, fun y => rfl⟩

private theorem smooth_slice {G : E × Interval → E} {t : Interval}
    (hs : ∀ y, ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G (y, t)) :
    ContDiff ℝ ∞ (fun y : E => G (y, t)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact ((hs y).comp y (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt

private theorem local_reachability (F : Sphere 1 × Interval → Sphere 3)
    (hF : ContMDiff ((𝓡 1).prod Iₜ) (𝓡 3) ∞ F)
    (hK : ∀ s : Interval, SmoothKnot fun x => F (x, s)) (s : Interval) :
    ∀ᶠ t in 𝓝 s,
      AmbientlyIsotopic (fun x => F (x, s)) (fun x => F (x, t)) ∧
      AmbientlyIsotopic (fun x => F (x, t)) (fun x => F (x, s)) := by
  obtain ⟨u, hu, hu₀, huS, htu⟩ := extend_displacement F hF s (hK s)
  let q : E × Interval → E := fun p => p.1 + u p
  let G : E × Interval → E := fun p => (‖p.1‖ / ‖q p‖) • q p
  have hTrack (x : Sphere 1) (t : Interval) : G (F (x, s), t) = F (x, t) := by
    have hq : q (F (x, s), t) = F (x, t) := by simp [q, htu]
    simp [G, hq]
  have hGood : ∀ᶠ t in 𝓝 s,
      (∀ y, ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G (y, t)) ∧
      (∀ y, ‖G (y, t)‖ = ‖y‖) ∧
      (∃ e : E ≃ E, (∀ y, e y = G (y, t)) ∧ ContDiff ℝ ∞ e.symm) := by
    have hq : ContMDiff (Iₑ.prod Iₜ) Iₑ ∞ q := contMDiff_fst.add hu
    have hU (p : E × Interval) (hp : p.1 ∉ Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2)) :
        q p = p.1 := by simp [q, huS p hp]
    let V₀ : Set (E × Interval) := Prod.fst ⁻¹' Metric.ball (0 : E) (1/2)
    let V₁ : Set (E × Interval) :=
      (Prod.fst ⁻¹' ({0}ᶜ : Set E)) ∩ (q ⁻¹' ({0}ᶜ : Set E))
    let V := V₀ ∪ V₁
    have hV₀ : IsOpen V₀ := Metric.isOpen_ball.preimage continuous_fst
    have hV₁ : IsOpen V₁ := (isOpen_compl_singleton.preimage continuous_fst).inter
      (isOpen_compl_singleton.preimage hq.continuous)
    have hV : IsOpen V := hV₀.union hV₁
    have hq0 (p : E × Interval) (hp : p ∈ V₀) : q p = p.1 :=
      hU p (fun h => h.2 (Metric.ball_subset_closedBall hp))
    have hBase : (fun y : E => G (y, s)) = id := by
      funext y
      simpa [G, q, hu₀, scale_norm_self]
    have hBaseV (y : E) : (y, s) ∈ V := by
      by_cases hy : y = 0
      · left
        change y ∈ Metric.ball 0 (1/2)
        simp [hy]
      · right
        exact ⟨hy, by simpa [q, hu₀] using hy⟩
    have hSmooth (p : E × Interval) (hp : p ∈ V) :
        ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G p := by
      rcases hp with hp | ⟨hp, hpq⟩
      · apply contMDiffAt_fst.congr_of_eventuallyEq
        filter_upwards [hV₀.mem_nhds hp] with z hz
        simp [G, hq0 z hz, scale_norm_self]
      · have hn₁ : ContMDiffAt Iₑ 𝓘(ℝ) ∞ (fun z : E => ‖z‖) p.1 :=
          (contDiffAt_norm ℝ hp).contMDiffAt
        have hn₂ : ContMDiffAt Iₑ 𝓘(ℝ) ∞ (fun z : E => ‖z‖) (q p) :=
          (contDiffAt_norm ℝ hpq).contMDiffAt
        exact ((hn₁.comp p contMDiffAt_fst).div₀ (hn₂.comp p (hq p))
          (norm_ne_zero_iff.mpr hpq)).smul (hq p)
    have hNorm (p : E × Interval) (hp : p ∈ V) : ‖G p‖ = ‖p.1‖ := by
      rcases hp with hp | ⟨_, hn⟩
      · simp [G, hq0 p hp, scale_norm_self]
      · simp [G, norm_smul, show q p ≠ 0 from hn]
    -- Compactness gives a common time neighborhood for points in the closed ball.
    let K := Metric.closedBall (0 : E) 2
    have hTube := (isCompact_closedBall (0 : E) 2).eventually_forall_of_forall_eventually
      (P := fun t y => (y, t) ∈ V ∧
        ‖fderiv ℝ (fun z : E => G (z, t)) y - ContinuousLinearMap.id ℝ E‖ < 1/2)
      (x₀ := s) (fun y _ => by
        have ha := spatial_derivative_continuous (hSmooth (y, s) (hBaseV y))
        have hb := (ha.sub (continuousAt_const (y := ContinuousLinearMap.id ℝ E))).norm
        have hc : ‖fderiv ℝ (fun z : E => G (z, s)) y - ContinuousLinearMap.id ℝ E‖ < 1/2 := by
          rw [hBase, fderiv_id]
          norm_num
        have hn : ∀ᶠ p : E × Interval in 𝓝 (y, s), p ∈ V := hV.mem_nhds (hBaseV y)
        have hp : ContinuousAt (Prod.swap : Interval × E → E × Interval) (s, y) :=
          continuous_swap.continuousAt
        exact (hp.eventually (hn.and (hb.eventually_lt continuousAt_const hc))))
    filter_upwards [hTube] with t ht
    have hGood : ∀ y : E, (y, t) ∈ V ∧
        ‖fderiv ℝ (fun z : E => G (z, t)) y - ContinuousLinearMap.id ℝ E‖ < 1/2 := by
      intro y
      by_cases hy : y ∈ K
      · exact ht y hy
      · have he : y ∈ (Metric.closedBall (0 : E) 2)ᶜ := hy
        have hzero (z : E) (hz : z ∈ (Metric.closedBall (0 : E) 2)ᶜ) : q (z, t) = z :=
          hU (z, t) (fun h => hz (Metric.ball_subset_closedBall h.1))
        have hEq : (fun z : E => G (z, t)) =ᶠ[𝓝 y] id := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds he] with z hz
          simp [G, hzero z hz, scale_norm_self]
        refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩
        · intro hm
          change y = 0 at hm
          exact he (by simp [hm])
        · change q (y, t) ≠ 0
          rw [hzero y he]
          intro hm
          exact he (by simp [hm])
        · rw [hEq.fderiv_eq, fderiv_id]
          norm_num
    refine ⟨fun y => hSmooth (y, t) (hGood y).1, fun y => hNorm (y, t) (hGood y).1, ?_⟩
    apply small_perturbation (fun y => G (y, t)) ?_ (fun y => (hGood y).2)
    exact smooth_slice fun y => hSmooth (y, t) (hGood y).1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hGood
  have key (a) (ha : a ∈ Metric.ball s ε) (b) (hb : b ∈ Metric.ball s ε) :
      AmbientlyIsotopic (fun x => F (x, a)) (fun x => F (x, b)) := by
    have ht (v) := hball (intervalLine_mem_ball ha hb v)
    obtain ⟨hSa, hNa, e, he, hsInv⟩ := hball ha
    have hs : ContDiff ℝ ∞ e := funext he ▸ smooth_slice hSa
    have eInvNorm (y : E) : ‖e.symm y‖ = ‖y‖ := by
      rw [← hNa (e.symm y), ← he, e.apply_symm_apply]
    let P : Sphere 3 × Interval → E × Interval := fun p =>
      (e.symm (p.1 : E), intervalLine a b p.2)
    have hP : ContMDiff ((𝓡 3).prod Iₜ) (Iₑ.prod Iₜ) ∞ P :=
      (hsInv.contMDiff.comp sphere_coe_smooth).prodMap (intervalLine_smooth a b)
    have hH : ContMDiff ((𝓡 3).prod Iₜ) Iₑ ∞ (G ∘ P) :=
      fun p => ((ht p.2).1 _).comp p (hP p)
    have hmem (p : Sphere 3 × Interval) : (G ∘ P) p ∈ Sphere 3 := by
      change dist (G (e.symm (p.1 : E), intervalLine a b p.2)) 0 = 1
      rw [dist_zero_right, (ht p.2).2.1, eInvNorm, sphere_norm]
    refine ⟨Set.codRestrict _ _ hmem, hH.codRestrict_sphere (n := 3) hmem, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨hsu, hn, f, hf, hfi⟩ := ht v
      have hff : (f : E → E) = fun y => G (y, intervalLine a b v) := funext hf
      have hC : ContDiff ℝ ∞ (e.symm.trans f : E → E) := by
        change ContDiff ℝ ∞ (f ∘ e.symm)
        rw [hff]
        exact (smooth_slice hsu).comp hsInv
      have hI : ContDiff ℝ ∞ ((e.symm.trans f).symm : E → E) := by
        change ContDiff ℝ ∞ (e ∘ f.symm)
        exact hs.comp hfi
      have hp (y : E) : ‖(e.symm.trans f) y‖ = ‖y‖ := by
        change ‖f (e.symm y)‖ = ‖y‖
        rw [hf, hn, eInvNorm]
      obtain ⟨d, hd⟩ := restrict_sphere_equiv _ hp hC hI
      exact ⟨d, fun y => Subtype.ext ((hd y).trans (hf _))⟩
    · exact fun y => Subtype.ext (by simp [P, intervalLine_zero, ← he])
    · intro x
      apply Subtype.ext
      change G (e.symm ↑(F (x, a)), intervalLine a b 1) = ↑(F (x, b))
      rw [intervalLine_one, ← hTrack x a, ← he, e.symm_apply_apply, hTrack]
  filter_upwards [Metric.ball_mem_nhds s hε] with t ht
  exact ⟨key s (Metric.mem_ball_self hε) t ht, key t ht s (Metric.mem_ball_self hε)⟩

private theorem knot_postcompose {k : Sphere 1 → Sphere 3} (hk : SmoothKnot k)
    (e : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3) : SmoothKnot (e ∘ k) := by
  refine ⟨?_, e.toHomeomorph.isEmbedding.comp hk.isEmbedding⟩
  obtain ⟨F, ng, ns, hi⟩ := hk.isImmersion
  letI := ng
  letI := ns
  refine ⟨F, ng, ns, fun x => ?_⟩
  let h := hi x
  let c := e.symm.toHomeomorph.transOpenPartialHomeomorph h.codChart
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (Sphere 3) := by
    apply c.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        e.symm.contMDiff.contMDiffOn (fun _ hy => hy)
    · exact e.contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv h.domChart c
    h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas hc ?_ ?_
  · change e.symm (e (k x)) ∈ h.codChart.source
    rw [e.symm_apply_apply]
    exact h.mem_codChart_source
  · intro y hy
    change e.symm (e (k y)) ∈ h.codChart.source
    rw [e.symm_apply_apply]
    exact h.source_subset_preimage_source hy
  · intro z hz
    change (𝓡 3) (h.codChart (e.symm (e (k ((h.domChart.extend (𝓡 1)).symm z))))) =
      h.equiv (z, 0)
    rw [e.symm_apply_apply]
    exact h.writtenInCharts hz

private theorem ambient_trans {k₀ k₁ k₂ : Sphere 1 → Sphere 3} :
    AmbientlyIsotopic k₀ k₁ → AmbientlyIsotopic k₁ k₂ → AmbientlyIsotopic k₀ k₂ := by
  rintro ⟨H, hH, hD, h₀, h₁⟩ ⟨G, hG, hE, g₀, g₁⟩
  refine ⟨fun p => G (H p, p.2), hG.comp (hH.prodMk contMDiff_snd), fun t => ?_,
    by simp [h₀, g₀], by simp [h₁, g₁]⟩
  obtain ⟨e, he⟩ := hD t
  obtain ⟨f, hf⟩ := hE t
  exact ⟨e.trans f, by simp [he, hf]⟩

end

theorem OMA.solution : OMA.R_mo_37942_R1.H2 :=
  ⟨fun _ _ _ _ ⟨F, hF, hK, h₀, h₁⟩ _ => by
    have := PreconnectedSpace.induction₂' _ (local_reachability F hF hK)
      ⟨fun _ _ _ => ambient_trans⟩ 0 1
    rwa [funext h₀, funext h₁] at this,
   fun k _ hk _ ⟨H, hH, hD, h₀, h₁⟩ => ⟨fun p => H (k p.1, p.2),
    hH.comp (hk.contMDiff.prodMap contMDiff_id), fun t => by
      obtain ⟨e, he⟩ := hD t
      rw [show (fun x => H (k x, t)) = e ∘ k from funext fun x => (he (k x)).symm]
      exact knot_postcompose hk e, fun x => h₀ (k x), h₁⟩⟩
