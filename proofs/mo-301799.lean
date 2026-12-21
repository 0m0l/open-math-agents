import OMAStatements.S_mo_301799

/-
Crux: Let E be any finite-dimensional real normed space, G any Hausdorff,
second-countable, connected smooth real Lie group modelled on E with finite
center and Lie algebra of trivial solvable radical, K any maximal compact
subgroup of G, V any complex Banach space, and π any representation of G by
bounded complex-linear operators on V with continuous orbit maps. Assume that
for every finite-dimensional irreducible K-subrepresentation τ of V the sum
of all K-subrepresentations equivalent to τ is finite-dimensional. For every
v in the sum of the finite-dimensional K-subrepresentations of V and
every tangent vector X at 1, let D_X(w) be the derivative at 1 of the orbit
map of w applied to X. There exist real A ≥ 0 and B > 0 such that for every
natural number n, ‖D_X iterated n times on v‖ ≤ A Bⁿ n!.
-/

open OMA.S_mo_301799
open Function Filter Set
open scoped Manifold ContDiff Topology

section Smoothing

open MeasureTheory
open scoped Pointwise

private theorem hasFDerivAt_integral_of_common_compact_support
    {E V Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] {x₀ : E} {U : Set E} (hU : U ∈ 𝓝 x₀)
    {Q : Set Z} (hQ : IsCompact Q) {F : E → Z → V} {F' : E → Z → E →L[ℝ] V}
    (hF : ∀ x ∈ U, Continuous (F x))
    (hF' : ContinuousOn (uncurry F') (U ×ˢ univ))
    (hDiff : ∀ x ∈ U, ∀ z, HasFDerivAt (F · z) (F' x z) x)
    (hZero : ∀ x ∈ U, ∀ z ∉ Q, F x z = 0) :
    HasFDerivAt (fun x => ∫ z, F x z ∂μ) (∫ z, F' x₀ z ∂μ) x₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hhalf : r / 2 < r := by linarith
  let C := Metric.closedBall x₀ (r / 2)
  have hCn : C ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds _ (by positivity)
  have hCU : C ⊆ U := fun x hx => hrU (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hhalf)
  have hCc : IsCompact C := isCompact_closedBall _ _
  have hB := (hCc.prod hQ).bddAbove_image (f := fun p => ‖uncurry F' p‖)
    (hF'.norm.mono (Set.prod_mono hCU (subset_univ _)))
  obtain ⟨B, hB⟩ := hB
  have hzero' (x : E) (hx : x ∈ C) (z : Z) (hz : z ∉ Q) : F' x z = 0 := by
    have hd := hDiff x (hCU hx) z
    have he : (F · z) =ᶠ[𝓝 x] fun _ => (0 : V) := by
      have hne : U ∈ 𝓝 x := mem_of_superset
        ((Metric.isOpen_ball : IsOpen (Metric.ball x₀ r)).mem_nhds
          (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hhalf)) hrU
      exact mem_of_superset hne fun y hy => hZero y hy z hz
    exact (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const 0 x)
  have hxU : x₀ ∈ U := mem_of_mem_nhds hU
  have hz₀ : HasCompactSupport (F x₀) := by
    apply HasCompactSupport.intro hQ
    exact hZero x₀ hxU
  have hc₀ : Continuous (F' x₀) := by
    rw [← continuousOn_univ]
    exact hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ => ⟨hxU, mem_univ _⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := Q.indicator (fun _ => max B 0)) hCn
  · exact mem_of_superset hU fun x hx => (hF x hx).aestronglyMeasurable
  · exact (hF x₀ hxU).integrable_of_hasCompactSupport hz₀
  · exact hc₀.aestronglyMeasurable
  · exact Eventually.of_forall fun z x hx => by
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz]
        exact (hB ⟨(x, z), ⟨hx, hz⟩, rfl⟩).trans (le_max_left _ _)
      · simp [indicator_of_notMem hz, hzero' x hx z hz]
  · exact integrable_indicator_iff hQ.measurableSet |>.mpr
      (integrableOn_const (hQ.measure_lt_top.ne))
  · exact Eventually.of_forall fun z x hx => hDiff x (hCU hx) z

section LieGroup

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (𝓘(ℝ, E)) ∞ G] [T2Space G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem continuous_bounded_orbit_apply [LocallyCompactSpace G]
    (π : BoundedRepresentation G V) (hc : ∀ v : V, Continuous (fun g => π g v)) :
    Continuous (fun gv : G × V => π gv.1 gv.2) := by
  rw [continuous_iff_continuousAt]
  intro gv
  obtain ⟨C, hC, hCg⟩ := exists_compact_mem_nhds gv.1
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun g : C => π g) fun v => by
    have hh := (hC.image (hc v).norm).bddAbove
    exact ⟨_, fun g => hh.choose_spec ⟨g, g.2, rfl⟩⟩
  have hπ : ContinuousAt (fun w : G × V => π w.1 gv.2) gv := (hc gv.2).continuousAt.comp continuous_fst.continuousAt
  have hv : Tendsto (fun w : G × V => ‖π w.1 (w.2 - gv.2)‖) (𝓝 gv) (𝓝 0) := by
    apply squeeze_zero' (g := fun w : G × V => B * ‖w.2 - gv.2‖)
      (Eventually.of_forall fun _ => norm_nonneg _) _ _
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hCg] with w hw
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hB ⟨w.1, hw⟩) (norm_nonneg _))
    · have h : ContinuousAt (fun w : G × V => B * ‖w.2 - gv.2‖) gv :=
        (continuous_const.mul (continuous_snd.sub continuous_const).norm).continuousAt
      simpa [ContinuousAt] using h
  have hv' := tendsto_zero_iff_norm_tendsto_zero.mpr hv
  have he : (fun w : G × V => π w.1 (w.2 - gv.2) + π w.1 gv.2) =
      (fun w => π w.1 w.2) := by
    funext w
    rw [map_sub, sub_add_cancel]
  have ht := hv'.add hπ
  rw [he, zero_add] at ht
  exact ht

private theorem partial_derivative_continuous
    {D H X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ D H) [IsManifold I 1 X]
    {U : Set E} (hU : IsOpen U) (φ : E → X → ℝ)
    (hφ : ContMDiffOn ((𝓘(ℝ, E)).prod I) (𝓘(ℝ, ℝ)) 1 (uncurry φ) (U ×ˢ univ)) :
    ContinuousOn (fun xz : E × X => fderiv ℝ (φ · xz.2) xz.1) (U ×ˢ univ) := by
  intro xz hxz
  have hnear : U ×ˢ (univ : Set X) ∈ 𝓝 xz := (hU.prod isOpen_univ).mem_nhds hxz
  have hf : ContMDiffAt ((𝓘(ℝ, E)).prod I) (𝓘(ℝ, ℝ)) 1 (uncurry φ) xz :=
    (hφ xz hxz).contMDiffAt hnear
  have hc : ContMDiffAt (((𝓘(ℝ, E)).prod I).prod (𝓘(ℝ, E))) (𝓘(ℝ, ℝ))
      1 (uncurry (fun (p : E × X) (u : E) => φ u p.2)) (xz, xz.1) := by
    let P := fun q : (E × X) × E => (q.2, q.1.2)
    have hP : ContMDiffAt (((𝓘(ℝ, E)).prod I).prod (𝓘(ℝ, E)))
        ((𝓘(ℝ, E)).prod I) 1 P (xz, xz.1) :=
      contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst)
    exact (show ContMDiffAt _ _ _ (uncurry φ) (P (xz, xz.1)) from hf).comp _ hP
  have hd := hc.mfderiv (fun (p : E × X) (u : E) => φ u p.2) Prod.fst
    (m := 0) contMDiffAt_fst (by simp)
  have he := inTangentCoordinates_model_space
    (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) (f := (Prod.fst : E × X → E))
    (g := fun p => φ p.1 p.2) (fun p => mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (φ · p.2) p.1) xz
  rw [he] at hd
  simpa only [mfderiv_eq_fderiv] using hd.continuousAt.continuousWithinAt


private noncomputable def conjugated_convolution {K : Subgroup G} [MeasurableSpace K]
    [MeasurableSpace G] (ν : Measure K) (μ : Measure G)
    (π : BoundedRepresentation G V) (φ : G → ℝ) (v : V) : V :=
  ∫ p : K × G, φ p.2 • π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v ∂ν.prod μ

private theorem conjugated_convolution_differentiable [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [Measure.IsMulLeftInvariant μ] [SigmaFinite μ]
    (π : BoundedRepresentation G V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (φ : G → ℝ) (hφ : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) 1 φ) (hφc : HasCompactSupport φ)
    (v : V) :
    MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, V))
      (fun a => π a (conjugated_convolution ν μ π φ v)) (1 : G) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  letI : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := extChartAt (𝓘(ℝ, E)) (1 : G)
  let U := e.target
  have hUo : IsOpen U := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  have hUn : U ∈ 𝓝 (e 1) := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hUn
  let C := Metric.closedBall (e 1) (r / 2)
  let W := Metric.ball (e 1) (r / 2)
  have hwC : W ⊆ C := Metric.ball_subset_closedBall
  have hCU : C ⊆ U := fun x hx => hrU
    (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
  have hecont : ContinuousOn e.symm U := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (1 : G)
  have heSmooth (x : E) (hx : x ∈ U) :
      ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 e.symm x :=
    (contMDiffOn_extChartAt_symm (n := 1) (I := 𝓘(ℝ, E)) (1 : G) x hx).contMDiffAt
      (hUo.mem_nhds hx)
  let T := e.symm '' C
  have hT : IsCompact T := (isCompact_closedBall _ _).image_of_continuousOn (hecont.mono hCU)
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  let Q : Set G := ((K : Set G) * T * (K : Set G)) * tsupport φ
  have hQ : IsCompact Q := ((hKc.mul hT).mul hKc).mul hφc
  let P : (E × (G × G)) → G := fun q => (q.2.1⁻¹ * e.symm q.1 * q.2.1)⁻¹ * q.2.2
  let F₀ : E → (G × G) → ℝ := fun x p => φ (P (x, p))
  have hp (x : E) (hx : x ∈ U) (p : G × G) :
      ContMDiffAt ((𝓘(ℝ, E)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, E)))) (𝓘(ℝ, E)) 1 P (x, p) := by
    let J := (𝓘(ℝ, E)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, E)))
    have hx' : ContMDiffAt J (𝓘(ℝ, E)) 1 (fun q : E × (G × G) => e.symm q.1) (x, p) :=
      (heSmooth x hx).comp _ contMDiffAt_fst
    have hk : ContMDiffAt J (𝓘(ℝ, E)) 1 (fun q : E × (G × G) => q.2.1) (x, p) :=
      contMDiffAt_fst.comp _ contMDiffAt_snd
    have hg : ContMDiffAt J (𝓘(ℝ, E)) 1 (fun q : E × (G × G) => q.2.2) (x, p) :=
      contMDiffAt_snd.comp _ contMDiffAt_snd
    exact (((hk.inv.mul hx').mul hk).inv).mul hg
  have hf₀ : ContMDiffOn ((𝓘(ℝ, E)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, E)))) (𝓘(ℝ, ℝ))
      1 (uncurry F₀) (U ×ˢ univ) :=
    fun q hq => (hφ.contMDiffAt.comp q (hp q.1 hq.1 q.2)).contMDiffWithinAt
  let j : K × G → G × G := fun p => ((p.1 : G), p.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let Z : K × G → V := fun p => π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v
  have hZ : Continuous Z := (hc v).comp
    (((continuous_subtype_val.comp continuous_fst).mul continuous_snd).mul
      ((continuous_subtype_val.comp continuous_fst).inv))
  let F : E → (K × G) → V := fun x p => F₀ x (j p) • Z p
  let F' : E → (K × G) → E →L[ℝ] V := fun x p => (fderiv ℝ (F₀ · (j p)) x).smulRight (Z p)
  have hF (x : E) : Continuous (F x) := by
    have hq : Continuous (fun p : K × G => (p.1 : G)) := continuous_subtype_val.comp continuous_fst
    have hcx : Continuous (fun _ : K × G => e.symm x) := continuous_const
    have hh := (hφ.continuous.comp ((((hq.inv.mul hcx).mul hq).inv).mul continuous_snd)).smul hZ
    exact hh
  have hF' : ContinuousOn (uncurry F') (W ×ˢ univ) := by
    have hd := partial_derivative_continuous (X := G × G)
      ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) hUo F₀ hf₀
    have hprod : Continuous (fun p : E × (K × G) => (p.1, j p.2)) :=
      continuous_fst.prodMk (hj.comp continuous_snd)
    have hD := hd.comp hprod.continuousOn
      (fun (p : E × (K × G)) (hp : p ∈ W ×ˢ univ) =>
        show (p.1, j p.2) ∈ U ×ˢ univ from ⟨hCU (hwC hp.1), mem_univ _⟩)
    exact ((ContinuousLinearMap.smulRightL ℝ E V).continuous.continuousOn.comp hD
      (mapsTo_univ _ _)).clm_apply (hZ.comp continuous_snd).continuousOn
  have hD (x : E) (hx : x ∈ W) (p : K × G) : HasFDerivAt (F · p) (F' x p) x := by
    let J := (𝓘(ℝ, E)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, E)))
    have hinc : ContMDiffAt (𝓘(ℝ, E)) J 1 (fun y : E => (y, j p)) x :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hF₀ : ContMDiffAt J (𝓘(ℝ, ℝ)) 1 (uncurry F₀) (x, j p) :=
      hφ.contMDiffAt.comp _ (hp x (hCU (hwC hx)) (j p))
    have hh : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) 1 (F₀ · (j p)) x := by
      have ht := hF₀.comp x hinc
      exact ht
    exact (hh.contDiffAt.differentiableAt (by simp)).hasFDerivAt.smul_const _
  have hzero (x : E) (hx : x ∈ W) (p : K × G) (hp : p ∉ univ ×ˢ Q) : F x p = 0 := by
    suffices hfz : φ (P (x, j p)) = 0 by
      change φ (P (x, j p)) • Z p = 0
      rw [hfz, zero_smul]
    by_contra hfz
    have hs : P (x, j p) ∈ tsupport φ := subset_tsupport _ hfz
    have hmem : ((p.1 : G)⁻¹ * e.symm x * (p.1 : G)) ∈ (K : Set G) * T * (K : Set G) :=
      mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, K.inv_mem p.1.2, _, ⟨x, hwC hx, rfl⟩, rfl⟩, _, p.1.2, rfl⟩
    apply hp
    refine ⟨mem_univ _, mem_mul.mpr ⟨_, hmem, _, hs, ?_⟩⟩
    simp [P, j, ← mul_assoc]
  have hFdiff := hasFDerivAt_integral_of_common_compact_support (ν.prod μ)
    (x₀ := e 1) (Metric.ball_mem_nhds _ (by positivity : 0 < r / 2))
    (isCompact_univ.prod hQ) (fun x _ => hF x) hF' hD hzero
  let A := conjugated_convolution ν μ π φ v
  have hEq (x : E) : π (e.symm x) A = ∫ p, F x p ∂ν.prod μ := by
    let J : K × G → V := fun p => φ p.2 • Z p
    have hJc : Continuous J := (hφ.continuous.comp continuous_snd).smul hZ
    have hJs : HasCompactSupport J := HasCompactSupport.intro
      (isCompact_univ.prod hφc) (fun p hp => by
        have h : p.2 ∉ tsupport φ := fun hh => hp ⟨mem_univ _, hh⟩
        simp [J, image_eq_zero_of_notMem_tsupport h])
    have hJint : Integrable J (ν.prod μ) := hJc.integrable_of_hasCompactSupport hJs
    have hJ'int : Integrable (fun p => π (e.symm x) (J p)) (ν.prod μ) :=
      (π (e.symm x)).integrable_comp hJint
    have hFint : Integrable (F x) (ν.prod μ) := by
      let Qx := ((K : Set G) * ({e.symm x} : Set G) * (K : Set G)) * tsupport φ
      have hQx : IsCompact Qx := ((hKc.mul isCompact_singleton).mul hKc).mul hφc
      apply (hF x).integrable_of_hasCompactSupport
      apply HasCompactSupport.intro (isCompact_univ.prod hQx)
      intro p hp
      by_contra hne
      have hs : P (x, j p) ∈ tsupport φ := subset_tsupport _ fun h => hne (by simp [F, F₀, h])
      apply hp
      refine ⟨mem_univ _, mem_mul.mpr ⟨(p.1 : G)⁻¹ * e.symm x * (p.1 : G), ?_, _, hs, ?_⟩⟩
      · exact mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, K.inv_mem p.1.2, _, mem_singleton _, rfl⟩, _, p.1.2, rfl⟩
      · simp [P, j, ← mul_assoc]
    change π (e.symm x) (∫ p, J p ∂ν.prod μ) = _
    rw [← (π (e.symm x)).integral_comp_comm hJint, integral_prod _ hJ'int, integral_prod _ hFint]
    congr 1
    funext k
    rw [← integral_mul_left_eq_self (μ := μ) (fun g => F x (k, g)) ((k : G)⁻¹ * e.symm x * k)]
    congr 1
    funext g
    have hprod : (k : G) * (((k : G)⁻¹ * e.symm x * k) * g) * (k : G)⁻¹ =
        e.symm x * ((k : G) * g * (k : G)⁻¹) := by simp [mul_assoc]
    change π (e.symm x) (φ g • π ((k : G) * g * (k : G)⁻¹) v) =
      φ (((k : G)⁻¹ * e.symm x * k)⁻¹ * (((k : G)⁻¹ * e.symm x * k) * g)) •
        π ((k : G) * (((k : G)⁻¹ * e.symm x * k) * g) * (k : G)⁻¹) v
    rw [inv_mul_cancel_left, hprod]
    let T := (π (e.symm x)).restrictScalars ℝ
    calc
      _ = φ g • π (e.symm x) (π ((k : G) * g * (k : G)⁻¹) v) := map_smul T _ _
      _ = _ := congrArg (fun z : V => φ g • z)
        (congrArg (fun B : V →L[ℂ] V => B v) (map_mul π (e.symm x) ((k : G) * g * (k : G)⁻¹)).symm)
  have hloc : DifferentiableAt ℝ (fun x => π (e.symm x) A) (e 1) := by
    rw [show (fun x => π (e.symm x) A) = fun x => ∫ p, F x p ∂ν.prod μ from funext hEq]
    exact hFdiff.differentiableAt
  have hcomp := hloc.mdifferentiableAt.comp (1 : G)
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := 1)).mdifferentiableAt (by simp))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)] with g hg
  change π g A = π (e.symm (e g)) A
  rw [e.left_inv hg]

end LieGroup

section ConvolutionApproximation

open MeasureTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ]
    (π : BoundedRepresentation G V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (φ : G → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)

include hc hφ hφc in
private theorem conjugated_integrand_integrable (v : V) :
    Integrable (fun p : K × G => φ p.2 • π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v)
      (ν.prod μ) := by
  have hk : Continuous (fun p : K × G => (p.1 : G)) :=
    continuous_subtype_val.comp continuous_fst
  have hcF := (hφ.comp continuous_snd).smul ((hc v).comp ((hk.mul continuous_snd).mul hk.inv))
  apply hcF.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (isCompact_univ.prod hφc) (fun p hp => by
    have h : p.2 ∉ tsupport φ := fun h => hp ⟨mem_univ _, h⟩
    change φ p.2 • π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v = 0
    rw [image_eq_zero_of_notMem_tsupport h, zero_smul])

private noncomputable def conjugated_convolution_linear [Measure.IsMulLeftInvariant ν] :
    Representation.IntertwiningMap ((underlyingRepresentation π).comp K.subtype)
      ((underlyingRepresentation π).comp K.subtype) := by
  let A (v : V) := conjugated_convolution ν μ π φ v
  let F (v : V) := fun p : K × G => φ p.2 • π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v
  have hi (v : V) : Integrable (F v) (ν.prod μ) :=
    conjugated_integrand_integrable ν μ π hc φ hφ hφc v
  refine
    { toFun := A
      map_add' := fun v w => ?_
      map_smul' := fun c v => ?_
      isIntertwining' := fun k => ?_ }
  · change (∫ p, F (v + w) p ∂ν.prod μ) =
      (∫ p, F v p ∂ν.prod μ) + (∫ p, F w p ∂ν.prod μ)
    rw [← integral_add (hi v) (hi w)]
    simp only [F, map_add, smul_add]
  · change (∫ p, F (c • v) p ∂ν.prod μ) = c • ∫ p, F v p ∂ν.prod μ
    rw [← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by simp [F, smul_comm c]
  · ext v
    change A (π k v) = π k (A v)
    change (∫ p, F (π k v) p ∂ν.prod μ) = π k (∫ p, F v p ∂ν.prod μ)
    rw [← (π k).integral_comp_comm (hi v), integral_prod _ (hi _),
      integral_prod _ ((π k).integrable_comp (hi v))]
    rw [← integral_mul_left_eq_self (μ := ν)
      (fun a : K => ∫ g, π k (F v (a, g)) ∂μ) k⁻¹]
    congr 1
    funext a
    congr 1
    funext g
    let T := (π (k : G)).restrictScalars ℝ
    change F (π k v) (a, g) = T (F v (k⁻¹ * a, g))
    change φ g • π ((a : G) * g * (a : G)⁻¹) (π k v) =
      T (φ g • π ((↑(k⁻¹ * a) : G) * g * (↑(k⁻¹ * a) : G)⁻¹) v)
    rw [map_smul]
    change φ g • π ((a : G) * g * (a : G)⁻¹) (π k v) =
      φ g • π k (π ((↑(k⁻¹ * a) : G) * g * (↑(k⁻¹ * a) : G)⁻¹) v)
    have hgroup : ((a : G) * g * (a : G)⁻¹) * (k : G) =
        (k : G) * ((↑(k⁻¹ * a) : G) * g * (↑(k⁻¹ * a) : G)⁻¹) := by simp [mul_assoc]
    simp only [← ContinuousLinearMap.mul_apply, ← map_mul, hgroup]

include hc hφ hφc in
private theorem conjugated_convolution_near (v : V) {ε : ℝ} (hε : 0 < ε)
    (hφpos : ∀ g, 0 ≤ φ g) (hφ₁ : ∫ g, φ g ∂μ = 1)
    (hnear : ∀ k : K, ∀ g ∈ tsupport φ, ‖π ((k : G) * g * (k : G)⁻¹) v - v‖ < ε / 2) :
    ‖conjugated_convolution ν μ π φ v - v‖ < ε := by
  let Z (p : K × G) := π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v
  have hφi : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφc
  have hφp : Integrable (fun p : K × G => φ p.2) (ν.prod μ) :=
    hφi.comp_snd ν
  have hconst : (∫ p : K × G, φ p.2 • v ∂ν.prod μ) = v := by
    rw [integral_smul_const, integral_prod _ hφp]
    simp [hφ₁]
  have hi := conjugated_integrand_integrable ν μ π hc φ hφ hφc v
  nth_rw 2 [← hconst]
  rw [conjugated_convolution, ← integral_sub hi (hφp.smul_const v)]
  have he : (fun p : K × G => φ p.2 • π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v -
      φ p.2 • v) = fun p => φ p.2 • (Z p - v) := by
    funext p
    rw [smul_sub]
  rw [he]
  refine (norm_integral_le_of_norm_le (hφp.mul_const (ε / 2))
    (Eventually.of_forall fun p => ?_)).trans_lt ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφpos p.2)]
    by_cases hp : p.2 ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_left (hnear p.1 p.2 hp).le (hφpos _)
    · simp [image_eq_zero_of_notMem_tsupport hp]
  · rw [integral_mul_const, integral_prod _ hφp]
    simpa [hφ₁] using half_lt_self hε


include hc hφ hφc in
private theorem conjugated_convolution_difference [Measure.IsMulLeftInvariant μ]
    (a : G) (v : V) :
    let q := fun p : K × G => φ (((p.1 : G)⁻¹ * a * p.1)⁻¹ * p.2) - φ p.2
    Integrable q (ν.prod μ) ∧
      Integrable (fun p => q p • π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v) (ν.prod μ) ∧
      (π a - 1) (conjugated_convolution ν μ π φ v) =
        ∫ p, q p • π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v ∂ν.prod μ := by
  let H : K × G → G := fun p => (p.1 : G) * p.2 * (p.1 : G)⁻¹
  let J : K × G → G := fun p => ((p.1 : G)⁻¹ * a * p.1)⁻¹ * p.2
  let W : K × G → V := fun p => φ (J p) • π (H p) v
  let S : Set G := (((K : Set G) * ({a} : Set G)) * (K : Set G)) * tsupport φ
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hS : IsCompact S := ((hK.mul isCompact_singleton).mul hK).mul hφc
  have hk : Continuous (fun p : K × G => (p.1 : G)) := continuous_subtype_val.comp continuous_fst
  have hH : Continuous H := (hk.mul continuous_snd).mul hk.inv
  have hJ : Continuous J := (((hk.inv.mul continuous_const).mul hk).inv).mul continuous_snd
  have hz (p : K × G) (hp : p ∉ univ ×ˢ S) : φ (J p) = 0 := by
    by_contra hh
    apply hp
    refine ⟨mem_univ _, mem_mul.mpr ⟨(p.1 : G)⁻¹ * a * p.1, ?_,
      J p, subset_tsupport _ hh, ?_⟩⟩
    · exact mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, K.inv_mem p.1.2, _, mem_singleton _, rfl⟩,
        _, p.1.2, rfl⟩
    · change ((p.1 : G)⁻¹ * a * p.1) * (((p.1 : G)⁻¹ * a * p.1)⁻¹ * p.2) = p.2
      exact mul_inv_cancel_left _ _
  have hWi : Integrable W (ν.prod μ) :=
    ((hφ.comp hJ).smul ((hc v).comp hH)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_univ.prod hS) (fun p hp => by simp [W, hz p hp]))
  have hi := conjugated_integrand_integrable ν μ π hc φ hφ hφc v
  have hj : Integrable (fun p : K × G => φ (J p)) (ν.prod μ) :=
    (hφ.comp hJ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_univ.prod hS) hz)
  refine ⟨hj.sub ((hφ.integrable_of_hasCompactSupport hφc).comp_snd ν), ?_, ?_⟩
  · change Integrable (fun p : K × G => (φ (J p) - φ p.2) • π (H p) v) _
    rw [show (fun p : K × G => (φ (J p) - φ p.2) • π (H p) v) =
      W - (fun p => φ p.2 • π (H p) v) from by
        funext p
        exact sub_smul _ _ _]
    exact hWi.sub hi
  · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_smul]
    rw [integral_sub hWi hi]
    congr 1
    rw [conjugated_convolution, ← (π a).integral_comp_comm hi, integral_prod _ ((π a).integrable_comp hi),
      integral_prod _ hWi]
    congr 1
    funext k
    rw [← integral_mul_left_eq_self (μ := μ) (fun g => W (k, g)) ((k : G)⁻¹ * a * k)]
    congr 1
    funext g
    change π a (φ g • π ((k : G) * g * (k : G)⁻¹) v) =
      φ (((k : G)⁻¹ * a * k)⁻¹ * (((k : G)⁻¹ * a * k) * g)) •
        π ((k : G) * (((k : G)⁻¹ * a * k) * g) * (k : G)⁻¹) v
    have he : (k : G) * (((k : G)⁻¹ * a * k) * g) * (k : G)⁻¹ =
      a * ((k : G) * g * (k : G)⁻¹) := by group
    rw [inv_mul_cancel_left, he]
    calc
      _ = φ g • π a (π ((k : G) * g * (k : G)⁻¹) v) :=
        map_smul ((π a).restrictScalars ℝ) _ _
      _ = _ := by rw [map_mul π a ((k : G) * g * (k : G)⁻¹), ContinuousLinearMap.mul_apply]

end ConvolutionApproximation

end Smoothing

open MeasureTheory
open scoped NNReal

private theorem uniform_lipschitz_in_second
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P] [IsManifold (𝓘(ℝ, E)) 1 P]
    {C : Set P} (hC : IsCompact C) {x₀ : E} {F : P × E → E}
    (hF : ∀ p ∈ C, ContMDiffAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) 1 F (p, x₀)) :
    ∃ (L : ℝ≥0) (U : Set E), U ∈ 𝓝 x₀ ∧
      ∀ p ∈ C, LipschitzOnWith L (fun x => F (p, x)) U := by
  classical
  have hlocal (p : C) : ∃ (L : ℝ≥0) (W : Set P) (U : Set E),
      W ∈ 𝓝 (p : P) ∧ U ∈ 𝓝 x₀ ∧
      ∀ q ∈ W, LipschitzOnWith L (fun x => F (q, x)) U := by
    let e := extChartAt (𝓘(ℝ, E)) (p : P)
    let f : E × E → E := fun a => F (e.symm a.1, a.2)
    have ht : e (p : P) ∈ e.target :=
      e.map_source (mem_extChartAt_source (I := 𝓘(ℝ, E)) (p : P))
    have he : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 e.symm (e (p : P)) :=
      (contMDiffOn_extChartAt_symm (n := 1) (I := 𝓘(ℝ, E)) (p : P) _ ht).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) _).mem_nhds ht)
    have hpair : ContMDiffAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, E)))
        ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 1 (fun a : E × E => (e.symm a.1, a.2))
          (e (p : P), x₀) :=
      (he.comp (e (p : P), x₀) contMDiffAt_fst).prodMk contMDiffAt_snd
    have hff : ContMDiffAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) 1 f (e (p : P), x₀) := by
      apply ContMDiffAt.comp _ _ hpair
      rw [e.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, E)) (p : P))]
      exact hF p p.2
    have hfd : ContDiffAt ℝ 1 f (e (p : P), x₀) := by
      apply ContMDiffAt.contDiffAt
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hff
      exact hff
    obtain ⟨L, S, hS, hlip⟩ := hfd.exists_lipschitzOnWith
    obtain ⟨B, hB, U, hU, hBU⟩ := mem_nhds_prod_iff.mp hS
    refine ⟨L, e.source ∩ e ⁻¹' B, U,
      inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) _)
        ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) _).preimage_mem_nhds hB),
      hU, ?_⟩
    intro q hq
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
    have hx' : (e q, x) ∈ S := hBU ⟨hq.2, hx⟩
    have hy' : (e q, y) ∈ S := hBU ⟨hq.2, hy⟩
    have h := hlip.dist_le_mul _ hx' _ hy'
    simpa [f, Prod.dist_eq, e.left_inv hq.1] using h
  choose L W U hW hU hL using hlocal
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun p hp => W ⟨p, hp⟩)
    (fun p hp => hW ⟨p, hp⟩)
  refine ⟨t.sup L, ⋂ p ∈ t, U p, (Filter.biInter_finset_mem t).mpr (fun p _ => hU p), ?_⟩
  intro p hp
  obtain ⟨q, hqt, hqp⟩ := mem_iUnion₂.mp (ht hp)
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
  exact ((hL q p hqp).dist_le_mul x (mem_iInter₂.mp hx q hqt) y (mem_iInter₂.mp hy q hqt)).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup hqt)) dist_nonneg)


section ChartBalls

open MeasureTheory
open scoped Pointwise

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (𝓘(ℝ, E)) ∞ G]

private noncomputable abbrev unitChart := extChartAt (𝓘(ℝ, E)) (1 : G)

private noncomputable def chartBall (r : ℝ) : Set G :=
  (unitChart (E := E) (G := G)).source ∩ (unitChart (E := E) (G := G)) ⁻¹' Metric.closedBall ((unitChart (E := E) (G := G)) 1) r

private theorem chartBall_mono {r s : ℝ} (h : r ≤ s) :
    chartBall (E := E) (G := G) r ⊆ chartBall (E := E) (G := G) s :=
  inter_subset_inter_right _ (preimage_mono (Metric.closedBall_subset_closedBall h))

private theorem chartBall_mem_nhds {r : ℝ} (hr : 0 < r) :
    chartBall (E := E) (G := G) r ∈ 𝓝 (1 : G) :=
  inter_mem (extChartAt_source_mem_nhds _)
    ((continuousAt_extChartAt _).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr))

private theorem exists_chartBall_subset {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ r > 0, Metric.closedBall ((unitChart (E := E) (G := G)) 1) r ⊆ (unitChart (E := E) (G := G)).target ∧ chartBall (E := E) r ⊆ U := by
  have h := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) (1 : G)).preimage_mem_nhds
    (show U ∈ 𝓝 ((unitChart (E := E) (G := G)).symm ((unitChart (E := E) (G := G)) 1)) by simpa using hU)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)) h)
  have hh : Metric.closedBall ((unitChart (E := E) (G := G)) 1) (r / 2) ⊆ _ :=
    (Metric.closedBall_subset_ball (by linarith)).trans hB
  refine ⟨r / 2, by positivity, fun x hx => (hh hx).1, fun g hg => ?_⟩
  have hgg : (unitChart (E := E) (G := G)).symm ((unitChart (E := E) (G := G)) g) ∈ U := (hh hg.2).2
  rwa [(unitChart (E := E) (G := G)).left_inv hg.1] at hgg

private theorem chartBall_eq_image {r : ℝ}
    (hr : Metric.closedBall ((unitChart (E := E) (G := G)) 1) r ⊆ (unitChart (E := E) (G := G)).target) :
    chartBall (E := E) (G := G) r = (unitChart (E := E) (G := G)).symm '' Metric.closedBall ((unitChart (E := E) (G := G)) 1) r := by
  ext g
  constructor
  · exact fun hg => ⟨(unitChart (E := E) (G := G)) g, hg.2, (unitChart (E := E) (G := G)).left_inv hg.1⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(unitChart (E := E) (G := G)).map_target (hr hx), by simpa only [mem_preimage, (unitChart (E := E) (G := G)).right_inv (hr hx)] using hx⟩

private theorem isCompact_chartBall [ProperSpace E] {r : ℝ}
    (hr : Metric.closedBall ((unitChart (E := E) (G := G)) 1) r ⊆ (unitChart (E := E) (G := G)).target) :
    IsCompact (chartBall (E := E) (G := G) r) := by
  rw [chartBall_eq_image hr]
  exact (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) _).mono hr)

private theorem uniform_chart_displacement {C : Set G} (hC : IsCompact C)
    {F : G × G → G} (hF : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) 1 F)
    (hsource : ∀ p ∈ C, F (p, 1) ∈ (unitChart (E := E) (G := G)).source) :
    ∃ (L : ℝ≥0) (U : Set G), U ∈ 𝓝 (1 : G) ∧
      (∀ p ∈ C, ∀ g ∈ U, F (p, g) ∈ (unitChart (E := E) (G := G)).source) ∧
      ∀ p ∈ C, ∀ g ∈ U, ∀ h ∈ U, dist ((unitChart (E := E) (G := G)) (F (p, g))) ((unitChart (E := E) (G := G)) (F (p, h))) ≤ L * dist ((unitChart (E := E) (G := G)) g) ((unitChart (E := E) (G := G)) h) := by
  let B : G × E → E := fun q => (unitChart (E := E) (G := G)) (F (q.1, (unitChart (E := E) (G := G)).symm q.2))
  have hB (p : G) (hp : p ∈ C) :
      ContMDiffAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) 1 B (p, (unitChart (E := E) (G := G)) 1) := by
    have ht : (unitChart (E := E) (G := G)) 1 ∈ (unitChart (E := E) (G := G)).target := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
    have he : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 (unitChart (E := E) (G := G)).symm ((unitChart (E := E) (G := G)) 1) :=
      (contMDiffOn_extChartAt_symm (n := 1) (I := 𝓘(ℝ, E)) (1 : G) _ ht).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) _).mem_nhds ht)
    have hpair : ContMDiffAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, E)))
        ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 1 (fun q : G × E => (q.1, (unitChart (E := E) (G := G)).symm q.2)) (p, (unitChart (E := E) (G := G)) 1) :=
      contMDiffAt_fst.prodMk (he.comp (p, (unitChart (E := E) (G := G)) 1) contMDiffAt_snd)
    have hh := hF.contMDiffAt.comp (p, (unitChart (E := E) (G := G)) 1) hpair
    refine (contMDiffAt_extChartAt' (n := 1) (I := 𝓘(ℝ, E)) ?_).comp (p, (unitChart (E := E) (G := G)) 1) hh
    simpa only [unitChart, extChartAt_to_inv, extChartAt_source] using hsource p hp
  obtain ⟨L, U, hU, hL⟩ := uniform_lipschitz_in_second hC hB
  have ho : IsOpen (F ⁻¹' (unitChart (E := E) (G := G)).source) := (isOpen_extChartAt_source _).preimage hF.continuous
  have hs : C ×ˢ ({(1 : G)} : Set G) ⊆ F ⁻¹' (unitChart (E := E) (G := G)).source := by
    rintro ⟨p, g⟩ ⟨hp, hg⟩
    have : g = 1 := mem_singleton_iff.mp hg
    subst g
    exact hsource p hp
  obtain ⟨A, D, _, hDo, hA, hD, hAD⟩ := generalized_tube_lemma hC isCompact_singleton ho hs
  refine ⟨L, ((unitChart (E := E) (G := G)).source ∩ (unitChart (E := E) (G := G)) ⁻¹' U) ∩ D, inter_mem
    (inter_mem (extChartAt_source_mem_nhds _) ((continuousAt_extChartAt _).preimage_mem_nhds hU))
    (hDo.mem_nhds (hD (mem_singleton _))), ?_, ?_⟩
  · exact fun p hp g hg => hAD ⟨hA hp, hg.2⟩
  · intro p hp g hg h hh
    have h := (hL p hp).dist_le_mul _ hg.1.2 _ hh.1.2
    simpa only [B, (unitChart (E := E) (G := G)).left_inv hg.1.1, (unitChart (E := E) (G := G)).left_inv hh.1.1] using h



variable [T2Space G] [ProperSpace E] [MeasurableSpace G] [BorelSpace G]

private theorem haar_chartBall_ratio (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    [IsFiniteMeasureOnCompacts μ] :
    ∃ (N R : ℝ), 0 ≤ N ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        μ.real (chartBall (E := E) (G := G) (3 * r)) ≤
          N * μ.real (chartBall (E := E) (G := G) r) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  classical
  let e := unitChart (E := E) (G := G)
  let S := chartBall (E := E) (G := G)
  have hne : (fun g : G => g⁻¹) ⁻¹' e.source ∈ 𝓝 (1 : G) := by
    apply continuous_inv.continuousAt.preimage_mem_nhds
    simpa only [inv_one] using extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)
  obtain ⟨c, hc, hct, hci⟩ := exists_chartBall_subset (E := E) hne
  have hcC : IsCompact (S c) := isCompact_chartBall hct
  let F : G × G → G := fun q => q.1⁻¹ * q.2
  have hf : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) 1 F :=
    contMDiff_fst.inv.mul contMDiff_snd
  obtain ⟨L, U, hU, hsrc, hLip⟩ := uniform_chart_displacement hcC hf
    (fun p hp => by change p⁻¹ * 1 ∈ e.source; rw [mul_one]; exact hci hp)
  obtain ⟨b, hb, hbt, hbu⟩ := exists_chartBall_subset (E := E) hU
  let q := min b c
  have hq : 0 < q := lt_min hb hc
  have hqb : q ≤ b := min_le_left _ _
  have hqc : q ≤ c := min_le_right _ _
  let ε := ((L : ℝ) + 1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  -- Rescale one finite cover of the model-space ball for every radius r.
  obtain ⟨t, ht, hcover⟩ := (isCompact_closedBall (0 : E) 3).elim_nhds_subcover
    (fun x => Metric.ball x ε) (fun x _ => Metric.ball_mem_nhds x hε)
  refine ⟨t.card, q / 3, by positivity, by positivity, ?_⟩
  intro r hr hrq
  have h3q : 3 * r ≤ q := by linarith
  have hrb : r ≤ b := by linarith
  have hr3b : 3 * r ≤ b := h3q.trans hqb
  have hrt : Metric.closedBall (e 1) r ⊆ e.target := (Metric.closedBall_subset_closedBall hrb).trans hbt
  have hr3t : Metric.closedBall (e 1) (3 * r) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr3b).trans hbt
  let a (u : E) := e.symm (e 1 + r • u)
  have hu (u : E) (hu : u ∈ t) : e 1 + r • u ∈ Metric.closedBall (e 1) (3 * r) := by
    have hh := ht u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    nlinarith
  have ha (u : E) (hu' : u ∈ t) : a u ∈ S (3 * r) := by
    rw [show S (3 * r) = e.symm '' Metric.closedBall (e 1) (3 * r) from chartBall_eq_image hr3t]
    exact ⟨_, hu u hu', rfl⟩
  have hsub : S (3 * r) ⊆ ⋃ u : t, (fun g : G => (a u.1)⁻¹ * g) ⁻¹' S r := by
    intro g hg
    let x := r⁻¹ • (e g - e 1)
    have hx : x ∈ Metric.closedBall (0 : E) 3 := by
      have hh := Metric.mem_closedBall.mp hg.2
      rw [dist_eq_norm] at hh
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, div_le_iff₀ hr]
      linarith
    obtain ⟨u, hut, hxu⟩ := mem_iUnion₂.mp (hcover hx)
    let p := a u
    have hp := ha u hut
    have hpC : p ∈ S c := chartBall_mono (h3q.trans hqc) hp
    have hpU : p ∈ U := hbu (chartBall_mono hr3b hp)
    have hgU : g ∈ U := hbu (chartBall_mono hr3b hg)
    refine mem_iUnion.mpr ⟨⟨u, hut⟩, ?_⟩
    change p⁻¹ * g ∈ S r
    refine ⟨hsrc p hpC g hgU, Metric.mem_closedBall.mpr ?_⟩
    have hl := hLip p hpC g hgU p hpU
    change dist (e (p⁻¹ * g)) (e (p⁻¹ * p)) ≤ (L : ℝ) * dist (e g) (e p) at hl
    rw [inv_mul_cancel] at hl
    refine hl.trans ?_
    have hpr : e p = e 1 + r • u := e.right_inv (hr3t (hu u hut))
    have hxr : r • x = e g - e 1 := by
      dsimp [x]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have heq : e g - e p = r • (x - u) := by
      rw [smul_sub, hxr, hpr]
      abel
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hxu' : ‖x - u‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hxu
    have hLe : (L : ℝ) * ε ≤ 1 := by
      dsimp [ε]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    calc
      _ ≤ (L : ℝ) * (r * ε) := by gcongr
      _ = r * ((L : ℝ) * ε) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hLe hr.le
  -- The resulting cover in G uses only left translates of the inner ball.
  have hμ : μ (S (3 * r)) ≤ (t.card : ENNReal) * μ (S r) := by
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
    simp only [measure_preimage_mul]
    simp [nsmul_eq_mul]
  have hfin : μ (S r) ≠ ⊤ := (isCompact_chartBall hrt).measure_lt_top.ne
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) hμ


private noncomputable def chartBumpProfile (r : ℝ) (x : ℝ) : ℝ := max 0 (min 1 (2 - x / r))

private noncomputable def chartBump (r : ℝ) (g : G) : ℝ := by
  classical
  exact if g ∈ (unitChart (E := E) (G := G)).source then
    chartBumpProfile r (dist ((unitChart (E := E) (G := G)) g) ((unitChart (E := E) (G := G)) 1))
  else 0

private theorem chartBump_nonneg (r : ℝ) (g : G) : 0 ≤ chartBump (E := E) r g := by
  unfold chartBump
  split <;> simp [chartBumpProfile]

private theorem chartBump_one_of_mem {r : ℝ} (hr : 0 < r)
    {g : G} (hg : g ∈ chartBall (E := E) r) : chartBump (E := E) r g = 1 := by
  have h := Metric.mem_closedBall.mp hg.2
  have hd := (div_le_one₀ hr).mpr h
  rw [chartBump, if_pos hg.1]
  unfold chartBumpProfile
  rw [min_eq_left (by linarith : 1 ≤ 2 - dist _ _ / r)]
  norm_num

private theorem chartBump_zero_of_not_mem {r : ℝ} (hr : 0 < r)
    {g : G} (hg : g ∉ chartBall (E := E) (2 * r)) : chartBump (E := E) r g = 0 := by
  unfold chartBump
  split
  · rename_i h
    have hn : 2 * r < dist ((unitChart (E := E) (G := G)) g) ((unitChart (E := E) (G := G)) 1) :=
      lt_of_not_ge (fun hd => hg ⟨h, Metric.mem_closedBall.mpr hd⟩)
    have hh : 2 ≤ dist ((unitChart (E := E) (G := G)) g) ((unitChart (E := E) (G := G)) 1) / r :=
      (le_div_iff₀ hr).mpr hn.le
    unfold chartBumpProfile
    exact max_eq_left (min_le_right _ _ |>.trans (sub_nonpos.mpr hh))
  · rfl

private theorem chartBump_profile_bound {r : ℝ} (hr : 0 < r) {g h : G}
    (hg : g ∈ (unitChart (E := E) (G := G)).source)
    (hh : h ∈ (unitChart (E := E) (G := G)).source) :
    |chartBump (E := E) r g - chartBump (E := E) r h| ≤
      dist ((unitChart (E := E) (G := G)) g) ((unitChart (E := E) (G := G)) h) / r := by
  let e := unitChart (E := E) (G := G)
  have h₁ (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
    simpa using abs_max_sub_max_le_max (0 : ℝ) x 0 y
  have h₂ (x y : ℝ) : |min 1 x - min 1 y| ≤ |x - y| := by
    simpa using abs_min_sub_min_le_max (1 : ℝ) x 1 y
  simp only [chartBump, if_pos hg, if_pos hh, chartBumpProfile]
  refine (h₁ _ _).trans ((h₂ _ _).trans ?_)
  have he : (2 - dist (e g) (e 1) / r) - (2 - dist (e h) (e 1) / r) =
      (dist (e h) (e 1) - dist (e g) (e 1)) / r := by ring
  rw [he, abs_div, abs_of_pos hr, dist_comm (e g) (e h)]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hr.le

private theorem chartBump_continuous {r : ℝ} (hr : 0 < r)
    (ht : Metric.closedBall ((unitChart (E := E) (G := G)) 1) (2 * r) ⊆
      (unitChart (E := E) (G := G)).target) :
    Continuous (chartBump (E := E) (G := G) r) := by
  rw [continuous_iff_continuousAt]
  intro g
  let e := unitChart (E := E) (G := G)
  by_cases hg : g ∈ e.source
  · apply ContinuousAt.congr_of_eventuallyEq (f := fun h => chartBumpProfile r (dist (e h) (e 1)))
    · have hd := (continuousAt_extChartAt' (I := 𝓘(ℝ, E)) hg).dist (continuousAt_const (y := e 1))
      exact continuousAt_const.max (continuousAt_const.min (continuousAt_const.sub (hd.div_const _)))
    · filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (1 : G)).mem_nhds hg] with h hh
      change h ∈ (unitChart (E := E) (G := G)).source at hh
      rw [chartBump, if_pos hh]
  · have hclosed := (isCompact_chartBall ht).isClosed
    have hg' : g ∈ (chartBall (E := E) (G := G) (2 * r))ᶜ := fun h => hg h.1
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hclosed.isOpen_compl.mem_nhds hg'] with h hh
    exact chartBump_zero_of_not_mem hr hh

private theorem normalized_chartBump (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {r : ℝ} (hr : 0 < r)
    (ht : Metric.closedBall ((unitChart (E := E) (G := G)) 1) (2 * r) ⊆
      (unitChart (E := E) (G := G)).target) :
    ∃ m > 0, μ.real (chartBall (E := E) (G := G) r) ≤ m ∧
      Continuous (fun g : G => (chartBump (E := E) r g) / m) ∧
      tsupport (fun g : G => (chartBump (E := E) r g) / m) ⊆ chartBall (E := E) (2 * r) ∧
      (∀ g : G, 0 ≤ chartBump (E := E) r g / m) ∧
      ∫ g : G, chartBump (E := E) r g / m ∂μ = 1 := by
  let f := chartBump (E := E) (G := G) r
  have hs := isCompact_chartBall ht
  have hf := chartBump_continuous hr ht
  have hfc : HasCompactSupport f := HasCompactSupport.intro hs
    (fun g hg => chartBump_zero_of_not_mem hr hg)
  have h1 : f 1 = 1 := chartBump_one_of_mem hr (mem_of_mem_nhds (chartBall_mem_nhds hr))
  let m := ∫ g, f g ∂μ
  have hm : 0 < m := hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc
    (chartBump_nonneg _) (h1.symm ▸ one_ne_zero)
  have hsmall := isCompact_chartBall
    ((Metric.closedBall_subset_closedBall (show r ≤ 2 * r by linarith)).trans ht)
  have hle : μ.real (chartBall (E := E) (G := G) r) ≤ m := by
    rw [← integral_indicator_one hsmall.measurableSet]
    apply integral_mono_of_nonneg (Eventually.of_forall fun g => indicator_nonneg (fun _ _ => zero_le_one) _)
      (hf.integrable_of_hasCompactSupport hfc)
    apply Eventually.of_forall
    intro g
    change (chartBall (E := E) r).indicator (fun _ => (1 : ℝ)) g ≤ chartBump (E := E) r g
    by_cases hg : g ∈ chartBall (E := E) r
    · rw [indicator_of_mem hg, chartBump_one_of_mem hr hg]
    · rw [indicator_of_notMem hg]
      exact chartBump_nonneg _ _
  refine ⟨m, hm, hle, hf.div_const _, closure_minimal (fun g hg => ?_) hs.isClosed,
    fun g => div_nonneg (chartBump_nonneg _ _) hm.le, ?_⟩
  · by_contra h
    exact hg (by simp [chartBump_zero_of_not_mem hr h])
  · rw [integral_div]
    exact div_self hm.ne'


set_option maxHeartbeats 800000 in
private theorem small_convolution_data [SecondCountableTopology G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (π : BoundedRepresentation G V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [μ.IsMulLeftInvariant] [SigmaFinite μ]
    (s : ℝ → G) (hs₀ : s 0 = 1)
    (hs : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 s 0)
    (W : Set G) (hW : W ∈ 𝓝 1) :
    ∃ M B : ℝ, 0 < M ∧ 0 < B ∧ ∀ n : ℕ, 0 < n →
      ∃ (φ : G → ℝ) (δ : ℝ) (P : ℕ → Set G),
        0 < δ ∧ (1 : G) ∈ P 0 ∧ Continuous φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ W ∧ (∀ g, 0 ≤ φ g) ∧ (∫ g, φ g ∂μ) = 1 ∧
        ∀ j < n, ∀ p ∈ P j, ∀ t : ℝ, |t| < δ →
          let q := fun z : K × G => φ (((z.1 : G)⁻¹ * (p⁻¹ * s t * p) * z.1)⁻¹ * z.2) - φ z.2
          (∫ z, |q z| ∂ν.prod μ) ≤ B * n * |t| ∧
          ∀ z, q z ≠ 0 →
            p * ((z.1 : G) * z.2 * (z.1 : G)⁻¹) ∈ P (j + 1) ∧
            ‖π ((z.1 : G) * z.2 * (z.1 : G)⁻¹)‖ ≤ M := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  let e := unitChart (E := E) (G := G)
  let S := chartBall (E := E) (G := G)
  obtain ⟨c, hc₀, hct, _⟩ := exists_chartBall_subset (E := E) (Filter.univ_mem : (univ : Set G) ∈ 𝓝 1)
  let C := S c
  have hC : IsCompact C := isCompact_chartBall hct
  have hCn : C ∈ 𝓝 (1 : G) := chartBall_mem_nhds hc₀
  have hCs : C ⊆ e.source := inter_subset_left
  have h1C : (1 : G) ∈ C := mem_of_mem_nhds hCn
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := fun g : C => π g) fun v => by
    have hh := (hC.image (hc v).norm).bddAbove
    exact ⟨_, fun g => hh.choose_spec ⟨g, g.2, rfl⟩⟩
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hπ (g : G) (hg : g ∈ C) : ‖π g‖ ≤ M := (hM₀ ⟨g, hg⟩).trans (le_max_right _ _)
  have hmul : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) 1
      (fun q : G × G => q.1 * q.2) := contMDiff_fst.mul contMDiff_snd
  have hlmul : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) 1
      (fun q : G × G => q.2 * q.1) := contMDiff_snd.mul contMDiff_fst
  have hconj : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) 1
      (fun q : G × G => q.1⁻¹ * q.2 * q.1) := (contMDiff_fst.inv.mul contMDiff_snd).mul contMDiff_fst
  obtain ⟨L₁, U₁, hU₁, hmS, hmL⟩ := uniform_chart_displacement hC hmul
    (fun p hp => by simpa only [mul_one] using hCs hp)
  obtain ⟨L₂, U₂, hU₂, hlS, hlL⟩ := uniform_chart_displacement hC hlmul
    (fun p hp => by simpa only [one_mul] using hCs hp)
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨L₃, U₃, hU₃, hcS, hcL⟩ := uniform_chart_displacement (hC.mul hK) hconj
    (fun p _ => by simpa only [mul_one, inv_mul_cancel] using
      mem_extChartAt_source (I := 𝓘(ℝ, E)) (1 : G))
  obtain ⟨b, hb, hbt, hbu⟩ := exists_chartBall_subset (E := E)
    (inter_mem (inter_mem (inter_mem hU₁ hU₂) hU₃) (inter_mem hCn hW))
  have hb₁ : S b ⊆ U₁ := fun g hg => (hbu hg).1.1.1
  have hb₂ : S b ⊆ U₂ := fun g hg => (hbu hg).1.1.2
  have hb₃ : S b ⊆ U₃ := fun g hg => (hbu hg).1.2
  have hbC : S b ⊆ C := fun g hg => (hbu hg).2.1
  have hbW : S b ⊆ W := fun g hg => (hbu hg).2.2
  have h1b : (1 : G) ∈ S b := mem_of_mem_nhds (chartBall_mem_nhds hb)
  let L : ℝ := 1 + L₁ + L₂ + L₃
  have hL₁ : (L₁ : ℝ) ≤ L := by dsimp [L]; linarith [L₂.coe_nonneg, L₃.coe_nonneg]
  have hL₂ : (L₂ : ℝ) ≤ L := by dsimp [L]; linarith [L₁.coe_nonneg, L₃.coe_nonneg]
  have hL₃ : (L₃ : ℝ) ≤ L := by dsimp [L]; linarith [L₁.coe_nonneg, L₂.coe_nonneg]
  have hL : 1 ≤ L := by dsimp [L]; linarith [L₁.coe_nonneg, L₂.coe_nonneg, L₃.coe_nonneg]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hmulB {p g : G} (hp : p ∈ C) (hg : g ∈ S b) :
      p * g ∈ e.source ∧ dist (e (p * g)) (e p) ≤ L * dist (e g) (e 1) := by
    refine ⟨hmS p hp g (hb₁ hg), ?_⟩
    simpa only [mul_one] using (hmL p hp g (hb₁ hg) 1 (hb₁ h1b)).trans
      (mul_le_mul_of_nonneg_right hL₁ dist_nonneg)
  have hlmulB {p g : G} (hp : p ∈ C) (hg : g ∈ S b) :
      g * p ∈ e.source ∧ dist (e (g * p)) (e p) ≤ L * dist (e g) (e 1) := by
    refine ⟨hlS p hp g (hb₂ hg), ?_⟩
    simpa only [one_mul] using (hlL p hp g (hb₂ hg) 1 (hb₂ h1b)).trans
      (mul_le_mul_of_nonneg_right hL₂ dist_nonneg)
  have hconjB {p g : G} (hp : p ∈ C * (K : Set G)) (hg : g ∈ S b) :
      p⁻¹ * g * p ∈ e.source ∧ dist (e (p⁻¹ * g * p)) (e 1) ≤ L * dist (e g) (e 1) := by
    refine ⟨hcS p hp g (hb₃ hg), ?_⟩
    simpa only [mul_one, inv_mul_cancel] using (hcL p hp g (hb₃ hg) 1 (hb₃ h1b)).trans
      (mul_le_mul_of_nonneg_right hL₃ dist_nonneg)
  have hcurve (f : ℝ → G) (hf : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 f 0) (hf₀ : f 0 = 1) :
      ∃ (J : ℝ≥0) (a : ℝ), 0 < a ∧ ∀ t : ℝ, |t| < a →
        f t ∈ S b ∧ dist (e (f t)) (e 1) ≤ J * |t| := by
    have hchart : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 e (f 0) := by
      rw [hf₀]
      exact contMDiffAt_extChartAt
    obtain ⟨J, U, hU, hJ⟩ := (hchart.comp 0 hf).contDiffAt.exists_lipschitzOnWith
    obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hU (hf.continuousAt.preimage_mem_nhds
        (show S b ∈ 𝓝 (f 0) by rw [hf₀]; exact chartBall_mem_nhds hb)))
    refine ⟨J, a, ha, ?_⟩
    intro t ht
    have ht' : t ∈ Metric.ball (0 : ℝ) a := by simpa [Real.dist_eq] using ht
    have ht₀ : (0 : ℝ) ∈ Metric.ball (0 : ℝ) a := Metric.mem_ball_self ha
    refine ⟨(haU ht').2, ?_⟩
    simpa [Function.comp_def, hf₀, Real.dist_eq] using hJ.dist_le_mul t (haU ht').1 0 (haU ht₀).1
  obtain ⟨J₁, a₁, ha₁, hs₁⟩ := hcurve s hs hs₀
  obtain ⟨J₂, a₂, ha₂, hs₂⟩ := hcurve (fun t => (s t)⁻¹) hs.inv (by simp [hs₀])
  let J : ℝ := 1 + J₁ + J₂
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨N, R₀, hN, hR₀, hratio⟩ := haar_chartBall_ratio (E := E) μ
  let R := min R₀ (b / (12 * L ^ 2))
  have hR : 0 < R := lt_min hR₀ (by positivity)
  let B := (N + 1) * (L ^ 2 * J) / R
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨M, B, hM, hB, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- Each increment has size proportional to r, so n increments stay in a fixed chart.
  let r := R / n
  have hr : 0 < r := by positivity
  have hnr : (n : ℝ) * r = R := by dsimp [r]; field_simp
  have hrle : r ≤ R := by
    rw [← hnr]
    exact le_mul_of_one_le_left hr.le (by exact_mod_cast hn)
  have hRle : 12 * L ^ 2 * R ≤ b := by
    have ht : R ≤ b / (12 * L ^ 2) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 12 * L ^ 2)).mp ht]
  have hscale : 3 * L ^ 2 * R ≤ b := by nlinarith [sq_nonneg L]
  have hsmall : 3 * L * r ≤ b := by
    have h₁ := mul_nonneg hr.le (mul_nonneg hLp.le (sub_nonneg.mpr hL))
    have h₂ := mul_nonneg (sub_nonneg.mpr hrle) (sq_nonneg L)
    exact le_trans (by nlinarith [h₁, h₂]) hscale
  have h3b : 3 * r ≤ b := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hL)]
  have h2t : Metric.closedBall (e 1) (2 * r) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hbt
  have h3c : IsCompact (S (3 * r)) := isCompact_chartBall
    ((Metric.closedBall_subset_closedBall h3b).trans hbt)
  obtain ⟨m, hm, hmμ, hf, hfs, hfp, hf₁⟩ := normalized_chartBump μ hr h2t
  let φ := fun g : G => chartBump (E := E) r g / m
  have hfc : HasCompactSupport φ := (isCompact_chartBall h2t).of_isClosed_subset isClosed_closure hfs
  let δ := min a₁ (min a₂ (r / (L ^ 2 * J)))
  have hδ : 0 < δ := lt_min ha₁ (lt_min ha₂ (by positivity))
  -- P j bounds the accumulated product after j increments.
  let P (j : ℕ) := S (3 * L ^ 2 * j * r)
  have hP (j : ℕ) (hj : j ≤ n) : P j ⊆ C := by
    apply (chartBall_mono (s := b) ?_).trans hbC
    have hjR : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hh : 3 * L ^ 2 * (j : ℝ) * r ≤ 3 * L ^ 2 * n * r := by gcongr
    calc
      _ ≤ _ := hh
      _ = 3 * L ^ 2 * ((n : ℝ) * r) := by ring
      _ = 3 * L ^ 2 * R := by rw [hnr]
      _ ≤ b := hscale
  refine ⟨φ, δ, P, hδ, ?_, hf, hfc, hfs.trans ((chartBall_mono (by linarith only [hr, h3b] : 2 * r ≤ b)).trans hbW),
    hfp, hf₁, ?_⟩
  · exact ⟨mem_extChartAt_source _, Metric.mem_closedBall.mpr (by simp)⟩
  intro j hj p hp t ht
  have htd : L ^ 2 * J * |t| ≤ r := by
    have htδ : |t| ≤ r / (L ^ 2 * J) :=
      ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity : 0 < L ^ 2 * J)).mp htδ)
  let u (k : K) := (p * (k : G))⁻¹ * s t * (p * (k : G))
  have hdist (k : K) : u k ∈ S b ∧ (u k)⁻¹ ∈ S b ∧
      dist (e (u k)) (e 1) ≤ L * J * |t| ∧ dist (e (u k)⁻¹) (e 1) ≤ L * J * |t| := by
    have hpK : p * (k : G) ∈ C * (K : Set G) :=
      mem_mul.mpr ⟨p, hP j hj.le hp, k, k.2, rfl⟩
    obtain ⟨hsb, hsJ⟩ := hs₁ t (ht.trans_le (min_le_left _ _))
    obtain ⟨hib, hiJ⟩ := hs₂ t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨huS, huL⟩ := hconjB hpK hsb
    obtain ⟨hiS, hiL⟩ := hconjB hpK hib
    have he : (u k)⁻¹ = (p * (k : G))⁻¹ * (s t)⁻¹ * (p * (k : G)) := by dsimp [u]; group
    rw [← he] at hiS hiL
    have hJ₁ : (J₁ : ℝ) ≤ J := by dsimp [J]; linarith [J₂.coe_nonneg]
    have hJ₂ : (J₂ : ℝ) ≤ J := by dsimp [J]; linarith [J₁.coe_nonneg]
    have huL' : dist (e (u k)) (e 1) ≤ L * J * |t| := by
      rw [mul_assoc]
      exact huL.trans (mul_le_mul_of_nonneg_left
        (hsJ.trans (mul_le_mul_of_nonneg_right hJ₁ (abs_nonneg _))) hLp.le)
    have hiL' : dist (e (u k)⁻¹) (e 1) ≤ L * J * |t| := by
      rw [mul_assoc]
      exact hiL.trans (mul_le_mul_of_nonneg_left
        (hiJ.trans (mul_le_mul_of_nonneg_right hJ₂ (abs_nonneg _))) hLp.le)
    have htb : L * J * |t| ≤ b := by
      have h := mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L * J * |t| by positivity)
      have hstep : L * J * |t| ≤ L ^ 2 * J * |t| := by nlinarith only [h]
      exact hstep.trans (htd.trans (by linarith only [hr, h3b]))
    exact ⟨⟨huS, Metric.mem_closedBall.mpr (huL'.trans htb)⟩,
      ⟨hiS, Metric.mem_closedBall.mpr (hiL'.trans htb)⟩, huL', hiL'⟩
  let q (z : K × G) := φ ((u z.1)⁻¹ * z.2) - φ z.2
  have hqeq (z : K × G) : (z.1 : G)⁻¹ * (p⁻¹ * s t * p) * z.1 = u z.1 := by dsimp [u]; group
  simp only [hqeq]
  change (∫ z, |q z| ∂ν.prod μ) ≤ B * n * |t| ∧ _
  have hshift (k : K) (g : G) (hg : g ∈ S (3 * r)) :
      (u k)⁻¹ * g ∈ e.source ∧ dist (e ((u k)⁻¹ * g)) (e g) ≤ L ^ 2 * J * |t| := by
    obtain ⟨hS, hL'⟩ := hlmulB (hbC (chartBall_mono h3b hg)) (hdist k).2.1
    refine ⟨hS, hL'.trans ?_⟩
    calc
      _ ≤ L * (L * J * |t|) := mul_le_mul_of_nonneg_left (hdist k).2.2.2 hLp.le
      _ = _ := by ring
  -- Both terms of the kernel difference vanish outside the enlarged ball.
  have hqS (z : K × G) (hz : q z ≠ 0) : z.2 ∈ S (3 * r) := by
    by_cases hg : z.2 ∈ S (2 * r)
    · exact chartBall_mono (by linarith only [hr] : 2 * r ≤ 3 * r) hg
    have hu : (u z.1)⁻¹ * z.2 ∈ S (2 * r) := by
      by_contra hh
      exact hz (by simp [q, φ, chartBump_zero_of_not_mem hr hg, chartBump_zero_of_not_mem hr hh])
    obtain ⟨hS, hL'⟩ := hlmulB (hbC (chartBall_mono (by linarith only [hr, h3b] : 2 * r ≤ b) hu)) (hdist z.1).1
    rw [mul_inv_cancel_left] at hS hL'
    have hxd := (dist_triangle (e z.2) (e ((u z.1)⁻¹ * z.2)) (e 1))
    refine ⟨hS, Metric.mem_closedBall.mpr (hxd.trans ?_)⟩
    have hdu := (hdist z.1).2.2.1
    have hdu' : L * dist (e (u z.1)) (e 1) ≤ r := by
      calc
        _ ≤ L * (L * J * |t|) := mul_le_mul_of_nonneg_left hdu hLp.le
        _ = L ^ 2 * J * |t| := by ring
        _ ≤ r := htd
    linarith only [hL', hdu', Metric.mem_closedBall.mp hu.2]
  constructor
  · let T := L ^ 2 * J * |t| / (r * m)
    let Q := (S (3 * r)).indicator (fun _ : G => T)
    have hQi : Integrable Q μ := (integrable_indicator_iff h3c.measurableSet).mpr
      (integrableOn_const h3c.measure_lt_top.ne)
    have hQip : Integrable (fun z : K × G => Q z.2) (ν.prod μ) := hQi.comp_snd ν
    calc
      _ ≤ ∫ z : K × G, Q z.2 ∂ν.prod μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hQip
        apply Eventually.of_forall
        intro z
        change |q z| ≤ Q z.2
        by_cases hz : z.2 ∈ S (3 * r)
        · rw [show Q z.2 = T from indicator_of_mem hz _]
          have hh := hshift z.1 z.2 hz
          dsimp [q, φ, T]
          rw [← sub_div, abs_div, abs_of_pos hm, ← div_div]
          apply div_le_div_of_nonneg_right _ hm.le
          exact (chartBump_profile_bound hr hh.1 hz.1).trans (div_le_div_of_nonneg_right hh.2 hr.le)
        · have he : q z = 0 := by by_contra hh; exact hz (hqS z hh)
          simp [he, Q, hz]
      _ = μ.real (S (3 * r)) * T := by
        rw [integral_prod _ hQip]
        simp only [integral_const, probReal_univ, one_mul, Q, integral_indicator_const _ h3c.measurableSet,
          smul_eq_mul]
      _ ≤ (N * m) * T := by
        apply mul_le_mul_of_nonneg_right _ (by dsimp [T]; positivity)
        refine (hratio r hr (hrle.trans (min_le_left _ _))).trans ?_
        exact mul_le_mul_of_nonneg_left hmμ hN
      _ ≤ (N + 1) * m * T := by gcongr; linarith
      _ = B * n * |t| := by
        dsimp [T, B]
        have hRr : R = r * (n : ℝ) := by simpa [mul_comm] using hnr.symm
        rw [hRr]
        field_simp
  · intro z hz
    have hg := hqS z hz
    have hk : (z.1 : G)⁻¹ ∈ C * (K : Set G) :=
      mem_mul.mpr ⟨1, h1C, _, K.inv_mem z.1.2, one_mul _⟩
    obtain ⟨hHs, hHl⟩ := hconjB hk (chartBall_mono h3b hg)
    rw [inv_inv] at hHs hHl
    let H := (z.1 : G) * z.2 * (z.1 : G)⁻¹
    have hH : H ∈ S (3 * L * r) := ⟨hHs, Metric.mem_closedBall.mpr
      (hHl.trans (by linarith [mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hg.2) hLp.le]))⟩
    have hHb : H ∈ S b := chartBall_mono hsmall hH
    obtain ⟨hPHs, hPHl⟩ := hmulB (hP j hj.le hp) hHb
    refine ⟨⟨hPHs, Metric.mem_closedBall.mpr ?_⟩, hπ H (hbC hHb)⟩
    have hx := dist_triangle (e (p * H)) (e p) (e 1)
    have hpj := Metric.mem_closedBall.mp hp.2
    have hHj := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hH.2) hLp.le
    push_cast
    nlinarith only [hpj, hHj, hPHl, hx]

end ChartBalls

section

variable {G V Z T : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] [MeasurableSpace Z]

private noncomputable def orbitDifferences (π : BoundedRepresentation G V) (s : T → G)
    (p : G) : List T → V →L[ℂ] V
  | [] => 1
  | a :: l => orbitDifferences π s p l * (π (p⁻¹ * s a * p) - 1)

private theorem orbitDifferences_mul (π : BoundedRepresentation G V) (s : T → G)
    (l : List T) (p h : G) :
    orbitDifferences π s p l * π h =
      π h * orbitDifferences π s (p * h) l := by
  induction l with
  | nil => simp [orbitDifferences]
  | cons a l ih =>
    simp only [orbitDifferences, mul_assoc, sub_mul, mul_sub, mul_one, one_mul, ← map_mul]
    have he : (p⁻¹ * s a * p) * h = h * ((p * h)⁻¹ * s a * (p * h)) := by group
    simp only [he, map_mul, ← mul_assoc, ih]

private theorem orbitDifferences_iterate_le (π : BoundedRepresentation G V) (s : T → G)
    (μ : Measure Z) (H : Z → G) (A : V → V) (q : G → T → Z → ℝ)
    (P : ℕ → Set G) (n : ℕ) (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (d : T → ℝ) (hd : ∀ a, 0 ≤ d a)
    (hi : ∀ p a, Integrable (q p a) μ)
    (hw : ∀ p a v, Integrable (fun z => q p a z • π (H z) v) μ)
    (he : ∀ p a v, (π (p⁻¹ * s a * p) - 1) (A v) =
      ∫ z, q p a z • π (H z) v ∂μ)
    (hq : ∀ j < n, ∀ p ∈ P j, ∀ a, ∫ z, |q p a z| ∂μ ≤ B * d a)
    (hs : ∀ j < n, ∀ p ∈ P j, ∀ a z, q p a z ≠ 0 →
      p * H z ∈ P (j + 1) ∧ ‖π (H z)‖ ≤ M)
    (v : V) (l : List T) (j : ℕ) (hj : j + l.length ≤ n) (p : G) (hp : p ∈ P j) :
    ‖orbitDifferences π s p l (A^[l.length] v)‖ ≤
      (M * B) ^ l.length * (l.map d).prod * ‖v‖ := by
  induction l generalizing p j with
  | nil => simp [orbitDifferences]
  | cons a l ih =>
    simp only [List.length_cons] at hj ⊢
    have hj' : j < n := by omega
    let D := orbitDifferences π s p l
    let u := A^[l.length] v
    let F := fun z => q p a z • π (H z) u
    let C := (M * B) ^ l.length * (l.map d).prod * ‖v‖
    have hC : 0 ≤ C := by
      have hprod : 0 ≤ (l.map d).prod := List.prod_nonneg (by
        intro x hx
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
        exact hd b)
      positivity
    rw [orbitDifferences, Function.iterate_succ_apply' A, ContinuousLinearMap.mul_apply,
      he, ← D.integral_comp_comm (hw p a u)]
    -- Moving π (H z) past the remaining differences updates the accumulated product.
    have hle : ‖∫ z, D (F z) ∂μ‖ ≤ ∫ z, |q p a z| * (M * C) ∂μ := by
      apply norm_integral_le_of_norm_le ((hi p a).abs.mul_const _)
      apply Eventually.of_forall
      intro z
      by_cases hz : q p a z = 0
      · simp [F, hz]
      obtain ⟨hp', hnorm⟩ := hs j hj' p hp a z hz
      have hh := DFunLike.congr_fun (orbitDifferences_mul π s l p (H z)) u
      change D (π (H z) u) = π (H z) (orbitDifferences π s (p * H z) l u) at hh
      change ‖D (q p a z • π (H z) u)‖ ≤ _
      have hsmul : D (q p a z • π (H z) u) = q p a z • D (π (H z) u) :=
        map_smul (D.restrictScalars ℝ) _ _
      rw [hsmul, hh, norm_smul, Real.norm_eq_abs]
      gcongr
      calc
        _ ≤ ‖π (H z)‖ * ‖orbitDifferences π s (p * H z) l u‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * C := mul_le_mul hnorm (ih (j + 1) (by omega) _ hp')
          (norm_nonneg _) hM
    refine hle.trans ?_
    rw [integral_mul_const]
    calc
      _ ≤ (B * d a) * (M * C) :=
        mul_le_mul_of_nonneg_right (hq j hj' p hp a) (mul_nonneg hM hC)
      _ = _ := by simp only [C, List.map_cons, List.prod_cons, pow_succ]; ring

end

private theorem iterate_le_of_differences {G V : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : BoundedRepresentation G V) (s : ℝ → G) (h₀ : s 0 = 1)
    (W : Set V) (D : V → V) (hD : MapsTo D W W)
    (hderiv : ∀ v ∈ W, HasDerivAt (fun t => π (s t) v) (D v) 0)
    (δ : ℝ) (hδ : 0 < δ) (B : ℝ) (n : ℕ) (v : V) (hv : v ∈ W)
    (h : ∀ l : List {t : ℝ // |t| < δ}, l.length = n →
      ‖orbitDifferences π (fun t => s t.1) 1 l v‖ ≤ B * (l.map fun t => |t.1|).prod) :
    ‖D^[n] v‖ ≤ B := by
  induction n generalizing v with
  | zero => simpa [orbitDifferences] using h [] rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih (D v) (hD hv)
    intro l hl
    let L := orbitDifferences π (fun t : {t : ℝ // |t| < δ} => s t.1) 1 l
    let f := fun t : ℝ => π (s t) v
    -- Take the derivative of the first difference with the remaining parameters fixed.
    have ht : Tendsto (fun t => ‖L (slope f 0 t)‖) (𝓝[≠] (0 : ℝ)) (𝓝 ‖L (D v)‖) :=
      by simpa only [slope_def_module, sub_zero, f, zero_add, Function.comp_apply] using
        (L.continuous.continuousAt.tendsto.comp (hderiv v hv).tendsto_slope_zero).norm
    apply le_of_tendsto ht
    have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < δ :=
      nhdsWithin_le_nhds (by simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hδ)
    filter_upwards [hsmall, self_mem_nhdsWithin] with t htd htn
    have htn' : t ≠ 0 := htn
    have hh := h (⟨t, htd⟩ :: l) (by simp [hl])
    simp only [orbitDifferences, inv_one, one_mul, mul_one, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, List.map_cons, List.prod_cons] at hh
    change ‖L (π (s t) v - v)‖ ≤ _ at hh
    have hsmul : L (t⁻¹ • (π (s t) v - v)) = t⁻¹ • L (π (s t) v - v) :=
      map_smul (L.restrictScalars ℝ) _ _
    change ‖L (slope f 0 t)‖ ≤ _
    simp only [slope_def_module, sub_zero, f, h₀, map_one, ContinuousLinearMap.one_apply]
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_inv]
    have hp : 0 < |t| := abs_pos.mpr htn'
    rw [inv_mul_eq_div, div_le_iff₀ hp]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh

section Taylor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem analyticAt_of_factorial_deriv_bound {f : ℝ → V} {a C B δ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hC : 0 ≤ C) (hB : 0 < B) (hδ : 0 < δ)
    (hb : ∀ n t, |t - a| ≤ δ → ‖iteratedDeriv n f t‖ ≤ C * B ^ n * (n.factorial : ℝ)) :
    AnalyticAt ℝ f a := by
  let r : NNReal := ⟨min δ (2 * B)⁻¹, le_of_lt (lt_min hδ (by positivity))⟩
  have hr : 0 < (r : ℝ) := lt_min hδ (by positivity)
  have hrδ : (r : ℝ) ≤ δ := min_le_left _ _
  have hrB : (r : ℝ) ≤ (2 * B)⁻¹ := min_le_right _ _
  have hrB' : 2 * B * (r : ℝ) ≤ 1 := by
    calc
      _ ≤ 2 * B * (2 * B)⁻¹ := mul_le_mul_of_nonneg_left hrB (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  let c (n : ℕ) : V := ((n.factorial : ℝ)⁻¹) • iteratedDeriv n f a
  have hc (n : ℕ) : ‖c n‖ ≤ C * B ^ n := by
    have hn : 0 < (n.factorial : ℝ) := by positivity
    rw [show ‖c n‖ = (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f a‖ by
      simp [c, norm_smul, abs_of_pos hn]]
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * (C * B ^ n * (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hb n a (by simp [hδ.le])) (by positivity)
      _ = _ := by field_simp
  let p : FormalMultilinearSeries ℝ ℝ V := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  refine ⟨p, (r : ENNReal), ⟨p.le_radius_of_bound C ?_, by exact_mod_cast hr, ?_⟩⟩
  · intro n
    rw [show ‖p n‖ = ‖c n‖ from ContinuousMultilinearMap.norm_mkPiRing _]
    calc
      _ ≤ C * B ^ n * (r : ℝ) ^ n := by gcongr; exact hc n
      _ = C * (B * (r : ℝ)) ^ n := by rw [mul_pow, mul_assoc]
      _ ≤ C * 1 ^ n := by
        gcongr
        nlinarith
      _ = C := by simp
  intro y hy
  have hys : |y| < (r : ℝ) := by
    simpa [Metric.mem_eball, edist_nndist, Real.nndist_eq, sub_zero] using hy
  have hq : 2 * B * |y| < 1 :=
    (mul_lt_mul_of_pos_left hys (by positivity : 0 < 2 * B)).trans_le hrB'
  have hyδ : |y| ≤ δ := hys.le.trans hrδ
  have happ (n : ℕ) : p n (fun _ => y) = y ^ n • c n := by
    simp [p, ContinuousMultilinearMap.mkPiRing_apply]
  rw [show (fun n => p n (fun _ => y)) = fun n => y ^ n • c n by funext n; exact happ n]
  by_cases hy0 : y = 0
  · subst y
    convert hasSum_single (f := fun n => (0 : ℝ) ^ n • c n) 0
      (fun n hn => by simp [zero_pow hn]) using 1
    simp [c]
  have hsum : Summable fun n => ‖y ^ n • c n‖ := by
    apply ((summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * B * |y|) hq).mul_left C).of_nonneg_of_le
    · intro n
      positivity
    · intro n
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      calc
        _ ≤ |y| ^ n * (C * B ^ n) := by gcongr; exact hc n
        _ = C * (B * |y|) ^ n := by rw [mul_pow]; ring
        _ ≤ C * (2 * B * |y|) ^ n := by gcongr; linarith
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  let x := a + y
  let s := uIcc a x
  have hx : x - a = y := by dsimp [x]; ring
  have hxa : a ≠ x := by intro e; apply hy0; rw [← hx, ← e, sub_self]
  have hWithin (n : ℕ) (t : ℝ) (ht : t ∈ s) :
      iteratedDerivWithin n f s t = iteratedDeriv n f t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxa)
      (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt ht
  have hpoly (n : ℕ) :
      taylorWithinEval f n s a x = ∑ k ∈ Finset.range (n + 1), y ^ k • c k := by
    simp only [taylorWithinEval, taylorWithin, map_sum, PolynomialModule.comp_eval,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, PolynomialModule.eval_single,
      taylorCoeffWithin, hWithin _ _ left_mem_uIcc, hx, c]
  have hrem (n : ℕ) :
      ‖f x - taylorWithinEval f n s a x‖ ≤ C * (2 * B * |y|) ^ (n + 1) := by
    rw [taylor_integral_remainder (x := x) (x₀ := a) (n := n)
      ((hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (n + 1))).contDiffOn)]
    have hn : 0 < (n.factorial : ℝ) := by positivity
    have hbound : ∀ t ∈ uIoc a x,
        ‖((x - t) ^ n / (n.factorial : ℝ)) • iteratedDerivWithin (n + 1) f s t‖ ≤
          |y| ^ n / (n.factorial : ℝ) * (C * B ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
      intro t ht
      have ht' : t ∈ s := uIoc_subset_uIcc ht
      have ht'' : |t - a| ≤ |y| := by
        simpa [hx] using (abs_sub_left_of_mem_uIcc ht')
      have ht''' : |x - t| ≤ |y| := by
        simpa [hx] using (abs_sub_right_of_mem_uIcc ht')
      rw [hWithin _ _ ht', norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hn]
      gcongr
      exact hb _ _ (ht''.trans hyδ)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [hx] at h
    refine h.trans ?_
    have hpow : (n : ℝ) + 1 ≤ 2 ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = (C * (B * |y|) ^ (n + 1)) * ((n : ℝ) + 1) := by
        rw [mul_pow, pow_succ |y|]
        field_simp
        <;> ring
      _ ≤ (C * (B * |y|) ^ (n + 1)) * 2 ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [show 2 * B * |y| = (B * |y|) * 2 by ring, mul_pow]; ring
  have hlim : Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range (n + 1), y ^ k • c k) - f x‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n : ℕ => C * (2 * B * |y|) ^ (n + 1)) (fun _ => norm_nonneg _) _ _
    · intro n
      rw [← hpoly, norm_sub_rev]
      exact hrem n
    · have h := ((summable_geometric_of_lt_one
          (by positivity : 0 ≤ 2 * B * |y|) hq).mul_left C).tendsto_atTop_zero
      exact h.comp (tendsto_add_atTop_nat 1)
  have hlim' : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), y ^ k • c k) atTop (𝓝 (f x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hlim
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hlim'

end Taylor

namespace OMA.Mo301799

variable {G V E : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace E G]

private abbrev orbitDiff (π : BoundedRepresentation G V) (v : V) :=
  MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun g => π g v) (1 : G)

private noncomputable abbrev orbitDeriv (π : BoundedRepresentation G V) (v : V) :=
  mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun g => π g v) (1 : G)

section Orbit

variable [LieGroup (𝓘(ℝ, E)) ∞ G]

private theorem orbit_hasMFDerivAt_left (π : BoundedRepresentation G V) (v : V)
    (hv : orbitDiff (E := E) π v) (g : G) :
    HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun a => π (g * a) v) 1
      (((π g).restrictScalars ℝ).comp (orbitDeriv (E := E) π v)) := by
  have hπ : (fun a => π (g * a) v) = fun a => π g (π a v) := by
    ext a
    simp only [map_mul, ContinuousLinearMap.mul_apply]
  rw [hπ]
  exact (((π g).restrictScalars ℝ).hasMFDerivAt.comp 1 hv.hasMFDerivAt)

private theorem orbit_hasMFDerivAt (π : BoundedRepresentation G V) (v : V)
    (hv : orbitDiff (E := E) π v) (g : G) :
    HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun a => π a v) g
      ((((π g).restrictScalars ℝ).comp (orbitDeriv (E := E) π v)).comp
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g⁻¹ * a) g)) := by
  have hL : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g⁻¹ * a) g :=
    (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have h := orbit_hasMFDerivAt_left π v hv g
  have h' : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun a => π (g * a) v) (g⁻¹ * g)
      (((π g).restrictScalars ℝ).comp (orbitDeriv (E := E) π v)) := (inv_mul_cancel g).symm ▸ h
  have ht := h'.comp g hL.hasMFDerivAt
  have he : (fun a => π (g * a) v) ∘ (fun a => g⁻¹ * a) = fun a => π a v := by
    funext a
    simp only [Function.comp_def, ← mul_assoc, mul_inv_cancel, one_mul]
  rwa [he] at ht

private theorem orbit_curve_deriv (π : BoundedRepresentation G V) (v : V)
    (hv : orbitDiff (E := E) π v) (X : GroupLieAlgebra (𝓘(ℝ, E)) G)
    (γ : ℝ → G) (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) (t : ℝ) :
    HasDerivAt (fun s => π (γ s) v) (π (γ t) (orbitDeriv (E := E) π v X)) t := by
  let g := γ t
  have hi : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g⁻¹ * a) g
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g * a) 1 X) = X := by
    have hs : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g * a) 1 :=
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have hs' : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g⁻¹ * a) ((fun a => g * a) 1) :=
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have heq : ((fun a => g⁻¹ * a) ∘ fun a => g * a) = id := by
      ext a
      simp
    have hb := mfderiv_comp (I' := 𝓘(ℝ, E)) 1 hs' hs
    rw [heq, mfderiv_id] at hb
    have := DFunLike.congr_fun hb X
    change X = (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g⁻¹ * a) (g * 1))
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g * a) 1 X) at this
    rw [mul_one] at this
    exact this.symm
  have hc := ((orbit_hasMFDerivAt π v hv g).comp t (hγ t)).hasFDerivAt
  let A : ℝ →L[ℝ] V :=
    ((((π g).restrictScalars ℝ).comp (orbitDeriv (E := E) π v)).comp
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g⁻¹ * a) g)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X g))
  have hc' : HasFDerivAt (fun s => π (γ s) v) A t := hc
  have hA : A 1 = π g (orbitDeriv (E := E) π v X) := by
    change (π g) (orbitDeriv (E := E) π v
      ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g⁻¹ * a) g)
        ((1 : ℝ →L[ℝ] ℝ) 1 • mulInvariantVectorField X g))) = _
    rw [ContinuousLinearMap.one_apply, one_smul]
    exact congrArg (fun Y => π g (orbitDeriv (E := E) π v Y)) hi
  exact hA ▸ hc'.hasDerivAt


private theorem orbit_deriv_mem_closed (π : BoundedRepresentation G V)
    (W : Submodule ℂ V) (hW : IsClosed (W : Set V)) (v : V)
    (hv : orbitDiff (E := E) π v)
    (h : ∀ g, π g v ∈ W) (X : GroupLieAlgebra (𝓘(ℝ, E)) G) :
    orbitDeriv (E := E) π v X ∈ W := by
  letI : IsClosed (W : Set V) := hW
  let q : V →L[ℝ] V ⧸ W := W.mkQL.restrictScalars ℝ
  have hd := q.hasMFDerivAt.comp (1 : G) hv.hasMFDerivAt
  have hz : q ∘ (fun g => π g v) = 0 := by
    funext g
    change W.mkQ (π g v) = 0
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h g
  rw [hz] at hd
  have he := DFunLike.congr_fun hd.mfderiv X
  have he' : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, V ⧸ W)) (0 : G → V ⧸ W) (1 : G) = 0 := by
    exact (hasMFDerivAt_const (c := (0 : V ⧸ W)) (x := (1 : G))).mfderiv
  rw [he'] at he
  have hm : W.mkQ (orbitDeriv (E := E) π v X) = 0 := he.symm
  exact Submodule.Quotient.mk_eq_zero W |>.mp hm

private theorem analytic_curve_mem_closed [CompleteSpace V] (π : BoundedRepresentation G V)
    (U : Submodule ℂ V) (hU : ∀ v ∈ U, orbitDiff (E := E) π v ∧
      ∀ X, orbitDeriv (E := E) π v X ∈ U)
    (X : GroupLieAlgebra (𝓘(ℝ, E)) G) (γ : ℝ → G) (hγ0 : γ 0 = 1)
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField X))
    (ha : ∀ v ∈ U, AnalyticOnNhd ℝ (fun t => π (γ t) v) univ) :
    ∀ v ∈ U, ∀ t, π (γ t) v ∈ U.topologicalClosure := by
  let W := U.topologicalClosure
  letI : IsClosed (W : Set V) := Submodule.isClosed_topologicalClosure _
  let q : V →L[ℝ] V ⧸ W := W.mkQL.restrictScalars ℝ
  let F : U → ℝ → V ⧸ W := fun v t => q (π (γ t) v)
  let D : U → U := fun v => ⟨orbitDeriv (E := E) π v X, (hU v v.2).2 X⟩
  have hf (v : U) : deriv (F v) = F (D v) := by
    funext t
    exact (q.hasFDerivAt.comp_hasDerivAt t
      (orbit_curve_deriv π v (hU v v.2).1 X γ hγ t)).deriv
  have hz : ∀ (n : ℕ) (v : U), iteratedDeriv n (F v) 0 = 0 := by
    intro n
    induction n with
    | zero =>
      intro v
      change q (π (γ 0) v) = 0
      rw [hγ0, map_one, ContinuousLinearMap.one_apply]
      change W.mkQ (v : V) = 0
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using
        Submodule.le_topologicalClosure U v.2
    | succ n ih =>
      intro v
      rw [iteratedDeriv_succ', hf]
      exact ih (D v)
  intro v hv t
  let u : U := ⟨v, hv⟩
  have ha' : AnalyticOnNhd ℝ (F u) univ := by
    intro t ht
    exact (q.analyticAt _).comp (ha v hv t ht)
  have hh : analyticOrderAt (F u) 0 = ⊤ := by
    apply top_unique
    refine ENat.forall_natCast_le_iff_le.mp ?_
    exact fun n _ =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha' 0 (mem_univ 0))).mpr
        fun i _ => hz i u
  have hz' := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (0 : ℝ) (fun z => ha' z (mem_univ z))).mp hh
  have hm : W.mkQ (π (γ t) v) = 0 := congrFun hz' t
  exact Submodule.Quotient.mk_eq_zero W |>.mp hm

end Orbit

private theorem kfinite_mem_iff {H : Type*} [Group H] {ρ : Representation ℂ H V} {v : V} :
    v ∈ kFinite ρ ↔ ∃ S : Subrepresentation ρ, Module.Finite ℂ S.toSubmodule ∧ v ∈ S := by
  let S : {S : Subrepresentation ρ // Module.Finite ℂ S.toSubmodule} → Submodule ℂ V :=
    fun s => s.1.toSubmodule
  haveI : Nonempty {S : Subrepresentation ρ // Module.Finite ℂ S.toSubmodule} :=
    ⟨⟨⊥, by change Module.Finite ℂ (⊥ : Submodule ℂ V); infer_instance⟩⟩
  have hs : Directed (· ≤ ·) S := by
    intro A B
    letI := A.2
    letI := B.2
    let C : {S : Subrepresentation ρ // Module.Finite ℂ S.toSubmodule} :=
      ⟨A.1 ⊔ B.1, by rw [Subrepresentation.toSubmodule_sup]; infer_instance⟩
    exact ⟨C, le_sup_left, le_sup_right⟩
  have hh : kFinite ρ = ⨆ s, S s := by
    apply le_antisymm
    · exact iSup₂_le fun U hU => le_iSup S ⟨U, hU⟩
    · exact iSup_le fun U => le_iSup₂_of_le U.1 U.2 le_rfl
  rw [hh, Submodule.mem_iSup_of_directed S hs]
  exact ⟨fun ⟨⟨W, hW⟩, hv⟩ => ⟨W, hW, hv⟩, fun ⟨W, hW, hv⟩ => ⟨⟨W, hW⟩, hv⟩⟩

private def kfiniteSubrep {H : Type*} [Group H] (ρ : Representation ℂ H V) :
    Subrepresentation ρ where
  toSubmodule := kFinite ρ
  apply_mem_toSubmodule g v hv := by
    obtain ⟨S, hS, hv⟩ := kfinite_mem_iff.mp hv
    exact kfinite_mem_iff.mpr ⟨S, hS, S.apply_mem_toSubmodule g hv⟩

section CompactAverage

open MeasureTheory

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [CompleteSpace V] [NormedAddCommGroup M] [NormedSpace ℂ M]

private theorem uniform_bound (π : BoundedRepresentation H V)
    (hc : ∀ v : V, Continuous (fun g => π g v)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖π k‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := π) fun v => by
    have hb := (isCompact_range (hc v).norm).bddAbove
    exact ⟨_, fun k => hb.choose_spec (Set.mem_range_self k)⟩
  exact ⟨max C 0, le_max_right .., fun k => (hC k).trans (le_max_left ..)⟩

private noncomputable def rank_one_average (μ : Measure H) [IsProbabilityMeasure μ]
    (π : BoundedRepresentation H V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (f : H → ℂ) (hf : Continuous f) : V →L[ℂ] V := by
  let F := fun v : V => fun k : H => f k • π k v
  have hF (v : V) : Integrable (F v) μ :=
    (hf.smul (hc v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : V →ₗ[ℂ] V :=
    { toFun := fun v => ∫ k, F v k ∂μ
      map_add' := fun v w => by
        rw [← integral_add (hF v) (hF w)]
        apply integral_congr_ae
        exact Eventually.of_forall fun k => by simp [F, smul_add]
      map_smul' := fun c v => by
        change (∫ k, F (c • v) k ∂μ) = c • ∫ k, F v k ∂μ
        rw [← integral_smul]
        apply integral_congr_ae
        exact Eventually.of_forall fun k => by simp [F, smul_comm c] }
  have hbound := uniform_bound π hc
  let C := hbound.choose
  have hC := hbound.choose_spec.2
  have hfb := (isCompact_range hf.norm).bddAbove
  let B := max hfb.choose 0
  have hB k : ‖f k‖ ≤ B := (hfb.choose_spec (Set.mem_range_self k)).trans (le_max_left ..)
  exact A.mkContinuous (B * C) fun v => by
    change ‖∫ k, F v k ∂μ‖ ≤ B * C * ‖v‖
    have hle := norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall fun k => show ‖F v k‖ ≤ B * C * ‖v‖ by
        rw [norm_smul, mul_assoc]
        apply mul_le_mul (hB k) _ (norm_nonneg _) (le_max_right ..)
        exact (ContinuousLinearMap.le_opNorm (π k) v).trans
          (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)))
    simpa using hle

private noncomputable def rank_one_intertwiner (μ : Measure H) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (π : BoundedRepresentation H V)
    (hc : ∀ v : V, Continuous (fun g => π g v)) (τ : Representation ℂ H M)
    (ht : ∀ v : M, Continuous (fun k => τ k v)) (φ : M →L[ℂ] ℂ) (v : V) :
    Representation.IntertwiningMap τ (underlyingRepresentation π) where
  toLinearMap :=
    { toFun := fun x => ∫ k, φ (τ k⁻¹ x) • π k v ∂μ
      map_add' := fun x y => by
        have hi (z : M) : Integrable (fun k => φ (τ k⁻¹ z) • π k v) μ :=
          Continuous.integrable_of_hasCompactSupport
            ((φ.continuous.comp ((ht z).comp continuous_inv)).smul (hc v))
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_add (hi x) (hi y)]
        apply integral_congr_ae
        exact Eventually.of_forall fun k => by simp [add_smul]
      map_smul' := fun c x => by
        change (∫ k, φ (τ k⁻¹ (c • x)) • π k v ∂μ) =
          c • ∫ k, φ (τ k⁻¹ x) • π k v ∂μ
        simp only [map_smul, smul_assoc, integral_smul] }
  isIntertwining' := by
    intro g
    ext x
    change (∫ k, φ (τ k⁻¹ (τ g x)) • π k v ∂μ) =
      π g (∫ k, φ (τ k⁻¹ x) • π k v ∂μ)
    have hi : Integrable (fun k => φ (τ k⁻¹ x) • π k v) μ :=
      Continuous.integrable_of_hasCompactSupport
        ((φ.continuous.comp ((ht x).comp continuous_inv)).smul (hc v))
        (HasCompactSupport.of_compactSpace _)
    rw [← (π g).integral_comp_comm hi]
    rw [← integral_mul_left_eq_self (μ := μ) (fun k => φ (τ k⁻¹ (τ g x)) • π k v) g]
    apply integral_congr_ae
    exact Eventually.of_forall fun k => by
      simp only [map_mul, map_smul, ContinuousLinearMap.mul_apply, mul_inv_rev,
        Module.End.mul_apply]
      have h := congrArg (fun a : H => τ a x) (inv_mul_cancel g)
      simpa using congrArg (fun z => φ (τ k⁻¹ z) • π g (π k v)) h

private theorem intertwiner_mem_isotypic (π : BoundedRepresentation H V)
    (τ : Subrepresentation (underlyingRepresentation π)) [τ.toRepresentation.IsIrreducible]
    (f : Representation.IntertwiningMap τ.toRepresentation (underlyingRepresentation π))
    (x : τ.toSubmodule) : f x ∈ isotypic (underlyingRepresentation π) τ := by
  rcases Representation.IsIrreducible.injective_or_eq_zero f with hi | rfl
  · let R := f.range
    let e : τ.toSubmodule ≃ₗ[ℂ] R.toSubmodule := LinearEquiv.ofInjective f.toLinearMap hi
    have he : ∀ g, e.toLinearMap ∘ₗ τ.toRepresentation g = R.toRepresentation g ∘ₗ e.toLinearMap := by
      intro g
      ext y
      exact Representation.IntertwiningMap.isIntertwining _ _ f g y
    exact (le_iSup₂_of_le R ⟨Representation.Equiv.mk e he⟩ le_rfl : R.toSubmodule ≤ _)
      ⟨x, rfl⟩
  · exact Submodule.zero_mem _


private theorem average_preserves_finite (μ : Measure H) [IsProbabilityMeasure μ]
    (π : BoundedRepresentation H V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (f : H → ℂ) (hf : Continuous f) (U : Subrepresentation (underlyingRepresentation π))
    (hU : U.toSubmodule ≤ kFinite (underlyingRepresentation π)) (v : V) (hv : v ∈ U) :
    rank_one_average μ π hc f hf v ∈ U := by
  obtain ⟨S, hS, hs⟩ := kfinite_mem_iff.mp (hU hv)
  let D := S ⊓ U
  letI := hS
  letI : Module.Finite ℂ D.toSubmodule := Module.Finite.of_injective
    (Submodule.inclusion (show D.toSubmodule ≤ S.toSubmodule from inf_le_left))
    (Submodule.inclusion_injective _)
  have hclosed : IsClosed (D.toSubmodule : Set V) := D.toSubmodule.closed_of_finiteDimensional
  letI : IsClosed (D.toSubmodule : Set V) := hclosed
  let q := D.toSubmodule.mkQL
  have hI : Integrable (fun k => f k • π k v) μ :=
    (hf.smul (hc v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : q (∫ k, f k • π k v ∂μ) = 0 := by
    rw [← q.integral_comp_comm hI]
    apply integral_eq_const
    apply Eventually.of_forall
    intro k
    exact (Submodule.Quotient.mk_eq_zero D.toSubmodule).mpr
      (D.toSubmodule.smul_mem _ (D.apply_mem_toSubmodule k ⟨hs, hv⟩))
  have hd : (∫ k, f k • π k v ∂μ) ∈ D.toSubmodule :=
    (Submodule.Quotient.mk_eq_zero D.toSubmodule).mp hz
  exact hd.2

private theorem dense_subrep_contains_irreducible (μ : Measure H) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (π : BoundedRepresentation H V)
    (hc : ∀ v : V, Continuous (fun g => π g v))
    (ha : Admissible (underlyingRepresentation π))
    (U : Subrepresentation (underlyingRepresentation π))
    (hU : U.toSubmodule ≤ kFinite (underlyingRepresentation π)) (hd : Dense (U : Set V))
    (τ : Subrepresentation (underlyingRepresentation π))
    [hτ : Module.Finite ℂ τ.toSubmodule] [τ.toRepresentation.IsIrreducible] :
    τ.toSubmodule ≤ U.toSubmodule := by
  let ρ := underlyingRepresentation π
  let b := Module.finBasis ℂ τ.toSubmodule
  let I := isotypic ρ τ
  letI : Module.Finite ℂ I := ha τ hτ inferInstance
  let J : Submodule ℂ V := U.toSubmodule ⊓ I
  letI : Module.Finite ℂ J := Module.Finite.of_injective
    (Submodule.inclusion (show J ≤ I from inf_le_right)) (Submodule.inclusion_injective _)
  have hJ : IsClosed (J : Set V) := J.closed_of_finiteDimensional
  have ht (x : τ.toSubmodule) : Continuous (fun k => τ.toRepresentation k x) :=
    (hc x).subtype_mk _
  intro x hx
  let x' : τ.toSubmodule := ⟨x, hx⟩
  let φ := fun i => (b.coord i).toContinuousLinearMap
  let f := fun i k => φ i (τ.toRepresentation k⁻¹ x')
  have hf (i : Fin (Module.finrank ℂ τ.toSubmodule)) : Continuous (f i) :=
    (φ i).continuous.comp ((ht x').comp continuous_inv)
  let P := fun i => rank_one_average μ π hc (f i) (hf i)
  have hP (i : Fin (Module.finrank ℂ τ.toSubmodule)) (v : V) : P i v ∈ I :=
    intertwiner_mem_isotypic π τ (rank_one_intertwiner μ π hc τ.toRepresentation ht (φ i) v) x'
  have hPJ (i : Fin (Module.finrank ℂ τ.toSubmodule)) (v : V) : P i v ∈ J := by
    have hpre : IsClosed ((P i) ⁻¹' (J : Set V)) := hJ.preimage (P i).continuous
    have hs : (U : Set V) ⊆ (P i) ⁻¹' (J : Set V) := by
      intro u hu
      change P i u ∈ U.toSubmodule ⊓ I
      exact ⟨average_preserves_finite μ π hc (f i) (hf i) U hU u hu, hP i u⟩
    exact closure_minimal hs hpre (hd v)
  have he : (∑ i, P i (b i : τ.toSubmodule)) = x := by
    change (∑ i, ∫ k, f i k • π k (b i : τ.toSubmodule) ∂μ) = x
    rw [← integral_finsetSum]
    · apply integral_eq_const
      apply Eventually.of_forall
      intro k
      change (∑ i, b.coord i (τ.toRepresentation k⁻¹ x') • π k (b i : τ.toSubmodule)) = x
      let T := (π k).toLinearMap.comp τ.toSubmodule.subtype
      calc
        _ = T (∑ i, (b.repr (τ.toRepresentation k⁻¹ x')) i • b i) := by
          simp only [map_sum, map_smul]
          rfl
        _ = T (τ.toRepresentation k⁻¹ x') := congrArg T (b.sum_repr _)
        _ = x := by
          change π k (π k⁻¹ x) = x
          simp [← ContinuousLinearMap.mul_apply, ← map_mul]
    · intro i _
      exact ((hf i).smul (hc (b i : τ.toSubmodule))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hmem : (∑ i, P i (b i : τ.toSubmodule)) ∈ J := J.sum_mem fun i _ => hPJ i _
  rw [he] at hmem
  exact hmem.1

private def compactRestrict (π : BoundedRepresentation H M)
    (U : Subrepresentation (underlyingRepresentation π)) : BoundedRepresentation H U.toSubmodule where
  toFun g := (π g).restrict (U.apply_mem_toSubmodule g)
  map_one' := by ext v; simp
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change π (g * h) v = π g (π h v)
    exact congrArg (fun T : M →L[ℂ] M => T v) (map_mul π g h)

private theorem compact_projection (μ : Measure H) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Module.Finite ℂ M]
    (π : BoundedRepresentation H M) (hc : ∀ v : M, Continuous (fun g => π g v))
    (U : Subrepresentation (underlyingRepresentation π)) :
    ∃ P : Representation.IntertwiningMap (underlyingRepresentation π) U.toRepresentation,
      ∀ x : U.toSubmodule, P x = x := by
  let ρ := underlyingRepresentation π
  letI : CompleteSpace U.toSubmodule := FiniteDimensional.complete ℂ U.toSubmodule
  let πU := compactRestrict π U
  have hU (v : U.toSubmodule) : Continuous (fun g => πU g v) := (hc v).subtype_mk _
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U.toSubmodule
  let p := U.toSubmodule.projectionOnto W hW
  let b := Module.finBasis ℂ M
  let P := ∑ i, rank_one_intertwiner μ πU hU ρ hc (b.coord i).toContinuousLinearMap (p (b i))
  have hp (x : U.toSubmodule) : p x = x := Submodule.projectionOnto_apply_left _ x
  refine ⟨P, fun x => ?_⟩
  change P (x : M) = x
  simp only [P, Representation.IntertwiningMap.sum_apply]
  change (∑ i, ∫ k, (b.coord i) (ρ k⁻¹ x) • πU k (p (b i)) ∂μ) = x
  rw [← integral_finsetSum]
  · apply integral_eq_const
    apply Eventually.of_forall
    intro k
    let T := (πU k).toLinearMap.comp p
    calc
      _ = T (∑ i, b.repr (ρ k⁻¹ x) i • b i) := by
        simp only [map_sum, map_smul]
        rfl
      _ = T (ρ k⁻¹ x) := congrArg T (b.sum_repr _)
      _ = x := by
        change πU k (p ((πU k⁻¹ x : U.toSubmodule) : M)) = x
        rw [hp]
        simp [← ContinuousLinearMap.mul_apply, ← map_mul]
  · intro i _
    exact (((b.coord i).toContinuousLinearMap.continuous.comp ((hc x).comp continuous_inv)).smul
      (hU (p (b i)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem compact_complement (μ : Measure H) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Module.Finite ℂ M]
    (π : BoundedRepresentation H M) (hc : ∀ v : M, Continuous (fun g => π g v))
    (U : Subrepresentation (underlyingRepresentation π)) :
    ∃ W : Subrepresentation (underlyingRepresentation π), IsCompl U W := by
  obtain ⟨P, hP⟩ := compact_projection μ π hc U
  have h := LinearMap.isCompl_of_proj (f := P.toLinearMap) hP
  refine ⟨P.ker, ?_⟩
  exact ⟨disjoint_iff.mpr (Subrepresentation.toSubmodule_injective h.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective h.sup_eq_top)⟩

private def liftSubrep {ρ : Representation ℂ H V} (S : Subrepresentation ρ)
    (T : Subrepresentation S.toRepresentation) : Subrepresentation ρ :=
  ⟨T.toSubmodule.map S.toSubmodule.subtype, by
    intro g x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨_, T.apply_mem_toSubmodule g hy, rfl⟩⟩

private theorem liftSubrep_le {ρ : Representation ℂ H V} (S : Subrepresentation ρ)
    (T : Subrepresentation S.toRepresentation) : liftSubrep S T ≤ S := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  exact y.2

private theorem liftSubrep_ne_bot {ρ : Representation ℂ H V} (S : Subrepresentation ρ)
    {T : Subrepresentation S.toRepresentation} (hT : T ≠ ⊥) : liftSubrep S T ≠ ⊥ := by
  intro h
  apply hT
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective S.toSubmodule.subtype_injective
  change (liftSubrep S T).toSubmodule = (⊥ : Submodule ℂ S.toSubmodule).map _
  rw [h, Submodule.map_bot]
  rfl

private theorem liftSubrep_ne_parent {ρ : Representation ℂ H V} (S : Subrepresentation ρ)
    {T : Subrepresentation S.toRepresentation} (hT : T ≠ ⊤) : liftSubrep S T ≠ S := by
  intro h
  apply hT
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective S.toSubmodule.subtype_injective
  change (liftSubrep S T).toSubmodule = (⊤ : Submodule ℂ S.toSubmodule).map _
  rw [h, Submodule.map_top, Submodule.range_subtype]

private theorem finite_subrep_contains_irreducible {ρ : Representation ℂ H V}
    (S : Subrepresentation ρ) [Module.Finite ℂ S.toSubmodule] (hS : S ≠ ⊥) :
    ∃ T : Subrepresentation ρ, T ≤ S ∧ T ≠ ⊥ ∧ Module.Finite ℂ T.toSubmodule ∧
      T.toRepresentation.IsIrreducible := by
  classical
  let p (n : ℕ) := ∃ T : Subrepresentation ρ, T ≤ S ∧ T ≠ ⊥ ∧ Module.finrank ℂ T.toSubmodule = n
  have hex : ∃ n, p n := ⟨_, S, le_rfl, hS, rfl⟩
  obtain ⟨T, hTS, hT, hn⟩ := Nat.find_spec hex
  letI : Module.Finite ℂ T.toSubmodule :=
    Module.Finite.of_injective (Submodule.inclusion hTS) (Submodule.inclusion_injective _)
  haveI : Nontrivial (Subrepresentation T.toRepresentation) := by
    apply nontrivial_of_ne (⊥ : Subrepresentation T.toRepresentation) ⊤
    intro h
    apply hT
    apply Subrepresentation.toSubmodule_injective
    have hh := congrArg (fun R : Subrepresentation T.toRepresentation =>
      (liftSubrep T R).toSubmodule) h
    change (⊥ : Submodule ℂ T.toSubmodule).map T.toSubmodule.subtype =
      (⊤ : Submodule ℂ T.toSubmodule).map T.toSubmodule.subtype at hh
    rw [Submodule.map_bot, Submodule.map_top, Submodule.range_subtype] at hh
    exact hh.symm
  refine ⟨T, hTS, hT, inferInstance, IsSimpleOrder.of_forall_eq_top fun R hR => ?_⟩
  by_contra ht
  have hlt : (liftSubrep T R).toSubmodule < T.toSubmodule := lt_of_le_of_ne
    (liftSubrep_le T R) fun h => liftSubrep_ne_parent T ht (Subrepresentation.toSubmodule_injective h)
  have hmin := Nat.find_min' hex (m := Module.finrank ℂ (liftSubrep T R).toSubmodule)
    ⟨liftSubrep T R, (liftSubrep_le T R).trans hTS, liftSubrep_ne_bot T hR, rfl⟩
  exact (not_lt_of_ge hmin) (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt)

private theorem kfinite_le_of_irreducibles_le (μ : Measure H) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (π : BoundedRepresentation H V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (U : Subrepresentation (underlyingRepresentation π))
    (hU : ∀ (T : Subrepresentation (underlyingRepresentation π))
      [Module.Finite ℂ T.toSubmodule] [T.toRepresentation.IsIrreducible], T ≤ U) :
    kFinite (underlyingRepresentation π) ≤ U.toSubmodule := by
  intro v hv
  obtain ⟨S, hS, hv⟩ := kfinite_mem_iff.mp hv
  letI := hS
  let πS := compactRestrict π S
  have hcS (x : S.toSubmodule) : Continuous (fun g => πS g x) := (hc x).subtype_mk _
  let R : Subrepresentation (underlyingRepresentation πS) :=
    ⟨U.toSubmodule.comap S.toSubmodule.subtype,
      fun g x hx => U.apply_mem_toSubmodule g hx⟩
  obtain ⟨C, hC⟩ := compact_complement μ πS hcS R
  suffices h : C = ⊥ by
    have ht : R = ⊤ := by simpa [h] using hC.sup_eq_top
    have hv' : (⟨v, hv⟩ : S.toSubmodule) ∈ R := by rw [ht]; trivial
    exact hv'
  by_contra hC'
  let W := liftSubrep S C
  letI : Module.Finite ℂ W.toSubmodule := Module.Finite.of_injective
    (Submodule.inclusion (liftSubrep_le S C)) (Submodule.inclusion_injective _)
  obtain ⟨T, hTW, hTbot, hT, hirr⟩ := finite_subrep_contains_irreducible W (liftSubrep_ne_bot S hC')
  letI := hT
  letI := hirr
  have hTU := hU T
  have hb : T ≤ ⊥ := by
    intro x hx
    have hw : x ∈ W := hTW hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
    have hr : y ∈ R := hTU hx
    have hy0 : y = 0 := by
      have hmem : y ∈ R ⊓ C := ⟨hr, hy⟩
      rw [hC.inf_eq_bot] at hmem
      change y ∈ (⊥ : Submodule ℂ S.toSubmodule) at hmem
      simpa using hmem
    change (y : V) ∈ (⊥ : Submodule ℂ V)
    simp [hy0]
  exact hTbot (le_bot_iff.mp hb)


private theorem isotypic_preserved (π : BoundedRepresentation H V)
    (T : Subrepresentation (underlyingRepresentation π)) [T.toRepresentation.IsIrreducible]
    (A : Representation.IntertwiningMap (underlyingRepresentation π) (underlyingRepresentation π)) :
    isotypic (underlyingRepresentation π) T ≤
      (isotypic (underlyingRepresentation π) T).comap A.toLinearMap := by
  refine iSup₂_le fun S hS y hy => ?_
  let e := hS.some
  let i : Representation.IntertwiningMap S.toRepresentation (underlyingRepresentation π) :=
    { toLinearMap := S.toSubmodule.subtype
      isIntertwining' := fun k => by ext x; rfl }
  let F := A.comp (i.comp e.toIntertwiningMap)
  have he : F (e.symm ⟨y, hy⟩) = A y := by
    change A ((e (e.symm ⟨y, hy⟩) : S.toSubmodule) : V) = A y
    rw [e.apply_symm_apply]
  change A y ∈ isotypic (underlyingRepresentation π) T
  rw [← he]
  exact intertwiner_mem_isotypic π T F _

private theorem kfinite_mem_preserved_finite (μ : Measure H) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (π : BoundedRepresentation H V)
    (hc : ∀ v : V, Continuous (fun g => π g v)) (ha : Admissible (underlyingRepresentation π))
    (v : V) (hv : v ∈ kFinite (underlyingRepresentation π)) :
    ∃ S : Subrepresentation (underlyingRepresentation π),
      Module.Finite ℂ S.toSubmodule ∧ v ∈ S ∧
      ∀ (A : Representation.IntertwiningMap (underlyingRepresentation π)
        (underlyingRepresentation π)), S.toSubmodule ≤ S.toSubmodule.comap A.toLinearMap := by
  let ρ := underlyingRepresentation π
  let P (S : Subrepresentation ρ) := Module.Finite ℂ S.toSubmodule ∧
    ∀ (A : Representation.IntertwiningMap ρ ρ), S.toSubmodule ≤ S.toSubmodule.comap A.toLinearMap
  have hPbot : P ⊥ := by
    constructor
    · change Module.Finite ℂ (⊥ : Submodule ℂ V)
      infer_instance
    · intro A
      exact bot_le
  have hPs {S T : Subrepresentation ρ} (hS : P S) (hT : P T) : P (S ⊔ T) := by
    haveI := hS.1
    haveI := hT.1
    constructor
    · rw [Subrepresentation.toSubmodule_sup]
      infer_instance
    · intro A
      rw [Subrepresentation.toSubmodule_sup]
      refine sup_le ?_ ?_
      · exact (hS.2 A).trans (Submodule.comap_mono le_sup_left)
      · exact (hT.2 A).trans (Submodule.comap_mono le_sup_right)
  let W (S : {S : Subrepresentation ρ // P S}) := S.1.toSubmodule
  have hW : Directed (· ≤ ·) W := fun S T => ⟨⟨S.1 ⊔ T.1, hPs S.2 T.2⟩, le_sup_left, le_sup_right⟩
  haveI : Nonempty {S : Subrepresentation ρ // P S} := ⟨⟨⊥, hPbot⟩⟩
  let U : Subrepresentation ρ := ⟨⨆ S, W S, fun k x hx => by
    obtain ⟨S, hS⟩ := (Submodule.mem_iSup_of_directed W hW).mp hx
    exact le_iSup W S (S.1.apply_mem_toSubmodule k hS)⟩
  have hTle (T : Subrepresentation ρ) [Module.Finite ℂ T.toSubmodule]
      [T.toRepresentation.IsIrreducible] : T ≤ U := by
    let I : Subrepresentation ρ := ⟨isotypic ρ T, fun k => by
      change isotypic ρ T ≤ (isotypic ρ T).comap (ρ k)
      refine iSup₂_le fun R hR => ?_
      exact fun w hw => (le_iSup₂_of_le R hR le_rfl : R.toSubmodule ≤ _) (R.apply_mem_toSubmodule k hw)⟩
    have hI : P I := ⟨ha T inferInstance inferInstance, isotypic_preserved π T⟩
    exact (le_iSup₂_of_le T ⟨Representation.Equiv.refl _⟩ le_rfl : T.toSubmodule ≤ I.toSubmodule).trans
      (le_iSup W ⟨I, hI⟩)
  have hvU := kfinite_le_of_irreducibles_le μ π hc U hTle hv
  obtain ⟨S, hvS⟩ := (Submodule.mem_iSup_of_directed W hW).mp hvU
  exact ⟨S.1, S.2.1, hvS, S.2.2⟩

private theorem saturation (μ : Measure H) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (π : BoundedRepresentation H V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (ha : Admissible (underlyingRepresentation π)) (U : Subrepresentation (underlyingRepresentation π))
    (hU : U.toSubmodule ≤ kFinite (underlyingRepresentation π)) (hd : Dense (U : Set V)) :
    U.toSubmodule = kFinite (underlyingRepresentation π) := by
  exact le_antisymm hU (kfinite_le_of_irreducibles_le μ π hc U
    (fun T _ _ x hx => dense_subrep_contains_irreducible μ π hc ha U hU hd T hx))

end CompactAverage

section Hilbert

open MeasureTheory

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

variable [T2Space H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

private theorem hilbert_kfinite_dense (μ : Measure H) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsOpenPosMeasure μ] (ρ : Representation ℂ H M)
    (hc : ∀ x : M, Continuous fun g => ρ g x)
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) :
    Dense (kFinite ρ : Set M) := by
  let W := kFinite ρ
  have hW : ∀ g : H, ∀ y ∈ W, ρ g y ∈ W := by
    intro g y hy
    obtain ⟨S, hS, hy⟩ := kfinite_mem_iff.mp hy
    exact kfinite_mem_iff.mpr ⟨S, hS, S.apply_mem_toSubmodule g hy⟩
  have hinv (g : H) (y : M) : ρ g (ρ g⁻¹ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have horth : Wᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    by_contra hxn
    have hxg (g : H) : ρ g x ∈ Wᗮ := by
      apply (W.mem_orthogonal _).mpr
      intro y hy
      rw [← hinv g y, hu]
      exact (W.mem_orthogonal _).mp hx _ (hW g⁻¹ y hy)
    let R : H → M →L[ℂ] M := fun g => InnerProductSpace.rankOne ℂ (ρ g x) (ρ g x)
    let A : M →L[ℂ] M := ∫ g, R g ∂μ
    have hR : Continuous R := by
      change Continuous fun g => ContinuousLinearMap.smulRightL ℂ M M (innerSL ℂ (ρ g x)) (ρ g x)
      exact ((ContinuousLinearMap.smulRightL ℂ M M).continuous.comp
        ((innerSL ℂ).continuous.comp (hc x))).clm_apply (hc x)
    have hRi : Integrable R μ := hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hRA (y : M) : A y = ∫ g, R g y ∂μ := by
      exact ContinuousLinearMap.integral_apply hRi y
    have hAc : IsCompactOperator A := by
      let U := (compactOperator (RingHom.id ℂ) M M).restrictScalars ℝ
      exact U.convex.integral_mem isClosed_setOfPred_isCompactOperator
        (Eventually.of_forall fun g => by
          change IsCompactOperator (InnerProductSpace.rankOne ℂ (ρ g x) (ρ g x))
          rw [InnerProductSpace.rankOne_def']
          exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (ρ g x))).clm_comp
            (ContinuousLinearMap.toSpanSingleton ℂ (ρ g x))) hRi
    have hAs : A.IsSymmetric := by
      apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      let U := selfAdjoint.submodule ℝ (M →L[ℂ] M)
      exact U.convex.integral_mem (isClosed_eq continuous_star continuous_id)
        (Eventually.of_forall fun g => by
          change (R g).adjoint = R g
          simp [R]) hRi
    let C (g : H) : M →L[ℂ] M := (ρ g).mkContinuous 1 fun y => by
      rw [one_mul, norm_eq_sqrt_re_inner (𝕜 := ℂ) (ρ g y), hu,
        ← norm_eq_sqrt_re_inner (𝕜 := ℂ) y]
    have hcov (g h : H) (y : M) : R (g * h) (ρ g y) = ρ g (R h y) := by
      simp only [R, map_mul, Module.End.mul_apply, InnerProductSpace.rankOne_apply, hu, map_smul]
    have hcomm (g : H) (y : M) : A (ρ g y) = ρ g (A y) := by
      rw [hRA, hRA, ← integral_mul_left_eq_self (μ := μ) (fun h => R h (ρ g y)) g]
      simp only [hcov]
      exact (C g).integral_comp_comm
        ((hR.clm_apply continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    have hkill (y : M) (hy : y ∈ W) : A y = 0 := by
      rw [hRA]
      have he : (fun g => R g y) = 0 := by
        funext g
        simp [R, (W.mem_orthogonal' _).mp (hxg g) y hy]
      simp [he]
    have hA0 : A = 0 := (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hAc hAs).mp
      (fun z hz => by
        by_contra hzn
        obtain ⟨y, hy⟩ := hz.exists_hasEigenvector
        have hy' : A y = z • y := Module.End.mem_eigenspace_iff.mp hy.1
        let S : Subrepresentation ρ :=
          ⟨Module.End.eigenspace A.toLinearMap z, fun g w hw => by
            rw [Module.End.mem_eigenspace_iff] at hw ⊢
            change A (ρ g w) = z • ρ g w
            rw [hcomm, show A w = z • w from hw, map_smul]⟩
        have hS : Module.Finite ℂ S.toSubmodule :=
          ContinuousLinearMap.finite_dimensional_eigenspace hAc z hzn
        exact hy.2 ((smul_eq_zero.mp (hy'.symm.trans (hkill y
          (kfinite_mem_iff.mpr ⟨S, hS, hy.1⟩)))).resolve_left hzn))
    have hf : Continuous fun g => ‖inner ℂ (ρ g x) x‖ ^ 2 :=
      ((hc x).inner continuous_const).norm.pow 2
    have hp : 0 < ∫ g, ‖inner ℂ (ρ g x) x‖ ^ 2 ∂μ :=
      integral_pos_of_integrable_nonneg_nonzero hf
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun _ => sq_nonneg _) (x := 1) (by simp [hxn])
    have hz : (∫ g, ‖inner ℂ (ρ g x) x‖ ^ 2 ∂μ) = 0 := by
      let L : M →L[ℝ] ℝ := Complex.reCLM ∘L (innerSL ℂ x).restrictScalars ℝ
      have hL (g : H) : L (R g x) = ‖inner ℂ (ρ g x) x‖ ^ 2 := by
        change (inner ℂ x (InnerProductSpace.rankOne ℂ (ρ g x) (ρ g x) x)).re = _
        rw [InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm x (ρ g x),
          ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp only [← hL]
      rw [L.integral_comp_comm ((hR.clm_apply continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), ← hRA, hA0]
      simp
    exact hp.ne' hz
  change Dense (W : Set M)
  have he := W.orthogonal_orthogonal_eq_closure
  rw [horth, (Submodule.orthogonal_eq_top_iff (⊥ : Submodule ℂ M)).mpr rfl] at he
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, ← he, Submodule.top_coe]

end Hilbert

section Regular

open DomMulAct MeasureTheory
open scoped ENNReal

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompleteSpace V]

variable [T2Space H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsOpenPosMeasure μ] [μ.InnerRegularCompactLTTop]

private noncomputable def regularRep : Representation ℂ H (Lp ℂ 2 μ) where
  toFun g := Lp.compMeasurePreservingₗ ℂ (g⁻¹ * ·) (measurePreserving_mul_left μ g⁻¹)
  map_one' := by
    apply LinearMap.ext
    intro f
    change Lp.compMeasurePreserving ((1 : H)⁻¹ * ·) _ f = f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ ((1 : H)⁻¹))]
      with x hx
    simpa [Function.comp_def] using hx
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    change Lp.compMeasurePreserving ((g * h)⁻¹ * ·) _ f =
      Lp.compMeasurePreserving (g⁻¹ * ·) _ (Lp.compMeasurePreserving (h⁻¹ * ·) _ f)
    simpa only [Function.comp_def, mul_inv_rev, mul_assoc] using
      (Lp.compMeasurePreserving_comp_apply f
        (measurePreserving_mul_left μ h⁻¹) (measurePreserving_mul_left μ g⁻¹))

private theorem regular_kfinite_dense : Dense (kFinite (regularRep μ) : Set (Lp ℂ 2 μ)) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by simp⟩
  apply hilbert_kfinite_dense μ
  · intro f
    change Continuous fun g : H => (DomMulAct.mk g⁻¹) • f
    exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const
  · intro g f h
    exact (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹)).inner_map_map f h

include μ in
private theorem dense_banach_of_regular (π : BoundedRepresentation H V)
    (hc : ∀ v : V, Continuous fun g => π g v) :
    Dense (kFinite (underlyingRepresentation π) : Set V) := by
  intro v
  let hψ := (hc v).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := μ) (p := 2)
  let B : ℂ →L[ℂ] V →L[ℂ] V := ContinuousLinearMap.lsmul ℂ ℂ
  let F : Lp ℂ 2 μ →L[ℂ] V := (B.lpPairing μ 2 2).flip (hψ.toLp _)
  have hF (f : Lp ℂ 2 μ) : F f = ∫ k, f k • π k v ∂μ := by
    change B.lpPairing μ 2 2 f (hψ.toLp _) = _
    rw [B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with k hk
    change f k • (hψ.toLp _) k = _
    rw [hk]
  have hFi (f : Lp ℂ 2 μ) : Integrable (fun k => f k • π k v) μ := by
    exact memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (Lp.memLp f) hψ)
  let I : Representation.IntertwiningMap (regularRep μ) (underlyingRepresentation π) :=
    ⟨F.toLinearMap, fun g => LinearMap.ext fun f => by
      change F (regularRep μ g f) = π g (F f)
      rw [hF, hF, ← (π g).integral_comp_comm (hFi f),
        ← integral_mul_left_eq_self (μ := μ) (fun k => regularRep μ g f k • π k v) g]
      apply integral_congr_ae
      have ht := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)
      filter_upwards [(measurePreserving_mul_left μ g).quasiMeasurePreserving.ae_eq_comp ht]
        with k hk
      change regularRep μ g f (g * k) = f (g⁻¹ * (g * k)) at hk
      rw [hk, inv_mul_cancel_left, map_smul, map_mul, ContinuousLinearMap.mul_apply]⟩
  let W := (kFinite (underlyingRepresentation π)).topologicalClosure
  have hW : ∀ f : Lp ℂ 2 μ, F f ∈ W := by
    intro f
    apply closure_minimal (s := (kFinite (regularRep μ) : Set (Lp ℂ 2 μ)))
      (t := F ⁻¹' (W : Set V)) _ (Submodule.isClosed_topologicalClosure _ |>.preimage F.continuous)
      (regular_kfinite_dense μ f)
    intro y hy
    apply Submodule.le_topologicalClosure
    obtain ⟨S, hS, hy⟩ := kfinite_mem_iff.mp hy
    let T : Subrepresentation (underlyingRepresentation π) :=
      ⟨S.toSubmodule.map F.toLinearMap, fun g z hz => by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
        exact Submodule.mem_map.mpr ⟨regularRep μ g y, S.apply_mem_toSubmodule g hy,
          Representation.IntertwiningMap.isIntertwining _ _ I g y⟩⟩
    letI := hS
    exact kfinite_mem_iff.mpr ⟨T, Module.Finite.map _ _, Submodule.mem_map.mpr ⟨y, hy, rfl⟩⟩
  change v ∈ (W : Set V)
  rw [← (Submodule.isClosed_topologicalClosure (kFinite (underlyingRepresentation π))).closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  let U : Set H := {k | ‖π k v - v‖ < ε / 2}
  have hU : IsOpen U := isOpen_lt ((hc v).sub continuous_const).norm continuous_const
  have h1 : (1 : H) ∈ U := by simpa [U] using (half_pos hε)
  have hμU : 0 < μ.real U :=
    ENNReal.toReal_pos (hU.measure_pos μ ⟨1, h1⟩).ne' (measure_ne_top μ U)
  let hχ := memLp_indicator_const (μ := μ) 2 hU.measurableSet (1 : ℂ)
    (Or.inr (measure_ne_top μ U))
  let w := (μ.real U)⁻¹ • F (hχ.toLp _)
  have hFw : F (hχ.toLp _) = ∫ k in U, π k v ∂μ := by
    rw [hF, ← integral_indicator hU.measurableSet]
    apply integral_congr_ae
    filter_upwards [hχ.coeFn_toLp] with k hk
    rw [hk]
    by_cases hku : k ∈ U <;> simp [hku]
  refine ⟨w, W.smul_mem _ (hW _), ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hv : v = (μ.real U)⁻¹ • ∫ _ in U, v ∂μ := by
    rw [setIntegral_const, smul_smul, inv_mul_cancel₀ hμU.ne', one_smul]
  have hw : w = (μ.real U)⁻¹ • ∫ k in U, π k v ∂μ := by
    change (μ.real U)⁻¹ • F (hχ.toLp _) = _
    rw [hFw]
  rw [hw]
  nth_rw 2 [hv]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμU),
    ← integral_sub ((hc v).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn (integrable_const _)]
  calc
    _ ≤ (μ.real U)⁻¹ * (ε / 2 * μ.real U) :=
      mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ U)
        (fun k hk => le_of_lt hk)) (inv_nonneg.mpr hμU.le)
    _ = ε / 2 := by rw [mul_comm (ε / 2), ← mul_assoc, inv_mul_cancel₀ hμU.ne', one_mul]
    _ < ε := half_lt_self hε

end Regular

private theorem kfinite_dense {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    [IsTopologicalGroup H] [CompactSpace H] [CompleteSpace V]
    (π : BoundedRepresentation H V) (hc : ∀ v : V, Continuous (fun g => π g v)) :
    Dense (kFinite (underlyingRepresentation π) : Set V) := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let c : TopologicalSpace.PositiveCompacts H := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ := MeasureTheory.Measure.haarMeasure c
  letI : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨MeasureTheory.Measure.haarMeasure_self (K₀ := c)⟩
  exact dense_banach_of_regular μ π hc

private theorem dense_subrep_eq_kfinite {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    [IsTopologicalGroup H] [CompactSpace H] [CompleteSpace V]
    (π : BoundedRepresentation H V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (ha : Admissible (underlyingRepresentation π)) (U : Subrepresentation (underlyingRepresentation π))
    (hU : U.toSubmodule ≤ kFinite (underlyingRepresentation π)) (hd : Dense (U : Set V)) :
    U.toSubmodule = kFinite (underlyingRepresentation π) := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let c : TopologicalSpace.PositiveCompacts H := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ := MeasureTheory.Measure.haarMeasure c
  letI : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨MeasureTheory.Measure.haarMeasure_self (K₀ := c)⟩
  exact saturation μ π hc ha U hU hd

private def restrictGroup (π : BoundedRepresentation G V) (K : Subgroup G)
    (W : Subrepresentation (underlyingRepresentation π)) : BoundedRepresentation K W.toSubmodule where
  toFun g := (π g).restrict (W.apply_mem_toSubmodule g)
  map_one' := by ext v; simp
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change π ((g * h : K) : G) v = π g (π h v)
    exact congrArg (fun T : V →L[ℂ] V => T v) (map_mul π (g : G) (h : G))

private theorem closed_subrep_kfinite_closure [T2Space G] [IsTopologicalGroup G]
    [CompleteSpace V] (K : Subgroup G) [CompactSpace K]
    (π : BoundedRepresentation G V) (hc : ∀ v : V, Continuous (fun g => π g v))
    (W : Subrepresentation (underlyingRepresentation π)) (hW : IsClosed (W : Set V)) :
    closure ((W : Set V) ∩ (kFinite ((underlyingRepresentation π).comp K.subtype) : Set V)) =
      (W : Set V) := by
  letI : CompleteSpace W.toSubmodule := hW.completeSpace_coe
  let πW := restrictGroup π K W
  have hd := kfinite_dense πW fun v =>
    ((hc v).comp continuous_subtype_val).subtype_mk _
  apply Set.Subset.antisymm (closure_minimal inter_subset_left hW)
  intro w hw
  let w' : W.toSubmodule := ⟨w, hw⟩
  have hkw : w' ∈ closure (kFinite (underlyingRepresentation πW) : Set W.toSubmodule) := hd w'
  apply closure_mono (t := (W : Set V) ∩ _) _ (image_closure_subset_closure_image
    (continuous_subtype_val : Continuous (Subtype.val : W.toSubmodule → V)) ⟨w', hkw, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v.2, ?_⟩
  obtain ⟨S, hS, hv⟩ := kfinite_mem_iff.mp hv
  let I : Subrepresentation ((underlyingRepresentation π).comp K.subtype) :=
    ⟨S.toSubmodule.map W.toSubmodule.subtype, by
      intro g x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨_, S.apply_mem_toSubmodule g hy, rfl⟩⟩
  letI := hS
  exact kfinite_mem_iff.mpr ⟨I, Module.Finite.map _ _, Submodule.mem_map.mpr ⟨v, hv, rfl⟩⟩

variable [LieGroup (𝓘(ℝ, E)) ∞ G]


section KFiniteDifferentiability

open MeasureTheory

private theorem admissible_kfinite_differentiable [T2Space G] [SecondCountableTopology G]
    [FiniteDimensional ℝ E] [CompleteSpace V]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (π : BoundedRepresentation G V)
    (hc : ∀ v : V, Continuous (fun g => π g v))
    (ha : Admissible ((underlyingRepresentation π).comp K.subtype)) :
    ∀ v ∈ kFinite ((underlyingRepresentation π).comp K.subtype), orbitDiff (E := E) π v := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let c : TopologicalSpace.PositiveCompacts K := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let ν := Measure.haarMeasure c
  letI : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := c)⟩
  let d : TopologicalSpace.PositiveCompacts G := Classical.choice inferInstance
  let μ := Measure.haarMeasure d
  let τ : BoundedRepresentation K V := π.comp K.subtype
  let ρ := (underlyingRepresentation π).comp K.subtype
  have hcτ (v : V) : Continuous (fun k => τ k v) := (hc v).comp continuous_subtype_val
  let U : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := {v | v ∈ kFinite ρ ∧ orbitDiff (E := E) π v}
          zero_mem' := ⟨(kFinite ρ).zero_mem, by simpa only [orbitDiff, map_zero] using
            (mdifferentiableAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V)) (c := (0 : V)) (x := (1 : G)))⟩
          add_mem' := fun hu hv => ⟨(kFinite ρ).add_mem hu.1 hv.1, by
            simpa only [orbitDiff, map_add, Pi.add_def] using hu.2.add hv.2⟩
          smul_mem' := fun a v hv => ⟨(kFinite ρ).smul_mem a hv.1, by
            let T : V →L[ℂ] V := a • 1
            have hd := ((T.restrictScalars ℝ).hasMFDerivAt.comp 1 hv.2.hasMFDerivAt).mdifferentiableAt
            have he : (T.restrictScalars ℝ) ∘ (fun g => π g v) = fun g => π g (a • v) := by
              funext g
              change a • π g v = π g (a • v)
              exact (map_smul (π g) a v).symm
            rw [he] at hd
            exact hd⟩ }
      apply_mem_toSubmodule := fun k v hv => ⟨(kfiniteSubrep ρ).apply_mem_toSubmodule k hv.1, by
        let C : G → G := fun g => (k : G)⁻¹ * g * (k : G)
        have hC : C 1 = 1 := by simp [C]
        have hCd : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) C 1 :=
          ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞)).comp
            (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞))).contMDiffAt.mdifferentiableAt (by simp)
        have hvd : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun g => π g v) (C 1) :=
          hC.symm ▸ hv.2
        have he : (fun g => π g (ρ k v)) =
            ((π (k : G)).restrictScalars ℝ) ∘ (fun g => π g v) ∘ C := by
          funext g
          change π g (π k v) = π k (π ((k : G)⁻¹ * g * k) v)
          simp only [← ContinuousLinearMap.mul_apply, ← map_mul, ← mul_assoc,
            mul_inv_cancel, one_mul]
        change MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun g => π g (ρ k v)) 1
        rw [he]
        exact (((π (k : G)).restrictScalars ℝ).hasMFDerivAt.comp 1
          (hvd.hasMFDerivAt.comp 1 hCd.hasMFDerivAt)).mdifferentiableAt⟩ }
  have hU : U.toSubmodule ≤ kFinite ρ := fun _ h => h.1
  have hclose (v : V) (hv : v ∈ kFinite ρ) : v ∈ closure (U : Set V) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let F : K × G → ℝ := fun p => ‖π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) v - v‖
    have hk : Continuous (fun p : K × G => (p.1 : G)) :=
      continuous_subtype_val.comp continuous_fst
    have hF : Continuous F :=
      (((hc v).comp ((hk.mul continuous_snd).mul hk.inv)).sub continuous_const).norm
    have ho : IsOpen (F ⁻¹' Iio (ε / 2)) := isOpen_Iio.preimage hF
    have hne : (univ : Set K) ×ˢ ({1} : Set G) ⊆ F ⁻¹' Iio (ε / 2) := by
      rintro ⟨k, g⟩ ⟨_, hg⟩
      have hg' : g = 1 := mem_singleton_iff.mp hg
      subst g
      change ‖π ((k : G) * 1 * (k : G)⁻¹) v - v‖ < ε / 2
      rw [mul_one, mul_inv_cancel, map_one, ContinuousLinearMap.one_apply, sub_self, norm_zero]
      exact half_pos hε
    obtain ⟨A, B, hAo, hBo, hA, hB, hAB⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton ho hne
    obtain ⟨L, hL, hL₁, hLB⟩ := exists_compact_subset hBo (hB (mem_singleton _))
    obtain ⟨f, hf₁, hfz, hfp⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E))
        (isClosed_singleton (x := (1 : G))) (singleton_subset_iff.mpr hL₁) (n := 1)
    have hf_one : f 1 = 1 := hf₁.self_of_nhdsSet _ (mem_singleton _)
    have hf_c : HasCompactSupport (f : G → ℝ) := HasCompactSupport.intro hL hfz
    have hp : 0 < ∫ g, f g ∂μ :=
      f.2.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf_c
        (fun g => (hfp g).1) (hf_one.symm ▸ one_ne_zero)
    let φ : G → ℝ := fun g => (∫ z, f z ∂μ)⁻¹ * f g
    have hφ : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) 1 φ := contMDiff_const.mul f.2
    have hφc : HasCompactSupport φ :=
      HasCompactSupport.intro hL (fun g hg => by simp [φ, hfz g hg])
    have hφs : tsupport φ ⊆ L :=
      closure_minimal (fun g hg => by
        by_contra h
        exact hg (by simp [φ, hfz g h])) hL.isClosed
    have hφp (g : G) : 0 ≤ φ g := mul_nonneg (inv_nonneg.mpr hp.le) (hfp g).1
    have hφ₁ : ∫ g, φ g ∂μ = 1 := by
      simp only [φ, integral_const_mul, inv_mul_cancel₀ hp.ne']
    let P := conjugated_convolution_linear ν μ π hc φ hφ.continuous hφc
    let w := conjugated_convolution ν μ π φ v
    have hw : w ∈ kFinite ρ := by
      obtain ⟨S, hS, hvS⟩ := kfinite_mem_iff.mp hv
      let T : Subrepresentation ρ :=
        ⟨S.toSubmodule.map P.toLinearMap, fun k x hx => by
          obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
          refine Submodule.mem_map.mpr ⟨ρ k y, S.apply_mem_toSubmodule k hy, ?_⟩
          exact Representation.IntertwiningMap.isIntertwining _ _ P k y⟩
      letI := hS
      exact kfinite_mem_iff.mpr ⟨T, Module.Finite.map _ _, Submodule.mem_map.mpr ⟨v, hvS, rfl⟩⟩
    have hwd := conjugated_convolution_differentiable ν μ π hc φ hφ hφc v
    refine ⟨w, ⟨hw, hwd⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact conjugated_convolution_near ν μ π hc φ hφ.continuous hφc v hε hφp hφ₁
      (fun k g hg => by
        have he : (k, g) ∈ A ×ˢ B := ⟨hA (mem_univ k), hLB (hφs hg)⟩
        exact hAB he)
  have hd : Dense (U : Set V) := by
    intro v
    apply closure_minimal _ isClosed_closure
      (show v ∈ closure (kFinite ρ : Set V) from kfinite_dense τ hcτ v)
    exact fun v hv => hclose v hv
  have hs : U.toSubmodule = kFinite ρ := dense_subrep_eq_kfinite τ hcτ ha U hU hd
  intro v hv
  have h : v ∈ U.toSubmodule := by rwa [hs]
  exact h.2

end KFiniteDifferentiability
private theorem orbit_deriv_conj (π : BoundedRepresentation G V) (k : G) (v : V)
    (hv : orbitDiff (E := E) π v) (hkv : orbitDiff (E := E) π (π k v))
    (X : GroupLieAlgebra (𝓘(ℝ, E)) G) :
    π k (orbitDeriv (E := E) π v X) =
      orbitDeriv (E := E) π (π k v)
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun g => k * g * k⁻¹) 1 X) := by
  let C := fun g : G => k * g * k⁻¹
  have hc : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) C 1 :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞))).contMDiffAt.mdifferentiableAt (by simp)
  have hC : C 1 = 1 := by simp [C]
  have hh : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun g => π g (π k v)) (C 1) :=
    hC.symm ▸ hkv
  have hF : ((π k).restrictScalars ℝ) ∘ (fun g => π g v) =
      (fun g => π g (π k v)) ∘ C := by
    funext g
    change π k (π g v) = π (k * g * k⁻¹) (π k v)
    simp only [← ContinuousLinearMap.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hl := ((π k).restrictScalars ℝ).hasMFDerivAt.comp 1 hv.hasMFDerivAt
  have hr := hh.hasMFDerivAt.comp 1 hc.hasMFDerivAt
  rw [hF] at hl
  have he := DFunLike.congr_fun (hl.mfderiv.symm.trans hr.mfderiv) X
  change π k (orbitDeriv (E := E) π v X) =
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun g => π g (π k v)) (C 1)
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) C 1 X) at he
  rw [hC] at he
  exact he

private theorem orbit_deriv_mem_kfinite [FiniteDimensional ℝ E] (K : Subgroup G)
    (π : BoundedRepresentation G V)
    (h : ∀ v ∈ kFinite ((underlyingRepresentation π).comp K.subtype), orbitDiff (E := E) π v)
    (v : V) (hv : v ∈ kFinite ((underlyingRepresentation π).comp K.subtype))
    (X : GroupLieAlgebra (𝓘(ℝ, E)) G) :
    orbitDeriv (E := E) π v X ∈ kFinite ((underlyingRepresentation π).comp K.subtype) := by
  let ρ := (underlyingRepresentation π).comp K.subtype
  obtain ⟨S, hS, hvS⟩ := kfinite_mem_iff.mp hv
  have hd (w : S.toSubmodule) : orbitDiff (E := E) π w :=
    h w (kfinite_mem_iff.mpr ⟨S, hS, w.2⟩)
  let D (Y : E) : S.toSubmodule →ₗ[ℂ] V :=
    { toFun := fun w => orbitDeriv (E := E) π w Y
      map_add' := by
        intro w z
        have ha := (hd w).hasMFDerivAt.add (hd z).hasMFDerivAt
        have he : (fun g => π g (↑(w + z) : V)) = (fun g => π g w) + (fun g => π g z) := by
          ext g
          exact map_add (π g) (w : V) (z : V)
        rw [← he] at ha
        exact DFunLike.congr_fun ha.mfderiv Y
      map_smul' := by
        intro c w
        let T : V →L[ℂ] V := c • 1
        have ha := (T.restrictScalars ℝ).hasMFDerivAt.comp 1 (hd w).hasMFDerivAt
        have he : (T.restrictScalars ℝ) ∘ (fun g => π g w) = fun g => π g (↑(c • w) : V) := by
          funext g
          change c • π g w = π g (c • (w : V))
          exact (map_smul (π g) c (w : V)).symm
        rw [he] at ha
        exact DFunLike.congr_fun ha.mfderiv Y }
  let b := Module.finBasis ℝ E
  let R : Submodule ℂ V := ⨆ i, (D (b i)).range
  have hR (w : S.toSubmodule) (Y : E) : D Y w ∈ R := by
    let L : E →L[ℝ] V := orbitDeriv (E := E) π w
    change L Y ∈ R
    rw [← b.sum_repr Y, map_sum]
    refine R.sum_mem fun i _ => ?_
    rw [map_smul]
    change (b.repr Y i) • L (b i) ∈ R.restrictScalars ℝ
    exact (R.restrictScalars ℝ).smul_mem _ (le_iSup (fun i => (D (b i)).range) i ⟨w, rfl⟩)
  have hk (k : K) : R ≤ R.comap (ρ k) := by
    refine iSup_le fun i z hz => ?_
    obtain ⟨w, rfl⟩ := hz
    let wk : S.toSubmodule := ⟨π k w, S.apply_mem_toSubmodule k w.2⟩
    change π k (orbitDeriv (E := E) π w (b i)) ∈ R
    have he := orbit_deriv_conj (E := E) π (k : G) w (hd w) (hd wk) (b i)
    exact he.symm ▸ hR wk _
  let W : Subrepresentation ρ := ⟨R, hk⟩
  letI := hS
  haveI (i : Fin (Module.finrank ℝ E)) : Module.Finite ℂ (D (b i)).range := Module.Finite.range _
  change (D X ⟨v, hvS⟩ : V) ∈ kFinite ρ
  exact kfinite_mem_iff.mpr ⟨W, Submodule.finite_iSup _, hR ⟨v, hvS⟩ X⟩


private theorem analytic_curve_of_iterated_orbitDeriv_bound [CompleteSpace V]
    [FiniteDimensional ℝ E] (K : Subgroup G) (π : BoundedRepresentation G V)
    (hc : ∀ v : V, Continuous (fun g => π g v))
    (hd : ∀ v ∈ kFinite ((underlyingRepresentation π).comp K.subtype), orbitDiff (E := E) π v)
    (v : V) (hv : v ∈ kFinite ((underlyingRepresentation π).comp K.subtype))
    (X : GroupLieAlgebra (𝓘(ℝ, E)) G) (γ : ℝ → G)
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField X))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hbound : ∀ n,
      ‖(fun w => orbitDeriv (E := E) π w X)^[n] v‖ ≤ A * B ^ n * (n.factorial : ℝ)) :
    AnalyticOnNhd ℝ (fun t => π (γ t) v) univ := by
  let D : V → V := fun w => orbitDeriv (E := E) π w X
  let f := fun t => π (γ t) v
  have hDm (n : ℕ) : D^[n] v ∈ kFinite ((underlyingRepresentation π).comp K.subtype) := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact orbit_deriv_mem_kfinite K π hd _ ih X
  have hcalc (n : ℕ) : iteratedDeriv n f = fun t => π (γ t) (D^[n] v) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [Function.iterate_succ_apply']
      exact (orbit_curve_deriv π _ (hd _ (hDm n)) X γ hγ t).deriv
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro n _
    rw [hcalc]
    exact fun t => (orbit_curve_deriv π _ (hd _ (hDm n)) X γ hγ t).differentiableAt
  intro a _
  let C := Metric.closedBall a 1
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun t : C => π (γ t)) fun w => by
    have hh := ((isCompact_closedBall a 1).image ((hc w).comp hγ.continuous).norm).bddAbove
    exact ⟨_, fun t => hh.choose_spec ⟨t, t.2, rfl⟩⟩
  apply analyticAt_of_factorial_deriv_bound hf (C := max M 0 * A) (B := B) (δ := 1)
    (by positivity) hB zero_lt_one
  intro n t ht
  have htC : t ∈ C := by simpa [C, Real.dist_eq] using ht
  rw [hcalc]
  calc
    _ ≤ ‖π (γ t)‖ * ‖D^[n] v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max M 0 * (A * B ^ n * (n.factorial : ℝ)) := by
      gcongr
      · exact (hM ⟨t, htC⟩).trans (le_max_left _ _)
      · exact hbound n
    _ = _ := by ring

private theorem powers_surjective_of_close_on_basis
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : W →ₗ[ℂ] W),
      (∀ i, ‖A (Module.finBasis ℂ W i) - Module.finBasis ℂ W i‖ ≤ δ) →
      ∀ (n : ℕ) (v : W), ∃ w : W, A^[n] w = v ∧ ‖w‖ ≤ 2 ^ n * ‖v‖ := by
  let b := Module.finBasis ℂ W
  let C := ∑ i, ‖(b.coord i).toContinuousLinearMap‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ := (2 * (C + 1))⁻¹
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  intro A hA
  let L := A - LinearMap.id
  have hL : ∀ v : W, ‖L v‖ ≤ ‖v‖ / 2 := by
    intro v
    have hmap : L v = ∑ i, (b.repr v i) • L (b i) := by
      calc
        L v = L (∑ i, (b.repr v i) • b i) := congrArg L (b.sum_repr v).symm
        _ = _ := by simp only [map_sum, map_smul]
    rw [hmap]
    calc
      _ ≤ ∑ i, ‖(b.repr v i) • L (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * (‖v‖ * δ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, ← mul_assoc]
        exact mul_le_mul ((b.coord i).toContinuousLinearMap.le_opNorm v)
          (hA i) (norm_nonneg _) (by positivity)
      _ = C * (‖v‖ * δ) := (Finset.sum_mul ..).symm
      _ ≤ (C + 1) * (‖v‖ * δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ‖v‖ / 2 := by
        have h : C + 1 ≠ 0 := by positivity
        dsimp [δ]
        field_simp
  have hnorm (v : W) : ‖v‖ ≤ 2 * ‖A v‖ := by
    have h := norm_sub_le (A v) (L v)
    have he : A v - L v = v := by simp [L]
    rw [he] at h
    linarith [hL v]
  have hinj : Injective A := by
    intro x y hxy
    have hz : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h := hnorm (x - y)
    rw [hz, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  intro n
  induction n with
  | zero =>
    intro v
    exact ⟨v, rfl, by simp⟩
  | succ n ih =>
    intro v
    obtain ⟨y, rfl⟩ := hsurj v
    obtain ⟨w, hw, hwe⟩ := ih y
    refine ⟨w, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hw]
    · calc
        _ ≤ 2 ^ n * ‖y‖ := hwe
        _ ≤ 2 ^ n * (2 * ‖A y‖) := mul_le_mul_of_nonneg_left (hnorm y) (by positivity)
        _ = _ := by rw [pow_succ, mul_assoc]

section Geometry

open Bundle

private theorem translate_field (g h : G) (X : GroupLieAlgebra (𝓘(ℝ, E)) G) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g * a) h (mulInvariantVectorField X h) =
      mulInvariantVectorField X (g * h) := by
  have hm {a b : G} :
      MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun z => a * z) b :=
    (contMDiffAt_mul_left (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (I' := 𝓘(ℝ, E)) (1 : G)
    (hm (a := g) (b := h * 1)) (hm (a := h) (b := 1))
  have he : ((fun a => g * a) ∘ fun a => h * a) = fun a => (g * h) * a := by
    funext a
    exact (mul_assoc g h a).symm
  rw [he] at hc
  have heq := (DFunLike.congr_fun hc X).symm
  change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => g * a) (h * 1)
    (mulInvariantVectorField X h) = mulInvariantVectorField X (g * h) at heq
  rwa [mul_one] at heq

private theorem exists_invariant_curve [CompleteSpace E] [T2Space G]
    (X : GroupLieAlgebra (𝓘(ℝ, E)) G) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ IsMIntegralCurve γ (mulInvariantVectorField X) := by
  letI : LieGroup (𝓘(ℝ, E)) (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hs : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E).prod (𝓘(ℝ, E))) 1
      (fun (g : G) => (mulInvariantVectorField X g : TangentBundle (𝓘(ℝ, E)) G)) :=
    (contMDiff_mulInvariantVectorField X).of_le (by simp [minSmoothness_of_isRCLikeNormedField])
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0)
    (x₀ := (1 : G)) hs.contMDiffAt
  obtain ⟨ε, hε, hγ⟩ := isMIntegralCurveAt_iff'.mp hγ
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn (I := 𝓘(ℝ, E)) hs hε _ 1
  intro x
  refine ⟨fun t => x * γ t, by simp [hγ0], ?_⟩
  intro t ht
  have hL : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => x * a) (γ t) :=
    (contMDiffAt_mul_left (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt (by simp)
  have hb : Metric.ball (0 : ℝ) ε = Ioo (-ε) ε := by simp [Real.ball_eq_Ioo]
  rw [hb] at hγ
  refine (hL.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)).congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro r
  change (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a => x * a) (γ t))
    ((1 : ℝ →L[ℝ] ℝ) r • mulInvariantVectorField X (γ t)) =
      (1 : ℝ →L[ℝ] ℝ) r • mulInvariantVectorField X (x * γ t)
  rw [map_smul, translate_field]

private theorem invariant_curve_contMDiffAt (X : GroupLieAlgebra (𝓘(ℝ, E)) G)
    (γ : ℝ → G) (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) (t : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ t := by
  letI : LieGroup (𝓘(ℝ, E)) (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let e := extChartAt (𝓘(ℝ, E)) (γ t)
  let B := fun u => (mulInvariantVectorField X (γ u) : TangentBundle (𝓘(ℝ, E)) G)
  let tr := trivializationAt E (TangentSpace (𝓘(ℝ, E))) (γ t)
  have hB : Continuous B :=
    (contMDiff_mulInvariantVectorField X).continuous.comp hγ.continuous
  have hz : ∀ᶠ u in 𝓝 t, γ u ∈ (chartAt E (γ t)).source :=
    hγ.continuous.continuousAt.eventually (chart_source_mem_nhds E (γ t))
  have hd := ((hγ.isMIntegralCurveAt t).eventually_hasDerivAt).and hz
  have hD : ∀ᶠ u in 𝓝 t, HasFDerivAt (e ∘ γ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tr (B u)).2) u := by
    filter_upwards [hd] with u hu
    have he : (tr (B u)).2 =
        tangentCoordChange (𝓘(ℝ, E)) (γ u) (γ t) (γ u)
          (mulInvariantVectorField X (γ u)) := by
      change _ = ((tangentBundleCore (𝓘(ℝ, E)) G).coordChange
        (achart E (γ u)) (achart E (γ t)) (γ u)) (mulInvariantVectorField X (γ u))
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := 𝓘(ℝ, E)) hu.2]
      exact (tr.continuousLinearMapAt_apply_of_mem ℝ (show γ u ∈ tr.baseSet from hu.2)
        (mulInvariantVectorField X (γ u))).symm
    rw [he]
    exact hu.1.hasFDerivAt
  obtain ⟨s, hs, hsD⟩ := eventually_iff_exists_mem.mp hD
  have htr : ContinuousOn (fun u => (tr (B u)).2)
      {u | γ u ∈ (chartAt E (γ t)).source} := by
    exact continuous_snd.comp_continuousOn
      (tr.continuousOn.comp hB.continuousOn (fun u hu => hu))
  have hC : ContDiffAt ℝ 1 (e ∘ γ) t := by
    refine contDiffAt_one_iff.mpr ⟨_, s ∩ {u | γ u ∈ (chartAt E (γ t)).source},
      inter_mem hs hz, ?_, fun u hu => hsD u hu.1⟩
    exact (ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp_continuousOn
      (htr.mono inter_subset_right)
  have hInv : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 e.symm ((e ∘ γ) t) :=
    (contMDiffWithinAt_extChartAt_symm_target_self (I := 𝓘(ℝ, E)) (n := 1) (γ t)).contMDiffAt
      (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (γ t))
  refine (hInv.comp t hC.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hz] with u hu
  exact (e.left_inv (by simpa [e] using hu)).symm

private theorem multiply_hasMFDerivAt_zero (f g : E → G) (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (A B : E →L[ℝ] E)
    (hf : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) f 0 A)
    (hg : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) g 0 B) :
    HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun x => f x * g x) 0 (A + B) := by
  have hm (p : G × G) :
      MDifferentiableAt ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E))
        (fun q : G × G => q.1 * q.2) p :=
    (contMDiff_mul (𝓘(ℝ, E)) ∞).contMDiffAt.mdifferentiableAt (by simp)
  refine ((hm (f 0, g 0)).hasMFDerivAt.comp 0 (hf.prodMk hg)).congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change mfderiv ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E))
    (fun q : G × G => q.1 * q.2) (f 0, g 0) (A x, B x) = A x + B x
  rw [hf0, hg0]
  refine (mfderiv_prod_eq_add_apply (v := (A x, B x)) (hm (1, 1))).trans ?_
  have hleft : (fun z : G => z * 1) = id := funext mul_one
  have hright : (fun z : G => 1 * z) = id := funext one_mul
  have hL := congrArg (fun F : G → G => (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F 1 (A x) : E)) hleft
  have hR := congrArg (fun F : G → G => (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F 1 (B x) : E)) hright
  have hid : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (id : G → G) 1 =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓘(ℝ, E)) (1 : G)) := mfderiv_id
  simp only [hid, ContinuousLinearMap.id_apply] at hL hR
  exact congrArg₂ (fun a b : E => a + b) hL hR

private theorem invariant_curves_mem_nhds [FiniteDimensional ℝ E] [T2Space G]
    (H : Submonoid G)
    (hH : ∀ (X : GroupLieAlgebra (𝓘(ℝ, E)) G) (γ : ℝ → G), γ 0 = 1 →
      IsMIntegralCurve γ (mulInvariantVectorField X) → ∀ t, γ t ∈ H) : (H : Set G) ∈ 𝓝 1 := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let b := Module.finBasis ℝ E
  choose γ hγ0 hγ using fun i => exists_invariant_curve (G := G) (b i)
  let A := fun i => ((b.coord i).toContinuousLinearMap).smulRight (b i)
  have hA (i : Fin (Module.finrank ℝ E)) :
      HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun x => γ i (b.coord i x)) 0 (A i) := by
    have hc : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (b.coord i) 0
        (b.coord i).toContinuousLinearMap :=
      (b.coord i).toContinuousLinearMap.hasMFDerivAt
    have ht : HasMFDerivAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (γ i) ((b.coord i) 0)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := 𝓘(ℝ, E)) (b i) (γ i ((b.coord i) 0)))) :=
      (map_zero (b.coord i)).symm ▸ hγ i 0
    refine (ht.comp 0 hc).congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    change (b.coord i) x • mulInvariantVectorField (I := 𝓘(ℝ, E)) (b i) (γ i ((b.coord i) 0)) =
      (b.coord i) x • b i
    have hz : γ i ((b.coord i) 0) = 1 := (map_zero (b.coord i)).symm ▸ hγ0 i
    have hv : (mulInvariantVectorField (I := 𝓘(ℝ, E)) (b i) (1 : G) : E) = b i := by
      change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun a : G => 1 * a) 1 (b i) = b i
      have hh : (fun a : G => 1 * a) = id := funext one_mul
      rw [hh, mfderiv_id]
      rfl
    exact congrArg (fun v : E => (b.coord i) x • v)
      ((congrArg (fun a : G => (mulInvariantVectorField (I := 𝓘(ℝ, E)) (b i) a : E)) hz).trans hv)
  have hC (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 (fun x => γ i (b.coord i x)) 0 :=
    (invariant_curve_contMDiffAt (E := E) (b i) (γ i) (hγ i) _).comp _
      (b.coord i).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
  have hF (s : Finset (Fin (Module.finrank ℝ E))) :
      ∃ F : E → G, F 0 = 1 ∧
        ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 F 0 ∧
        HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) F 0 (∑ i ∈ s, A i) ∧
        ∀ x, F x ∈ H := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1, rfl, contMDiffAt_const,
        (hasMFDerivAt_const (x := (0 : E)) (c := (1 : G))).congr_mfderiv (Finset.sum_empty.symm),
        fun _ => H.one_mem⟩
    | @insert i s hi ih =>
      obtain ⟨F, hF0, hCF, hDF, hFH⟩ := ih
      have hh0 : γ i (b.coord i 0) = 1 := by simp [hγ0]
      refine ⟨fun x => γ i (b.coord i x) * F x, ?_, ?_, ?_, ?_⟩
      · change γ i (b.coord i 0) * F 0 = 1
        rw [hh0, hF0, one_mul]
      · exact (contMDiff_mul (𝓘(ℝ, E)) 1).contMDiffAt.comp _ ((hC i).prodMk hCF)
      · exact (multiply_hasMFDerivAt_zero _ _ hh0 hF0 _ _ (hA i) hDF).congr_mfderiv
          (Finset.sum_insert hi).symm
      · exact fun x => H.mul_mem (hH (b i) (γ i) (hγ0 i) (hγ i) _) (hFH x)
  obtain ⟨F, hF0, hCF, hDF, hFH⟩ := hF Finset.univ
  have hsum : (∑ i, A i) = (1 : E →L[ℝ] E) := by
    ext x
    simp only [ContinuousLinearMap.sum_apply, A, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.one_apply]
    exact b.sum_repr x
  let e := extChartAt (𝓘(ℝ, E)) (1 : G)
  let f := e ∘ F
  have he : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) e (F 0) (1 : E →L[ℝ] E) := by
    rw [hF0]
    exact (contMDiffAt_extChartAt (n := 1)).mdifferentiableAt (by simp) |>.hasMFDerivAt.congr_mfderiv
      (mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := (1 : G)))
  have hdf : HasFDerivAt f (1 : E →L[ℝ] E) 0 := by
    have hDF' := hDF.congr_mfderiv hsum
    have hcomp : (1 : E →L[ℝ] E).comp (1 : E →L[ℝ] E) = (1 : E →L[ℝ] E) := by ext x; rfl
    exact ((he.comp 0 hDF').congr_mfderiv hcomp).hasFDerivAt
  have hce : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 1 e (F 0) := by rw [hF0]; exact contMDiffAt_extChartAt
  have hcf : ContDiffAt ℝ 1 f 0 := (hce.comp 0 hCF).contDiffAt
  let L := ContinuousLinearEquiv.refl ℝ E
  have hf : HasStrictFDerivAt f (L : E →L[ℝ] E) 0 := hcf.hasStrictFDerivAt' hdf (by norm_num)
  let j := hf.localInverse f L 0
  have hj0 : j (f 0) = 0 := hf.localInverse_apply_image
  have hnear : ∀ᶠ y in 𝓝 (f 0), F (j y) ∈ e.source := by
    have hJ : ContinuousAt j (f 0) := hf.localInverse_continuousAt
    have hT : ContinuousAt (F ∘ j) (f 0) := by
      apply ContinuousAt.comp' _ hJ
      simpa only [hj0] using hCF.continuousAt
    apply hT.eventually
    change e.source ∈ 𝓝 (F (j (f 0)))
    rw [hj0, hF0]
    exact extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)
  have hen : ContinuousAt e (1 : G) := (contMDiffAt_extChartAt (n := 1)).continuousAt
  have hf0 : f 0 = e 1 := congrArg e hF0
  have ht : ∀ᶠ y in 𝓝 (e 1), F (j y) ∈ e.source ∧ f (j y) = y := hf0 ▸
    hnear.and hf.eventually_right_inverse
  have hne := hen.eventually ht
  filter_upwards [hne, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)] with g hg hge
  have heq : F (j (e g)) = g := e.injOn hg.1 hge hg.2
  rw [← heq]
  exact hFH _

end Geometry

private theorem admissible_kfinite_iterated_bound [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [Finite (Subgroup.center G)] [CompleteSpace V]
    (hs : IsSemisimpleLieGroup (E := E) (G := G))
    (K : Subgroup G) (hK : IsMaximalCompact K) (π : BoundedRepresentation G V)
    (hc : ∀ v : V, Continuous (fun g => π g v))
    (ha : Admissible ((underlyingRepresentation π).comp K.subtype)) :
    ∀ v ∈ kFinite ((underlyingRepresentation π).comp K.subtype),
      ∀ X : GroupLieAlgebra (𝓘(ℝ, E)) G,
        ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ n : ℕ,
          ‖(fun w => orbitDeriv (E := E) π w X)^[n] v‖ ≤
            A * B ^ n * (n.factorial : ℝ) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let c : TopologicalSpace.PositiveCompacts K := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let ν := Measure.haarMeasure c
  letI : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := c)⟩
  let d : TopologicalSpace.PositiveCompacts G := Classical.choice inferInstance
  let μ := Measure.haarMeasure d
  let τ : BoundedRepresentation K V := π.comp K.subtype
  let ρ := (underlyingRepresentation π).comp K.subtype
  have hcτ (x : V) : Continuous (fun k => τ k x) := (hc x).comp continuous_subtype_val
  have hd := admissible_kfinite_differentiable (E := E) K hK.1 π hc ha
  intro v hv X
  obtain ⟨S, hS, hvS, hpres⟩ := kfinite_mem_preserved_finite ν τ hcτ ha v hv
  letI := hS
  obtain ⟨ε, hε, hinv⟩ := powers_surjective_of_close_on_basis (W := S.toSubmodule)
  let b := Module.finBasis ℂ S.toSubmodule
  have hnear (i : Fin (Module.finrank ℂ S.toSubmodule)) :
      ∃ W : Set G, W ∈ 𝓝 1 ∧ ∀ k : K, ∀ g ∈ W,
        ‖π ((k : G) * g * (k : G)⁻¹) (b i) - (b i : V)‖ < ε / 2 := by
    let F : K × G → ℝ := fun p => ‖π ((p.1 : G) * p.2 * (p.1 : G)⁻¹) (b i) - (b i : V)‖
    have hk : Continuous (fun p : K × G => (p.1 : G)) :=
      continuous_subtype_val.comp continuous_fst
    have hF : Continuous F :=
      (((hc (b i)).comp ((hk.mul continuous_snd).mul hk.inv)).sub continuous_const).norm
    have ho : IsOpen (F ⁻¹' Iio (ε / 2)) := isOpen_Iio.preimage hF
    have hne : (univ : Set K) ×ˢ ({1} : Set G) ⊆ F ⁻¹' Iio (ε / 2) := by
      rintro ⟨k, g⟩ ⟨_, hg⟩
      have : g = 1 := mem_singleton_iff.mp hg
      subst g
      change ‖π ((k : G) * 1 * (k : G)⁻¹) (b i) - (b i : V)‖ < ε / 2
      rw [mul_one, mul_inv_cancel, map_one, ContinuousLinearMap.one_apply, sub_self, norm_zero]
      exact half_pos hε
    obtain ⟨A, W, _, hWo, hA, hW, hAW⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton ho hne
    refine ⟨W, hWo.mem_nhds (hW (mem_singleton _)), fun k g hg => ?_⟩
    have hh : (k, g) ∈ F ⁻¹' Iio (ε / 2) := hAW ⟨hA (mem_univ k), hg⟩
    exact hh
  choose W hW hKW using hnear
  have hWi : (⋂ i, W i) ∈ 𝓝 (1 : G) := Filter.iInter_mem.mpr hW
  obtain ⟨γ, hγ₀, hγ⟩ := exists_invariant_curve (G := G) X
  obtain ⟨M, B, hM, hB, hdata⟩ := small_convolution_data π hc K ν μ γ hγ₀
    (invariant_curve_contMDiffAt X γ hγ 0) _ hWi
  let D : V → V := fun w => orbitDeriv (E := E) π w X
  refine ⟨‖v‖, 2 * M * B * Real.exp 1, norm_nonneg _, by positivity, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    change ‖v‖ ≤ ‖v‖ * (2 * M * B * Real.exp 1) ^ 0 * ((Nat.factorial 0 : ℕ) : ℝ)
    simp
  have hn' := Nat.pos_of_ne_zero hn
  obtain ⟨φ, δ, P, hδ, hP₀, hφ, hφc, hφW, hφp, hφ₁, hP⟩ := hdata n hn'
  let A := conjugated_convolution_linear ν μ π hc φ hφ hφc
  let U : S.toSubmodule →ₗ[ℂ] S.toSubmodule :=
    (A.toLinearMap.comp S.toSubmodule.subtype).codRestrict _ (fun w => hpres A w.2)
  have hU (i : Fin (Module.finrank ℂ S.toSubmodule)) : ‖U (b i) - b i‖ ≤ ε := by
    change ‖conjugated_convolution ν μ π φ (b i) - (b i : V)‖ ≤ ε
    exact (conjugated_convolution_near ν μ π hc φ hφ hφc (b i) hε hφp hφ₁
      (fun k g hg => hKW i k g (mem_iInter.mp (hφW hg) i))).le
  -- Invert the averaging operator on the finite sum of isotypic components.
  obtain ⟨w, hw, hwB⟩ := hinv U hU n ⟨v, hvS⟩
  have hpow (j : ℕ) :
      (↑(U^[j] w) : V) = (conjugated_convolution ν μ π φ)^[j] (w : V) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply' U, Function.iterate_succ_apply' (conjugated_convolution ν μ π φ)]
      change conjugated_convolution ν μ π φ (↑(U^[j] w)) = _
      rw [ih]
  have hv' : (conjugated_convolution ν μ π φ)^[n] (w : V) = v := by
    rw [← hpow, hw]
  have hderiv (u : V) (hu : u ∈ kFinite ρ) : HasDerivAt (fun t => π (γ t) u) (D u) 0 := by
    have hh := orbit_curve_deriv π u (hd u hu) X γ hγ 0
    change HasDerivAt (fun t => π (γ t) u) (π (γ 0) (D u)) 0 at hh
    rw [hγ₀, map_one] at hh
    exact hh
  have hiter : ‖D^[n] v‖ ≤ (M * (B * n)) ^ n * ‖(w : V)‖ := by
    apply iterate_le_of_differences π γ hγ₀ (kFinite ρ : Set V) D
      (fun u hu => orbit_deriv_mem_kfinite K π hd u hu X) hderiv δ hδ _ n v hv
    intro l hl
    let H (z : K × G) : G := (z.1 : G) * z.2 * (z.1 : G)⁻¹
    let q (p : G) (t : {t : ℝ // |t| < δ}) (z : K × G) : ℝ :=
      φ (((z.1 : G)⁻¹ * (p⁻¹ * γ t.1 * p) * z.1)⁻¹ * z.2) - φ z.2
    have he (p : G) (t : {t : ℝ // |t| < δ}) (u : V) :=
      conjugated_convolution_difference ν μ π hc φ hφ hφc (p⁻¹ * γ t.1 * p) u
    have hh := orbitDifferences_iterate_le π (fun t : {t : ℝ // |t| < δ} => γ t.1)
      (ν.prod μ) H (conjugated_convolution ν μ π φ) q P n M (B * n)
      hM.le (by positivity) (fun t => |t.1|) (fun _ => abs_nonneg _)
      (fun p t => (he p t 0).1) (fun p t u => (he p t u).2.1) (fun p t u => (he p t u).2.2)
      (fun j hj p hp t => (hP j hj p hp t.1 t.2).1)
      (fun j hj p hp t z hz => (hP j hj p hp t.1 t.2).2 z hz) (w : V) l 0 (by simpa [hl]) 1 hP₀
    rw [hl, hv'] at hh
    exact hh.trans_eq (by ring)
  -- Convert the n^n bound from the inverse chart radius to factorial growth.
  have hfactor : (n : ℝ) ^ n ≤ Real.exp 1 ^ n * (n.factorial : ℝ) := by
    have hf : (0 : ℝ) < n.factorial := by positivity
    have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
    simpa only [← Real.exp_nat_mul, mul_one] using he
  calc
    _ ≤ (M * (B * n)) ^ n * ‖(w : V)‖ := hiter
    _ ≤ (M * (B * n)) ^ n * (2 ^ n * ‖v‖) := by
      exact mul_le_mul_of_nonneg_left hwB (by positivity)
    _ = (‖v‖ * (2 * M * B) ^ n) * (n : ℝ) ^ n := by simp only [mul_pow]; ring
    _ ≤ (‖v‖ * (2 * M * B) ^ n) * (Real.exp 1 ^ n * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = _ := by simp only [mul_pow]; ring


private theorem admissible_kfinite_analytic [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [Finite (Subgroup.center G)] [CompleteSpace V]
    (hs : IsSemisimpleLieGroup (E := E) (G := G))
    (K : Subgroup G) (hK : IsMaximalCompact K) (π : BoundedRepresentation G V)
    (hc : ∀ v : V, Continuous (fun g => π g v))
    (ha : Admissible ((underlyingRepresentation π).comp K.subtype)) :
    ∀ v ∈ kFinite ((underlyingRepresentation π).comp K.subtype),
      orbitDiff (E := E) π v ∧
      ∀ (X : GroupLieAlgebra (𝓘(ℝ, E)) G) (γ : ℝ → G), γ 0 = 1 →
        IsMIntegralCurve γ (mulInvariantVectorField X) →
        AnalyticOnNhd ℝ (fun t => π (γ t) v) univ := by
  have hd := admissible_kfinite_differentiable (E := E) K hK.1 π hc ha
  intro v hv
  refine ⟨hd v hv, ?_⟩
  intro X γ _ hγ
  obtain ⟨A, B, hA, hB, hbound⟩ := admissible_kfinite_iterated_bound hs K hK π hc ha v hv X
  exact analytic_curve_of_iterated_orbitDeriv_bound K π hc hd v hv X γ hγ hA hB hbound



private theorem closure_invariant [CompleteSpace V] [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E]
    (π : BoundedRepresentation G V) (U : Submodule ℂ V)
    (hU : ∀ v ∈ U, orbitDiff (E := E) π v ∧ ∀ X, orbitDeriv (E := E) π v X ∈ U)
    (ha : ∀ v ∈ U, ∀ (X : GroupLieAlgebra (𝓘(ℝ, E)) G) (γ : ℝ → G), γ 0 = 1 →
      IsMIntegralCurve γ (mulInvariantVectorField X) →
      AnalyticOnNhd ℝ (fun t => π (γ t) v) univ) :
    ∀ g v, v ∈ U.topologicalClosure → π g v ∈ U.topologicalClosure := by
  let W := U.topologicalClosure
  let H : Submonoid G :=
    { carrier := {g | ∀ v ∈ W, π g v ∈ W}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh v hv
        exact (show π g (π h v) = π (g * h) v by rw [map_mul, ContinuousLinearMap.mul_apply]) ▸
          hg _ (hh _ hv) }
  have hH : (H : Set G) ∈ 𝓝 1 := by
    apply invariant_curves_mem_nhds (E := E)
    intro X γ hγ0 hγ t v hv
    have himage : (fun w => π (γ t) w) '' (U : Set V) ⊆ (W : Set V) := by
      rintro _ ⟨w, hw, rfl⟩
      exact analytic_curve_mem_closed π U hU X γ hγ0 hγ (fun u hu => ha u hu X γ hγ0 hγ) w hw t
    exact (closure_minimal himage (Submodule.isClosed_topologicalClosure U))
      (image_closure_subset_closure_image (π (γ t)).continuous ⟨v, hv, rfl⟩)
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  let J : Subgroup G :=
    { carrier := {g | g ∈ H ∧ g⁻¹ ∈ H}
      one_mem' := by simp
      inv_mem' := fun hg => ⟨hg.2, by simpa only [inv_inv] using hg.1⟩
      mul_mem' := fun hg hh => ⟨H.mul_mem hg.1 hh.1, by
        rw [mul_inv_rev]
        exact H.mul_mem hh.2 hg.2⟩ }
  have hh : ∀ᶠ g : G in 𝓝 1, g ∈ H := hH
  have hinv : ∀ᶠ g : G in 𝓝 1, g⁻¹ ∈ H := by
    have hc : ContinuousAt (fun g : G => g⁻¹) 1 := continuous_inv.continuousAt
    apply hc.eventually
    change ∀ᶠ y : G in 𝓝 ((1 : G)⁻¹), y ∈ H
    rw [inv_one]
    exact hh
  have hj : (J : Set G) ∈ 𝓝 1 := hh.and hinv
  have hopen := J.isOpen_of_mem_nhds hj
  have htop := IsClopen.eq_univ ⟨J.isClosed_of_isOpen hopen, hopen⟩ ⟨1, J.one_mem⟩
  intro g v hv
  have hg : g ∈ J := by
    change g ∈ (J : Set G)
    rw [htop]
    exact mem_univ g
  exact hg.1 v hv

theorem solve [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [Finite (Subgroup.center G)] [CompleteSpace V]
    (hs : IsSemisimpleLieGroup (E := E) (G := G))
    (K : Subgroup G) (hK : IsMaximalCompact K) (π : BoundedRepresentation G V)
    (hc : ∀ v : V, Continuous (fun g => π g v))
    (ha : Admissible ((underlyingRepresentation π).comp K.subtype)) :
    TopologicallyIrreducible (underlyingRepresentation π) ↔ KFiniteSimple (E := E) π K := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let ρ := (underlyingRepresentation π).comp K.subtype
  let πK : BoundedRepresentation K V := π.comp K.subtype
  have hcK : ∀ v : V, Continuous (fun k => πK k v) := fun v => (hc v).comp continuous_subtype_val
  have han := admissible_kfinite_analytic hs K hK π hc ha
  change TopologicallyIrreducible (underlyingRepresentation π) ↔
    kFinite ρ ≠ ⊥ ∧ ∀ W : Subrepresentation ρ, W.toSubmodule ≤ kFinite ρ →
      (∀ v ∈ (W : Set V), orbitDiff (E := E) π v ∧ ∀ X, orbitDeriv (E := E) π v X ∈ W) →
      W.toSubmodule = ⊥ ∨ W.toSubmodule = kFinite ρ
  have hbot : IsClosed ((⊥ : Submodule ℂ V) : Set V) := by
    exact (isClosed_singleton : IsClosed ({(0 : V)} : Set V))
  constructor
  · rintro ⟨hV, hirr⟩
    letI := hV
    have hdn : Dense (kFinite ρ : Set V) := kfinite_dense πK hcK
    refine ⟨?_, ?_⟩
    · intro h
      rw [h] at hdn
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have he := hdn v
      rw [hbot.closure_eq] at he
      exact hv ((Submodule.mem_bot ℂ).mp he)
    · intro U hU hder
      let W : Subrepresentation (underlyingRepresentation π) :=
        ⟨U.toSubmodule.topologicalClosure, fun g v hv =>
          closure_invariant π U.toSubmodule hder (fun x hx => (han x (hU hx)).2) g v hv⟩
      rcases hirr W (Submodule.isClosed_topologicalClosure _) with hw | hw
      · left
        apply le_antisymm _ bot_le
        have hle := Submodule.le_topologicalClosure U.toSubmodule
        change U.toSubmodule ≤ W.toSubmodule at hle
        rwa [hw] at hle
      · right
        apply dense_subrep_eq_kfinite πK hcK ha U hU
        rw [dense_iff_closure_eq]
        exact congrArg (fun Z : Subrepresentation (underlyingRepresentation π) => (Z : Set V)) hw
  · rintro ⟨hVK, hsimp⟩
    obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVK
    refine ⟨⟨⟨v, 0, hv⟩⟩, ?_⟩
    intro W hW
    let WK : Subrepresentation ρ := ⟨W.toSubmodule, fun g _ h => W.apply_mem_toSubmodule g h⟩
    let U := WK ⊓ kfiniteSubrep ρ
    have hd := closed_subrep_kfinite_closure K π hc W hW
    change closure (U : Set V) = (W : Set V) at hd
    have hstab : ∀ x ∈ (U : Set V), orbitDiff (E := E) π x ∧
        ∀ X, orbitDeriv (E := E) π x X ∈ U := by
      intro x hx
      have hdiff := (han x hx.2).1
      refine ⟨hdiff, fun X => ⟨?_, ?_⟩⟩
      · exact orbit_deriv_mem_closed π W.toSubmodule hW x hdiff
          (fun g => W.apply_mem_toSubmodule g hx.1) X
      · exact orbit_deriv_mem_kfinite K π (fun y hy => (han y hy).1) x hx.2 X
    rcases hsimp U inf_le_right hstab with he | he
    · left
      apply SetLike.coe_injective
      have hcl : (U : Set V) = ((⊥ : Submodule ℂ V) : Set V) :=
        congrArg (fun Z : Submodule ℂ V => (Z : Set V)) he
      rw [hcl, hbot.closure_eq] at hd
      exact hd.symm
    · right
      apply SetLike.coe_injective
      have hcl : (U : Set V) = (kFinite ρ : Set V) :=
        congrArg (fun Z : Submodule ℂ V => (Z : Set V)) he
      have hdK : Dense (kFinite ρ : Set V) := kfinite_dense πK hcK
      rw [hcl, hdK.closure_eq] at hd
      exact hd.symm

end OMA.Mo301799

theorem OMA.solution : type_of% @OMA.S_mo_301799.main := by
  intro G V _ _ _ E _ _ _ _ _ _ _ _ _ _ _ hs K hK π hc ha
  exact OMA.Mo301799.solve hs K hK π hc ha
