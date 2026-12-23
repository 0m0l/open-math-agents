/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), statement commit 38d6ff9be6ba8d01a0c8c67198cd55b51810cad1, based on the MathOverflow question by JaSch (https://mathoverflow.net/questions/451218).
Proof adapted from Evan Smith (@evnsnclr), lefttosolve2/open-math-agents PR #228269.
Source: https://github.com/evnsnclr/open-math-agents/blob/4b858cf3795fe42540505e70a183decbca73aa3a/proofs/mo-451218.lean
Source commit: 4b858cf3795fe42540505e70a183decbca73aa3a
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_451218

/-
Crux. For every finite-dimensional real normed space E, every Hausdorff Lie
group G modeled on E, every Banach space V over an RCLike field 𝕜 with
compatible real scalar action, and every homomorphism ρ from G to the
continuous 𝕜-linear endomorphisms of V with jointly continuous evaluation,
there exists a family A of maps V → V∞ with the following properties.
For every T ∈ A, T is continuous from the norm topology to the topology of
all orbit derivatives at the identity. For every invariant 𝕜-submodule W
closed in V, every T ∈ A and every v ∈ W, T v belongs to W. For every
invariant 𝕜-submodule W ≤ V∞ closed in the orbit-derivative topology, every
T ∈ A and every v ∈ W, T v belongs to W. For every v ∈ V, v is in the
norm closure of {T v | T ∈ A}. For every v ∈ V∞, v is in the
orbit-derivative closure of {T v | T ∈ A}.
The maps are averages against nonnegative smooth compactly supported
functions of Haar integral one, with arbitrarily small supports.
-/

open OMA.S_mo_451218
open scoped Manifold ContDiff Topology Pointwise
open Set Filter MeasureTheory TopologicalSpace Function

section

variable {𝕜 E G V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

private abbrev SM (ρ : G →* V →L[𝕜] V) := smoothVectors (E := E) ρ

private noncomputable abbrev jet (ρ : G →* V →L[𝕜] V) (n : ℕ) (v : V) :=
  iteratedFDeriv ℝ n (fun x : E => ρ ((chartAt E (1 : G)).symm x) v)
    (chartAt E (1 : G) (1 : G))

private theorem smooth_val_continuous (ρ : G →* V →L[𝕜] V) :
    @Continuous (SM (E := E) ρ) V (smoothTopology (E := E) ρ) _
      Subtype.val := by
  let := smoothTopology (E := E) ρ
  have hj : Continuous (fun v : SM (E := E) ρ => jet (E := E) ρ 0 v) := by
    exact continuous_iff_le_induced.mpr (iInf_le _ 0)
  have hh := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) V Fin.elim0 :
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) V →L[ℝ] V).continuous
  have h := hh.comp hj
  have he : (fun v : SM (E := E) ρ => (jet (E := E) ρ 0 v) Fin.elim0) =
      Subtype.val := by
    funext v
    simp [iteratedFDeriv_zero_apply,
      (chartAt E (1 : G)).left_inv (mem_chart_source E (1 : G))]
  rw [← he]
  exact h

private theorem smooth_invariant [LieGroup 𝓘(ℝ, E) ∞ G]
    (ρ : G →* V →L[𝕜] V) (g : G) (v : V) (hv : v ∈ SM (E := E) ρ) :
    ρ g v ∈ SM (E := E) ρ := by
  change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun h => ρ h v) at hv
  have hm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun h : G => h * g) :=
    contMDiff_id.mul (contMDiff_const (c := g))
  change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun h => ρ h (ρ g v))
  simpa only [Function.comp_def, map_mul, mul_apply_eq_comp] using hv.comp hm

private theorem chart_orbit [LieGroup 𝓘(ℝ, E) ∞ G]
    (ρ : G →* V →L[𝕜] V) (v : SM (E := E) ρ) :
    ContDiffAt ℝ ∞ (fun x : E => ρ ((chartAt E (1 : G)).symm x) (v : V))
      (chartAt E (1 : G) (1 : G)) := by
  let c := chartAt E (1 : G)
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g : G => ρ g (v : V)) := v.property
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_chart_symm
  exact (hv.comp_contMDiffOn hc).contDiffOn.contDiffAt
    (c.open_target.mem_nhds (c.map_source (mem_chart_source E (1 : G))))

private noncomputable def jetLinear [LieGroup 𝓘(ℝ, E) ∞ G] (ρ : G →* V →L[𝕜] V) (n : ℕ) :
    (SM (E := E) ρ).restrictScalars ℝ →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n => E) V where
  toFun v := jet (E := E) ρ n v
  map_add' v w := by
    have hv := (chart_orbit ρ v).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    have hw := (chart_orbit ρ w).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    have he : (fun x : E => ρ ((chartAt E (1 : G)).symm x) (↑v + ↑w)) =
        (fun x : E => ρ ((chartAt E (1 : G)).symm x) (v : V)) +
        (fun x : E => ρ ((chartAt E (1 : G)).symm x) (w : V)) := by
      funext x
      exact map_add _ _ _
    simpa only [jet, Submodule.coe_add, he] using iteratedFDeriv_add_apply hv hw
  map_smul' r v := by
    have hv := (chart_orbit ρ v).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    have he : (fun x : E => ρ ((chartAt E (1 : G)).symm x) (r • (v : V))) =
        r • (fun x : E => ρ ((chartAt E (1 : G)).symm x) (v : V)) := by
      funext x
      exact ((ρ ((chartAt E (1 : G)).symm x)).restrictScalars ℝ).map_smul r v
    simpa only [jet, Submodule.coe_smul, RingHom.id_apply, he] using
      iteratedFDeriv_const_smul_apply (a := r) hv

private noncomputable def finiteJets [LieGroup 𝓘(ℝ, E) ∞ G]
    (ρ : G →* V →L[𝕜] V) (N : ℕ) : (SM (E := E) ρ).restrictScalars ℝ →ₗ[ℝ]
      (∀ i : Fin (N+1), ContinuousMultilinearMap ℝ (fun _ : Fin i.val => E) V) :=
  LinearMap.pi fun i => jetLinear ρ i

private theorem tendsto_smooth_iff {ι : Type*} (l : Filter ι) (ρ : G →* V →L[𝕜] V)
    (u : ι → SM (E := E) ρ) (z : SM (E := E) ρ) :
    letI := smoothTopology (E := E) ρ
    Tendsto u l (𝓝 z) ↔ ∀ n : ℕ, Tendsto (fun i => jet (E := E) ρ n (u i)) l
      (𝓝 (jet (E := E) ρ n z)) := by
  let := smoothTopology (E := E) ρ
  change Tendsto u l (@nhds _ (⨅ n : ℕ, TopologicalSpace.induced
    (fun v : SM (E := E) ρ => jet (E := E) ρ n v) _) z) ↔ _
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

private theorem smooth_mem_of_finiteJets
    [LieGroup 𝓘(ℝ, E) ∞ G] (ρ : G →* V →L[𝕜] V) (W : Submodule 𝕜 V)
    (z : SM (E := E) ρ)
    (hW : @IsClosed (SM (E := E) ρ) (smoothTopology (E := E) ρ)
      (Subtype.val ⁻¹' (W : Set V)))
    (hz : ∀ N : ℕ, finiteJets ρ N z ∈ closure
      ((finiteJets ρ N) '' {u | (u : V) ∈ W})) : (z : V) ∈ W := by
  classical
  let := smoothTopology (E := E) ρ
  have ha (N : ℕ) : ∃ u : SM (E := E) ρ, (u : V) ∈ W ∧
      dist (finiteJets ρ N z) (finiteJets ρ N u) < 1 / ((N : ℝ) + 1) := by
    obtain ⟨_, ⟨u, hu, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hz N) (1 / ((N : ℝ) + 1)) (by positivity)
    exact ⟨u, hu, hd⟩
  choose u hu hdist using ha
  have ht : Tendsto u atTop (𝓝 z) := (tendsto_smooth_iff atTop ρ u z).mpr (by
    intro n
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨a, ha⟩ := exists_nat_gt (1 / ε)
    refine ⟨max a n, fun N hN => ?_⟩
    have hn : n ≤ N := le_trans (le_max_right a n) hN
    let i : Fin (N+1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have hh : dist ((finiteJets ρ N z) i) ((finiteJets ρ N (u N)) i) ≤
        dist (finiteJets ρ N z) (finiteJets ρ N (u N)) :=
      dist_le_pi_dist _ _ i
    rw [dist_comm]
    change dist ((finiteJets ρ N z) i) ((finiteJets ρ N (u N)) i) < ε
    have hAN : (a : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left a n) hN
    have hInv : 1 / ((N : ℝ) + 1) < ε := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)).mpr
      have h : 1 < (a : ℝ) * ε := (div_lt_iff₀ hε).mp ha
      nlinarith
    exact hh.trans_lt ((hdist N).trans hInv))
  exact hW.mem_of_tendsto ht (Eventually.of_forall hu)

end

private theorem iterated_slice
    {E B F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E × B → F} {s : Set (E × B)} (hs : IsOpen s) (hH : ContDiffOn ℝ ∞ H s)
    {x : E} {y : B} (hxy : (x,y) ∈ s) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => H (z,y)) x =
      (iteratedFDeriv ℝ n H (x,y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E B) := by
  let L := ContinuousLinearMap.inl ℝ E B
  let τ := fun p : E × B => p + (0, y)
  have hτ : ContDiff ℝ ∞ τ := contDiff_id.add contDiff_const
  have ho : IsOpen (τ ⁻¹' s) := hs.preimage hτ.continuous
  have hos : IsOpen (L ⁻¹' (τ ⁻¹' s)) := ho.preimage L.continuous
  have hx : L x ∈ τ ⁻¹' s := by simpa [L, τ] using hxy
  have hHτ : ContDiffOn ℝ ∞ (H ∘ τ) (τ ⁻¹' s) :=
    hH.comp hτ.contDiffOn (mapsTo_preimage _ _)
  have h := L.iteratedFDerivWithin_comp_right hHτ ho.uniqueDiffOn hos.uniqueDiffOn hx
    (i := n) (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  rw [iteratedFDerivWithin_of_isOpen n hos (show x ∈ L ⁻¹' (τ ⁻¹' s) from hx),
    iteratedFDerivWithin_of_isOpen n ho hx] at h
  have hτeq := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := H) n (0, y) (x, 0)
  simpa [L, τ, Function.comp_def, hτeq] using h

private theorem manifold_slice
    {E B M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace M] [ChartedSpace B M]
    [IsManifold 𝓘(ℝ, B) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) (f : E → M → F)
    (hf : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, B)) 𝓘(ℝ, F) ∞
      (fun p : E × M => f p.1 p.2) (s ×ˢ univ)) :
    (∀ a, ContDiffOn ℝ ∞ (f · a) s) ∧
      ∀ n : ℕ, ContinuousOn (fun p : E × M => iteratedFDeriv ℝ n (f · p.2) p.1)
        (s ×ˢ univ) := by
  constructor
  · intro a
    have ha : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, B)) ∞ (fun x : E => (x,a)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hf.comp ha.contMDiffOn fun _ hx => ⟨hx, mem_univ a⟩).contDiffOn
  · intro n p hp
    let c := chartAt B p.2
    let U := s ×ˢ c.target
    let H : E × B → F := fun q => f q.1 (c.symm q.2)
    have hU : IsOpen U := hs.prod c.open_target
    have hchart : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    have hcoord : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, B))
        (𝓘(ℝ, E).prod 𝓘(ℝ, B)) ∞
        (fun q : E × B => (q.1, c.symm q.2)) U :=
      contMDiff_fst.contMDiffOn.prodMk
        (hchart.comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)
    have hH : ContDiffOn ℝ ∞ H U := by
      have hh := hf.comp hcoord (fun q hq => ⟨hq.1, mem_univ _⟩)
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
      exact hh.contDiffOn
    have hD : ContinuousOn (iteratedFDeriv ℝ n H) U :=
      (hH.continuousOn_iteratedFDerivWithin (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) hU.uniqueDiffOn).congr
        (fun _ hq => (iteratedFDerivWithin_of_isOpen n hU hq).symm)
    have hm : MapsTo (fun q : E × M => (q.1, c q.2)) (s ×ˢ c.source) U :=
      fun q hq => ⟨hq.1, c.map_source hq.2⟩
    have hcoord' : ContinuousOn (fun q : E × M => (q.1, c q.2)) (s ×ˢ c.source) :=
      continuous_fst.continuousOn.prodMk
        (c.continuousOn.comp continuous_snd.continuousOn fun _ hq => hq.2)
    have hcomp := (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := F)
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ E B)).continuous
    have Hc := hcomp.comp_continuousOn (hD.comp hcoord' hm)
    have He : ContinuousOn (fun q : E × M => iteratedFDeriv ℝ n (f · q.2) q.1)
        (s ×ˢ c.source) := by
      refine Hc.congr fun q hq => ?_
      have hh := iterated_slice hU hH (hm hq) n
      simpa [H, c.left_inv hq.2, Function.comp_def] using hh
    exact (He.continuousAt ((hs.prod c.open_source).mem_nhds
      ⟨hp.1, mem_chart_source B p.2⟩)).continuousWithinAt

-- Compact support supplies a common integrable majorant at each derivative order.
private theorem compact_integral_taylor
    {E F A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    {s : Set E} (hs : IsOpen s) {K : Set A} (hK : IsCompact K)
    (f : E → A → F) (hf : ∀ a, ContDiffOn ℝ ∞ (f · a) s)
    (hc : ∀ n : ℕ, ContinuousOn
      (fun p : E × A => iteratedFDeriv ℝ n (f · p.2) p.1) (s ×ˢ univ))
    (hz : ∀ x ∈ s, ∀ a ∉ K, f x a = 0) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, f x a ∂μ) s ∧
      ∀ n : ℕ, ∀ x ∈ s, iteratedFDeriv ℝ n (fun x => ∫ a, f x a ∂μ) x =
        ∫ a, iteratedFDeriv ℝ n (f · a) x ∂μ := by
  let D (n : ℕ) (x : E) (a : A) := iteratedFDeriv ℝ n (f · a) x
  have hDzero (n : ℕ) (x : E) (hx : x ∈ s) (a : A) (ha : a ∉ K) : D n x a = 0 := by
    have he : (f · a) =ᶠ[𝓝 x] (fun _ => (0 : F)) :=
      Filter.mem_of_superset (hs.mem_nhds hx) fun y hy => hz y hy a ha
    simpa [D] using ((he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds)
  have hDint (n : ℕ) (x : E) (hx : x ∈ s) : Integrable (D n x) μ := by
    have h : Continuous (D n x) := by
      rw [← continuousOn_univ]
      exact (hc n).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun a _ => ⟨hx, mem_univ a⟩)
    exact h.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun a ha => by
        by_contra han
        exact ha (hDzero n x hx a han))
  let P (x : E) (n : ℕ) := ∫ a, D n x a ∂μ
  have hP : HasFTaylorSeriesUpToOn ∞ (fun x => ∫ a, f x a ∂μ) P s := by
    apply (hasFTaylorSeriesUpToOn_top_iff' le_rfl).mpr
    constructor
    · intro x hx
      let L0 := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv
      change L0 (∫ a, D 0 x a ∂μ) = _
      rw [← L0.integral_comp_comm]
      simp [D, L0, iteratedFDeriv_zero_eq_comp]
    · intro n x hx
      let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).toContinuousLinearEquiv
      change HasFDerivWithinAt (fun y => ∫ a, D n y a ∂μ) (L (∫ a, D (n+1) x a ∂μ)) s x
      have he := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
        (E := ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => E) F)
        (Fₗ := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
        L.toContinuousLinearMap (hDint (n+1) x hx)
      change (∫ a, L (D (n+1) x a) ∂μ) = L (∫ a, D (n+1) x a ∂μ) at he
      rw [← he]
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
      have hball : Metric.closedBall x (ε / 2) ⊆ s := fun y hy =>
        hεs (Metric.closedBall_subset_ball (by linarith) hy)
      have hb : Metric.ball x (ε / 2) ⊆ s :=
        Metric.ball_subset_closedBall.trans hball
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x (ε/2)).prod hK).exists_bound_of_continuousOn
        ((hc (n+1)).mono (fun p hp => ⟨hball hp.1, mem_univ p.2⟩))
      refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F' := fun y a => L (D (n+1) y a)) (Metric.ball_mem_nhds x (by positivity : 0 < ε / 2))
        (Filter.mem_of_superset (Metric.ball_mem_nhds x (by positivity : 0 < ε / 2))
          fun y hy => (hDint n y (hb hy)).aestronglyMeasurable)
        (hDint n x hx) (L.continuous.comp_aestronglyMeasurable (hDint (n+1) x hx).aestronglyMeasurable)
        (bound := K.indicator fun _ => C) ?_ ?_ ?_).hasFDerivWithinAt
      · exact Eventually.of_forall fun a y hy => by
          change ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F)
            (D (n+1) y a)‖ ≤ K.indicator (fun _ => C) a
          rw [LinearIsometryEquiv.norm_map]
          by_cases ha : a ∈ K
          · simpa [indicator_of_mem ha, D] using hC (y, a) ⟨Metric.ball_subset_closedBall hy, ha⟩
          · simp [indicator_of_notMem ha, hDzero (n+1) y (hb hy) a ha]
      · exact (integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator hK.isClosed.measurableSet
      · refine Eventually.of_forall fun a y hy => ?_
        have hca := (hf a).contDiffAt (hs.mem_nhds (hb hy))
        have hd := hca.differentiableAt_iteratedFDeriv (m := n) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
        change HasFDerivAt (iteratedFDeriv ℝ n (f · a))
          (fderiv ℝ (iteratedFDeriv ℝ n (f · a)) y) y
        exact hd.hasFDerivAt
  refine ⟨hP.contDiffOn, fun n x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n hs hx]
  exact (hP.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) hs.uniqueDiffOn hx).symm

private theorem continuous_compact_integral
    {X G F : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) (f : X × G → F) (hf : Continuous f)
    (hz : ∀ x g, g ∉ K → f (x,g) = 0) :
    Continuous (fun x => ∫ g, f (x,g) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hf.comp (continuous_const.prodMk (continuous_id (X := G)))).continuousOn
  have hloc : ∀ᶠ y in 𝓝 x, ∀ g ∈ K, ‖f (y,g)‖ < C + 1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro g hg
    exact hf.norm.continuousAt.eventually_lt continuousAt_const
      ((hC g hg).trans_lt (lt_add_one C))
  have hi (y : X) : Integrable (fun g => f (y,g)) μ :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun g hg => by
        by_contra hgn
        exact hg (hz y g hgn))
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => C + 1))
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
    (hloc.mono fun y hy => Eventually.of_forall fun g => ?_)
    ((integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator hK.isClosed.measurableSet)
    (Eventually.of_forall fun g => (hf.comp (continuous_id.prodMk continuous_const)).continuousAt)
  by_cases hg : g ∈ K
  · simpa [indicator_of_mem hg] using (hy g hg).le
  · simp [indicator_of_notMem hg, hz y g hg]

private theorem integral_mem_closed_submodule
    {G F : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (P : Submodule ℝ F)
    (hP : IsClosed (P : Set F)) {f : G → F} (hf : Continuous f)
    (hK : HasCompactSupport f) (hmem : ∀ g, f g ∈ P) : (∫ g, f g ∂μ) ∈ P := by
  let : CompleteSpace P := hP.completeSpace_coe
  let f' : G → P := fun g => ⟨f g, hmem g⟩
  have hf' : Continuous f' := hf.subtype_mk _
  have hsup : support f' = support f := by
    ext g
    simp [Function.mem_support, f', Subtype.ext_iff]
  have hK' : HasCompactSupport f' := by
    simpa only [HasCompactSupport, tsupport, hsup] using hK
  have he := P.subtypeL.integral_comp_comm (hf'.integrable_of_hasCompactSupport (μ := μ) hK')
  change (∫ g, f g ∂μ) = (↑(∫ g, f' g ∂μ) : F) at he
  rw [he]
  exact Subtype.property _

private theorem tendsto_averaged
    {I G F : Type*} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (l : Filter I) (c : G) (φ : I → G → ℝ)
    (hφ : ∀ i, Continuous (φ i)) (hK : ∀ i, HasCompactSupport (φ i))
    (hpos : ∀ i g, 0 ≤ φ i g)
    (hone : ∀ i, (∫ g, φ i g ∂μ) = 1)
    (hsmall : Tendsto (fun i => tsupport (φ i)) l (𝓝 c).smallSets)
    (f : G → F) (hf : Continuous f) :
    Tendsto (fun i => ∫ g, φ i g • f g ∂μ) l (𝓝 (f c)) := by
  refine Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε hε => ?_
  have hn : {g | ‖f g - f c‖ < ε/2} ∈ 𝓝 c := by
    apply (hf.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
    simpa using (half_pos hε)
  filter_upwards [tendsto_smallSets_iff.mp hsmall _ hn] with i hi
  have hint : Integrable (φ i) μ := (hφ i).integrable_of_hasCompactSupport (hK i)
  have hfint : Integrable (fun g => φ i g • f g) μ :=
    ((hφ i).smul hf).integrable_of_hasCompactSupport (hK i).smul_right
  have hconst : Integrable (fun g => φ i g • f c) μ :=
    ((hφ i).smul continuous_const).integrable_of_hasCompactSupport (hK i).smul_right
  have he : (∫ g, φ i g • f g ∂μ) - f c = ∫ g, φ i g • (f g - f c) ∂μ := by
    simp_rw [smul_sub]
    rw [integral_sub hfint hconst, integral_smul_const, hone, one_smul]
  change dist (∫ g, φ i g • f g ∂μ) (f c) < ε
  rw [dist_eq_norm, he]
  refine (norm_integral_le_of_norm_le (hint.const_mul (ε/2))
    (Eventually.of_forall fun g => ?_)).trans_lt ?_
  · rw [norm_smul, Real.norm_of_nonneg (hpos i g), mul_comm (ε / 2)]
    by_cases hg : φ i g = 0
    · simp [hg]
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hi (subset_tsupport _ hg))) (hpos i g)
  · rw [integral_const_mul, hone, mul_one]
    linarith
private theorem manifold_integral
    {E B F V G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace G] [T2Space G] [ChartedSpace B G] [IsManifold 𝓘(ℝ, B) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {s : Set E} (hs : IsOpen s) {K : Set G} (hK : IsCompact K)
    (q : E → G → F)
    (hq : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, B)) 𝓘(ℝ, F) ∞
      (fun p : E × G => q p.1 p.2) (s ×ˢ univ))
    (L : G → F →L[ℝ] V) (hL : Continuous L)
    (hz : ∀ x ∈ s, ∀ g ∉ K, L g (q x g) = 0) :
    ContDiffOn ℝ ∞ (fun x => ∫ g, L g (q x g) ∂μ) s ∧
      ∀ n : ℕ, ∀ x ∈ s, iteratedFDeriv ℝ n (fun x => ∫ g, L g (q x g) ∂μ) x =
        ∫ g, (L g).compContinuousMultilinearMap (iteratedFDeriv ℝ n (q · g) x) ∂μ := by
  obtain ⟨hslice, hjet⟩ := manifold_slice hs q hq
  have he (n : ℕ) (x : E) (hx : x ∈ s) (g : G) :
      iteratedFDeriv ℝ n (fun y => L g (q y g)) x =
      (L g).compContinuousMultilinearMap (iteratedFDeriv ℝ n (q · g) x) := by
    exact (L g).iteratedFDeriv_comp_left ((hslice g).contDiffAt (hs.mem_nhds hx))
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have hD (n : ℕ) : ContinuousOn
      (fun p : E × G => iteratedFDeriv ℝ n (fun y => L p.2 (q y p.2)) p.1)
      (s ×ˢ univ) := by
    have h := (ContinuousLinearMap.compContinuousMultilinearMapL
      ℝ (fun _ : Fin n => E) F V).continuous.comp
        (show Continuous (fun p : E × G => L p.2) from hL.comp continuous_snd)
    have h' := h.continuousOn (s := s ×ˢ (univ : Set G))
    exact (h'.clm_apply (hjet n)).congr fun p hp => he n p.1 hp.1 p.2
  obtain ⟨hsm, h⟩ := compact_integral_taylor μ hs hK (fun x g => L g (q x g))
    (fun g => (L g).contDiff.comp_contDiffOn (hslice g)) hD hz
  exact ⟨hsm, fun n x hx => (h n x hx).trans (integral_congr_ae (Eventually.of_forall (he n x hx)))⟩


section

variable {𝕜 E G V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [FiniteDimensional ℝ E] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompleteSpace V]
  [MeasurableSpace G] [BorelSpace G]

private noncomputable def orbitAverage (μ : Measure G) (φ : G → ℝ)
    (ρ : G →* V →L[𝕜] V) (v : V) : V :=
  ∫ g, φ g • ρ g v ∂μ

omit [T2Space G] in private theorem average_translate (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [Measure.IsMulLeftInvariant μ] [MeasurableMul G] {φ : G → ℝ}
    (hc : Continuous φ) (hK : HasCompactSupport φ)
    (ρ : G →* V →L[𝕜] V) (hρ : Continuous (fun p : G × V => ρ p.1 p.2))
    (v : V) (h : G) :
    ρ h (orbitAverage μ φ ρ v) = ∫ g, φ (h⁻¹ * g) • ρ g v ∂μ := by
  have horbit : Continuous (fun g : G => ρ g v) :=
    hρ.comp (continuous_id.prodMk continuous_const)
  have hint : Integrable (fun g : G => φ g • ρ g v) μ :=
    (hc.smul horbit).integrable_of_hasCompactSupport hK.smul_right
  change (ρ h).restrictScalars ℝ (∫ g, φ g • ρ g v ∂μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hint,
    ← integral_mul_left_eq_self (fun g => φ (h⁻¹ * g) • ρ g v) h]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    simp

omit [FiniteDimensional ℝ E] [T2Space G] [CompleteSpace V] [MeasurableSpace G] [BorelSpace G] in private theorem smooth_of_chart_orbit
    (ρ : G →* V →L[𝕜] V) (v : V)
    (hc : ContDiffAt ℝ ∞ (fun x : E => ρ ((chartAt E (1 : G)).symm x) v)
      (chartAt E (1 : G) (1 : G))) :
    v ∈ smoothVectors (E := E) ρ := by
  let c := chartAt E (1 : G)
  have hsource : (1 : G) ∈ c.source := mem_chart_source E (1 : G)
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (1 : G) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hsource)
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g v) (1 : G) := by
    apply (hc.contMDiffAt.comp (1 : G) hchart).congr_of_eventuallyEq
    exact Filter.mem_of_superset (c.open_source.mem_nhds hsource) fun g hg => by
      change ρ g v = ρ (c.symm (c g)) v
      rw [c.left_inv hg]
  change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g v)
  intro g
  have hshift : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun h : G => g⁻¹ * h) :=
    (contMDiff_const (c := g⁻¹)).mul contMDiff_id
  have ht : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun h : G => ρ (g⁻¹ * h) v) g :=
    (show ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun h => ρ h v) (g⁻¹ * g) by
      simpa using h1).comp g hshift.contMDiffAt
  simpa [Function.comp_def, ← mul_apply_eq_comp, ← map_mul] using
    ((ρ g).restrictScalars ℝ).contMDiff.contMDiffAt.comp g ht

private noncomputable abbrev kernelJet (φ : G → ℝ) (n : ℕ) (g : G) :=
  iteratedFDeriv ℝ n (fun x : E => φ (((chartAt E (1 : G)).symm x)⁻¹ * g)) (chartAt E 1 (1 : G))

private theorem average_chart (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [Measure.IsMulLeftInvariant μ] [MeasurableMul G] {φ : G → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) (hK : HasCompactSupport φ)
    (ρ : G →* V →L[𝕜] V) (hρ : Continuous (fun p : G × V => ρ p.1 p.2)) :
    ∃ K : Set G, IsCompact K ∧
      (∀ n : ℕ, Continuous (kernelJet (E := E) φ n) ∧
        ∀ g ∉ K, kernelJet (E := E) φ n g = 0) ∧
      ∀ v : V, orbitAverage μ φ ρ v ∈ smoothVectors (E := E) ρ ∧
        ∀ n : ℕ, jet (E := E) ρ n (orbitAverage μ φ ρ v) =
          ∫ g, (ContinuousLinearMap.toSpanSingleton ℝ (ρ g v)).compContinuousMultilinearMap
            (kernelJet (E := E) φ n g) ∂μ := by
  let c := chartAt E (1 : G)
  let x₀ := c 1
  let q : E → G → ℝ := fun x g => φ ((c.symm x)⁻¹ * g)
  have hx₀ : x₀ ∈ c.target := c.map_source (mem_chart_source E (1 : G))
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds hx₀)
  let s := Metric.ball x₀ (ε/2)
  let B := Metric.closedBall x₀ (ε/2)
  have hBt : B ⊆ c.target := fun y hy =>
    hεt (Metric.closedBall_subset_ball (by linarith) hy)
  have hsB : s ⊆ B := Metric.ball_subset_closedBall
  let K := (c.symm '' B) * tsupport φ
  let : ContinuousMul G := continuousMul_of_contMDiffMul 𝓘(ℝ, E) ∞
  have hK' : IsCompact K :=
    ((isCompact_closedBall x₀ (ε/2)).image_of_continuousOn (c.symm.continuousOn.mono hBt)).mul hK
  have hq : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : E × G => q p.1 p.2) (s ×ˢ univ) := by
    have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact hφ.comp_contMDiffOn
      ((hc.comp contMDiff_fst.contMDiffOn (fun _ hp => hBt (hsB hp.1))).inv.mul
        contMDiff_snd.contMDiffOn)
  have hqzero : ∀ x ∈ s, ∀ g ∉ K, q x g = 0 := by
    intro x hx g hg
    by_contra hn
    have hm := subset_tsupport φ (show (c.symm x)⁻¹ * g ∈ support φ from hn)
    exact hg (mem_mul.mpr ⟨c.symm x, mem_image_of_mem _ (hsB hx),
      (c.symm x)⁻¹ * g, hm, by simp⟩)
  have hx : x₀ ∈ s := Metric.mem_ball_self (by positivity)
  obtain ⟨_, hD⟩ := manifold_slice Metric.isOpen_ball q hq
  refine ⟨K, hK', fun n => ⟨?_, ?_⟩, fun v => ?_⟩
  · rw [← continuousOn_univ]
    exact (hD n).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun g _ => ⟨hx, mem_univ g⟩)
  · intro g hg
    have he : (q · g) =ᶠ[𝓝 x₀] (fun _ => (0 : ℝ)) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) fun x hx' => hqzero x hx' g hg
    simpa [kernelJet, q, x₀, c] using (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  · let L : G → ℝ →L[ℝ] V := fun g => ContinuousLinearMap.toSpanSingleton ℝ (ρ g v)
    have hL : Continuous L :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).continuous.comp
        (hρ.comp (continuous_id.prodMk continuous_const))
    obtain ⟨hsm, hj⟩ := manifold_integral μ Metric.isOpen_ball hK' q hq L hL
      (fun x hx g hg => by rw [hqzero x hx g hg, map_zero])
    have he : (fun x => ρ (c.symm x) (orbitAverage μ φ ρ v)) =
        (fun x => ∫ g, L g (q x g) ∂μ) := by
      funext x
      exact average_translate μ hφ.continuous hK ρ hρ v (c.symm x)
    refine ⟨smooth_of_chart_orbit ρ _ ?_, fun n => ?_⟩
    · rw [he]
      exact hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    · unfold jet
      rw [he]
      exact hj n x₀ hx

end
section

variable {𝕜 E G V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [FiniteDimensional ℝ E] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompleteSpace V]
  [MeasurableSpace G] [BorelSpace G]

private abbrev smoothTranslate (ρ : G →* V →L[𝕜] V) (v : SM (E := E) ρ) (g : G) :
    SM (E := E) ρ :=
  ⟨ρ g v, smooth_invariant ρ g v v.property⟩

private theorem average_smooth_jets (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {φ : G → ℝ} (hφ : Continuous φ) (hK : HasCompactSupport φ)
    (ρ : G →* V →L[𝕜] V) (v : SM (E := E) ρ) :
    (∀ n : ℕ, Continuous (fun g => jet (E := E) ρ n (ρ g (v : V)))) ∧
      ∀ n : ℕ, jet (E := E) ρ n (orbitAverage μ φ ρ v) =
        ∫ g, φ g • jet (E := E) ρ n (ρ g (v : V)) ∂μ := by
  let c := chartAt E (1 : G)
  let q : E → G → V := fun x g => ρ (c.symm x * g) v
  have horbit : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g : G => ρ g (v : V)) := v.property
  have hq : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞
      (fun p : E × G => q p.1 p.2) (c.target ×ˢ univ) := by
    have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact horbit.comp_contMDiffOn
      ((hc.comp contMDiff_fst.contMDiffOn (fun _ hp => hp.1)).mul contMDiff_snd.contMDiffOn)
  have hx : c 1 ∈ c.target := c.map_source (mem_chart_source E (1 : G))
  have hqj (n : ℕ) (g : G) : iteratedFDeriv ℝ n (q · g) (c 1) =
      jet (E := E) ρ n (ρ g (v : V)) := by
    simp [q, jet, c]
  obtain ⟨_, hD⟩ := manifold_slice c.open_target q hq
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [← continuousOn_univ]
    exact ((hD n).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun g _ => ⟨hx, mem_univ g⟩)).congr (fun g _ => (hqj n g).symm)
  · let L : G → V →L[ℝ] V := fun g => φ g • ContinuousLinearMap.id ℝ V
    have hL : Continuous L := hφ.smul continuous_const
    obtain ⟨_, hj⟩ := manifold_integral μ c.open_target hK q hq L hL
      (fun x _ g hg => by simp [L, image_eq_zero_of_notMem_tsupport hg])
    have he : (fun x => ρ (c.symm x) (orbitAverage μ φ ρ v)) =
        (fun x => ∫ g, L g (q x g) ∂μ) := by
      funext x
      have hi : Integrable (fun g => φ g • ρ g (v : V)) μ :=
        (hφ.smul horbit.continuous).integrable_of_hasCompactSupport hK.smul_right
      change (ρ (c.symm x)).restrictScalars ℝ (∫ g, φ g • ρ g (v : V) ∂μ) = _
      rw [← ContinuousLinearMap.integral_comp_comm _ hi]
      apply integral_congr_ae
      exact Eventually.of_forall fun g => by simp [q, L]
    unfold jet
    rw [he, hj n (c 1) hx]
    apply integral_congr_ae
    exact Eventually.of_forall fun g => by
      change (L g).compContinuousMultilinearMap (iteratedFDeriv ℝ n (q · g) (c 1)) =
        φ g • jet (E := E) ρ n (ρ g (v : V))
      rw [hqj n g]
      ext d
      rfl

omit [T2Space G] in private theorem average_mem_norm_closed (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {φ : G → ℝ} (hφ : Continuous φ) (hK : HasCompactSupport φ)
    (ρ : G →* V →L[𝕜] V) (hρ : Continuous (fun p : G × V => ρ p.1 p.2))
    (W : Submodule 𝕜 V) (hW : ∀ g v, v ∈ W → ρ g v ∈ W)
    (hclosed : IsClosed (W : Set V)) (v : V) (hv : v ∈ W) :
    orbitAverage μ φ ρ v ∈ W := by
  let P := W.restrictScalars ℝ
  exact integral_mem_closed_submodule μ P hclosed
    (hφ.smul (hρ.comp (continuous_id.prodMk continuous_const))) hK.smul_right
    (fun g => P.smul_mem (φ g) (hW g v hv))

private theorem average_mem_smooth_closed (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {φ : G → ℝ} (hφ : Continuous φ) (hK : HasCompactSupport φ)
    (ρ : G →* V →L[𝕜] V)
    (W : Submodule 𝕜 V) (hWS : W ≤ SM (E := E) ρ)
    (hW : ∀ g v, v ∈ W → ρ g v ∈ W)
    (hclosed : @IsClosed (SM (E := E) ρ) (smoothTopology (E := E) ρ)
      (Subtype.val ⁻¹' (W : Set V))) (v : V) (hv : v ∈ W)
    (hz : orbitAverage μ φ ρ v ∈ SM (E := E) ρ) :
    orbitAverage μ φ ρ v ∈ W := by
  let u : SM (E := E) ρ := ⟨v, hWS hv⟩
  let z : SM (E := E) ρ := ⟨orbitAverage μ φ ρ v, hz⟩
  obtain ⟨hcont, hj⟩ := average_smooth_jets μ hφ hK ρ u
  apply smooth_mem_of_finiteJets ρ W z hclosed
  intro N
  let J := finiteJets (E := E) ρ N
  let A : Submodule ℝ ((SM (E := E) ρ).restrictScalars ℝ) :=
    (W.restrictScalars ℝ).comap ((SM (E := E) ρ).restrictScalars ℝ).subtype
  -- Integrate in the closed submodule of the finite product of derivative spaces.
  let P := (A.map J).topologicalClosure
  let f := fun g => φ g • J (smoothTranslate ρ u g)
  have hfc : Continuous f :=
    hφ.smul (continuous_pi fun i => hcont i)
  have hfs : HasCompactSupport f := hK.smul_right
  have hmem (g : G) : f g ∈ P :=
    P.smul_mem _ (Submodule.le_topologicalClosure _ ⟨smoothTranslate ρ u g, hW g v hv, rfl⟩)
  have hi := integral_mem_closed_submodule μ P (Submodule.isClosed_topologicalClosure _) hfc hfs hmem
  have he : (∫ g, f g ∂μ) = J z := by
    funext i
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin (N+1) =>
      ContinuousMultilinearMap ℝ (fun _ : Fin i.val => E) V) i
    change L (∫ g, f g ∂μ) = _
    rw [← L.integral_comp_comm (hfc.integrable_of_hasCompactSupport hfs)]
    exact (hj i).symm
  rwa [he] at hi

end

section

variable {𝕜 E G V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

private theorem averaging_family
    [FiniteDimensional ℝ E] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompleteSpace V]
    (ρ : G →* V →L[𝕜] V) (hρ : Continuous (fun p : G × V => ρ p.1 p.2)) :
    letI := smoothTopology (E := E) ρ
    ∃ A : Set (V → SM (E := E) ρ),
      (∀ T ∈ A, Continuous T) ∧
      (∀ W : Submodule 𝕜 V, (∀ g v, v ∈ W → ρ g v ∈ W) →
        IsClosed (W : Set V) → ∀ T ∈ A, ∀ v ∈ W, (T v : V) ∈ W) ∧
      (∀ W : Submodule 𝕜 V, W ≤ SM (E := E) ρ →
        (∀ g v, v ∈ W → ρ g v ∈ W) →
        IsClosed ((Subtype.val : SM (E := E) ρ → V) ⁻¹' (W : Set V)) →
        ∀ T ∈ A, ∀ v ∈ W, (T v : V) ∈ W) ∧
      (∀ v : V, v ∈ closure ((fun T : V → SM (E := E) ρ => (T v : V)) '' A)) ∧
      (∀ v : SM (E := E) ρ, v ∈ closure ((fun T : V → SM (E := E) ρ => T v) '' A)) := by
  classical
  let := smoothTopology (E := E) ρ
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : MeasurableMul G :=
    ⟨fun g => (continuous_const.mul continuous_id).measurable,
      fun g => (continuous_id.mul continuous_const).measurable⟩
  let μ : Measure G := Measure.haar
  let B := SmoothBumpFunction 𝓘(ℝ, E) (1 : G)
  let m (b : B) := ∫ g, b g ∂μ
  let φ (b : B) (g : G) := (m b)⁻¹ * b g
  have hm (b : B) : 0 < m b :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := (1 : G))
      b.hasCompactSupport (fun g => b.nonneg) (by rw [b.eq_one]; exact one_ne_zero)
  have hφ (b : B) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ b) :=
    contMDiff_const.mul b.contMDiff
  have hφs (b : B) : tsupport (φ b) ⊆ tsupport b :=
    tsupport_mul_subset_right (f := fun _ => (m b)⁻¹) (g := (b : G → ℝ))
  have hK (b : B) : HasCompactSupport (φ b) :=
    b.hasCompactSupport.of_isClosed_subset isClosed_closure (hφs b)
  have hpos (b : B) (g : G) : 0 ≤ φ b g := mul_nonneg (inv_nonneg.mpr (hm b).le) b.nonneg
  have hone (b : B) : (∫ g, φ b g ∂μ) = 1 := by
    simp only [φ, integral_const_mul]
    exact inv_mul_cancel₀ (hm b).ne'
  have hreg (b : B) := average_chart μ (hφ b) (hK b) ρ hρ
  have hsm (b : B) (v : V) : orbitAverage μ (φ b) ρ v ∈ SM (E := E) ρ := by
    obtain ⟨_, _, _, h⟩ := hreg b
    exact (h v).1
  let T (b : B) (v : V) : SM (E := E) ρ := ⟨orbitAverage μ (φ b) ρ v, hsm b v⟩
  -- This filter expresses that the supports eventually lie in every identity neighborhood.
  let l : Filter B := comap (fun b : B => tsupport b) (𝓝 (1 : G)).smallSets
  have hbas := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (1 : G)).smallSets
  let : NeBot l := by
    apply (hbas.comap (fun b : B => tsupport b)).neBot_iff.mpr
    intro b _
    exact ⟨b, Subset.rfl⟩
  have ht : Tendsto (fun b : B => tsupport (φ b)) l (𝓝 (1 : G)).smallSets :=
    tendsto_smallSets_iff.mpr fun U hU =>
      (tendsto_smallSets_iff.mp (show Tendsto (fun b : B => tsupport b) l
        (𝓝 (1 : G)).smallSets from map_comap_le) U hU).mono fun b hb => (hφs b).trans hb
  refine ⟨range T, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    apply continuous_iInf_rng.mpr
    intro n
    apply continuous_induced_rng.mpr
    obtain ⟨K, hKc, hD, h⟩ := hreg b
    let D := kernelJet (E := E) (φ b) n
    let L (p : V × G) : ℝ →L[ℝ] V := ContinuousLinearMap.toSpanSingleton ℝ (ρ p.2 p.1)
    have hL : Continuous L :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).continuous.comp
        (hρ.comp (continuous_snd.prodMk continuous_fst))
    have hfc : Continuous (fun p : V × G => (L p).compContinuousMultilinearMap (D p.2)) :=
      ((ContinuousLinearMap.compContinuousMultilinearMapL
        ℝ (fun _ : Fin n => E) ℝ V).continuous.comp hL).clm_apply
          ((hD n).1.comp continuous_snd)
    have hc := continuous_compact_integral μ hKc _ hfc
      (fun v g hg => by
        change (L (v,g)).compContinuousMultilinearMap (D g) = 0
        rw [show D g = 0 from (hD n).2 g hg]
        ext d
        simp)
    exact hc.congr fun v => ((h v).2 n).symm
  · rintro W hW hc _ ⟨b, rfl⟩ v hv
    exact average_mem_norm_closed μ (hφ b).continuous (hK b) ρ hρ W hW hc v hv
  · rintro W hWS hW hc _ ⟨b, rfl⟩ v hv
    exact average_mem_smooth_closed μ (hφ b).continuous (hK b) ρ W hWS hW hc v hv (hsm b v)
  · intro v
    have horbit : Continuous (fun g : G => ρ g v) :=
      hρ.comp (continuous_id.prodMk continuous_const)
    have hv := tendsto_averaged μ l (1 : G) φ (fun b => (hφ b).continuous) hK hpos hone ht
      (fun g => ρ g v) horbit
    have hv' : Tendsto (fun b => (T b v : V)) l (𝓝 v) := by
      simpa only [T, orbitAverage, map_one, one_apply_eq_self] using hv
    exact mem_closure_of_tendsto hv' (Eventually.of_forall fun b => ⟨T b, mem_range_self b, rfl⟩)
  · intro v
    have hv : Tendsto (fun b => T b v) l (𝓝 v) :=
      (tendsto_smooth_iff l ρ (fun b => T b v) v).mpr (by
        intro n
        let f := fun g : G => jet (E := E) ρ n (ρ g (v : V))
        have hf : Continuous f := (average_smooth_jets μ continuous_zero
          (HasCompactSupport.of_support_subset_isCompact isCompact_empty (by
            simp : support (fun _ : G => (0 : ℝ)) ⊆ ∅)) ρ v).1 n
        have H := tendsto_averaged μ l (1 : G) φ (fun b => (hφ b).continuous) hK hpos hone ht f hf
        have He : (fun b => jet (E := E) ρ n (T b v)) = (fun b => ∫ g, φ b g • f g ∂μ) :=
          funext fun b => (average_smooth_jets μ (hφ b).continuous (hK b) ρ v).2 n
        rw [He]
        simpa [f, map_one] using H)
    exact mem_closure_of_tendsto hv (Eventually.of_forall fun b => ⟨T b, mem_range_self b, rfl⟩)

end

theorem OMA.solution : type_of% @OMA.S_mo_451218.main := by
  intro 𝕜 E G V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ
  let S := SM (E := E) ρ
  let := smoothTopology (E := E) ρ
  rcases averaging_family (E := E) ρ hρ with ⟨A, hcont, hnorm, hsmooth, hdense, happrox⟩
  constructor
  · intro hirr W hWS hW hWclosed
    let C := W.topologicalClosure
    have hWC : W ≤ C := W.le_topologicalClosure
    have hCclosed : IsClosed (C : Set V) := W.isClosed_topologicalClosure
    have hCinv : ∀ g v, v ∈ C → ρ g v ∈ C := by
      intro g v hv
      exact closure_mono (image_subset_iff.mpr (hW g))
        (image_closure_subset_closure_image (ρ g).continuous ⟨v, hv, rfl⟩)
    have hCclosed' : IsClosed ((Subtype.val : (⊤ : Submodule 𝕜 V) → V) ⁻¹' (C : Set V)) :=
      hCclosed.preimage continuous_subtype_val
    rcases hirr C le_top hCinv hCclosed' with hC | hC
    · exact Or.inl (le_bot_iff.mp (hC ▸ hWC))
    · right
      apply le_antisymm hWS
      intro v hv
      let u : S := ⟨v, hv⟩
      apply hWclosed.closure_subset_iff.mpr ?_ (happrox u)
      intro z hz
      obtain ⟨T, hTA, rfl⟩ := hz
      have hTv : IsClosed ((T : V → S) ⁻¹'
          ((Subtype.val : S → V) ⁻¹' (W : Set V))) := hWclosed.preimage (hcont T hTA)
      exact hTv.closure_subset_iff.mpr (fun w hw => hsmooth W hWS hW hWclosed T hTA w hw)
        (show v ∈ C from hC ▸ Submodule.mem_top)
  · intro hirr W _ hW hWclosed
    have hWclosed' : IsClosed (W : Set V) := by
      have hh : Continuous (fun v : V => (⟨v, Submodule.mem_top⟩ : (⊤ : Submodule 𝕜 V))) :=
        continuous_id.subtype_mk _
      exact hWclosed.preimage hh
    let U := W ⊓ S
    have hUinv : ∀ g v, v ∈ U → ρ g v ∈ U :=
      fun g v hv => ⟨hW g v hv.1, smooth_invariant ρ g v hv.2⟩
    have hUclosed : IsClosed ((Subtype.val : S → V) ⁻¹' (U : Set V)) := by
      have he : (Subtype.val : S → V) ⁻¹' (U : Set V) =
          (Subtype.val : S → V) ⁻¹' (W : Set V) := by
        ext v
        exact ⟨fun h => h.1, fun h => ⟨h, v.property⟩⟩
      rw [he]
      exact hWclosed'.preimage (smooth_val_continuous ρ)
    have hUapprox : ∀ v ∈ W, v ∈ closure (U : Set V) := by
      intro v hv
      apply closure_mono _ (hdense v)
      rintro _ ⟨T, hTA, rfl⟩
      exact ⟨hnorm W hW hWclosed' T hTA v hv, (T v).property⟩
    rcases hirr U inf_le_right hUinv hUclosed with hU | hU
    · left
      apply le_bot_iff.mp
      intro v hv
      simpa [U, hU] using hUapprox v hv
    · right
      apply le_antisymm le_top
      intro v _
      apply hWclosed'.closure_subset_iff.mpr _ (hdense v)
      rintro _ ⟨T, _, rfl⟩
      have h : (T v : V) ∈ S := (T v).property
      have hu : (T v : V) ∈ U := hU ▸ h
      exact hu.1

