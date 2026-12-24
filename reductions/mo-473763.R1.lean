import OMAStatements.S_mo_473763

noncomputable section

section

open scoped Manifold ContDiff Bundle Topology ENNReal Classical
open Metric Set Filter
namespace TaghaviUniverseAudit

/- Adapted from lefttosolve2/open-math-agents PR #24487 (Apache-2.0).
The proof uses a second-countable model space and the intrinsic Riemannian emetric. -/
private lemma small_of_countable {α : Type*} [Countable α] : Small.{0} α :=
  small_of_injective (Countable.exists_injective_nat α).choose_spec

private lemma small_of_secondCountable_t2 {α : Type*} [TopologicalSpace α] [T2Space α]
    [SecondCountableTopology α] : Small.{0} α := by
  let b := TopologicalSpace.countableBasis α
  have hb_cnt : b.Countable := TopologicalSpace.countable_countableBasis α
  have hb_basis : TopologicalSpace.IsTopologicalBasis b :=
    TopologicalSpace.isBasis_countableBasis α
  have : Countable b := hb_cnt.to_subtype
  have : Small.{0} b := small_of_countable
  let f : α → Set b := fun x => {u : b | x ∈ u.1}
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hopen : IsOpen ({y}ᶜ : Set α) := isClosed_singleton.isOpen_compl
    obtain ⟨u, hub, hxu, huy⟩ := hb_basis.isOpen_iff.mp hopen x hne
    have hmem : (⟨u, hub⟩ : b) ∈ f x := hxu
    rw [hxy] at hmem
    exact huy hmem rfl
  exact small_of_injective hf

private lemma small_of_connected_locally_second_countable {H X : Type*}
    [TopologicalSpace H] [SecondCountableTopology H] [EMetricSpace X]
    [ConnectedSpace X] [ChartedSpace H X] :
    Small.{0} X := by
  let P (x : X) (r : ℝ) : Prop :=
    0 ≤ r ∧ r ≤ 1 ∧ SecondCountableTopology (Metric.eball x (ENNReal.ofReal r))
  let rad (x : X) : ℝ := sSup {r : ℝ | P x r}
  have hP_bdd (x : X) : BddAbove {r : ℝ | P x r} := ⟨1, fun r hr => hr.2.1⟩
  have hP_pos (x : X) : ∃ r₀ : ℝ, 0 < r₀ ∧ P x r₀ := by
    have hmem : (chartAt H x).source ∈ 𝓝 x :=
      chart_source_mem_nhds H x
    obtain ⟨ε, hε_pos, hε_sub⟩ := EMetric.mem_nhds_iff.mp hmem
    obtain ⟨r, -, hr_pos_e, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε_pos
    have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr_pos_e
    let r₀ : ℝ := min 1 r
    have hr₀_pos : 0 < r₀ := lt_min zero_lt_one hr_pos
    have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
    have hsub : Metric.eball x (ENNReal.ofReal r₀) ⊆
        (chartAt H x).source := by
      refine (Metric.eball_subset_eball ?_).trans hε_sub
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hr_lt.le
    let f : Metric.eball x (ENNReal.ofReal r₀) → H :=
      fun y => chartAt H x y.1
    have hf_ind : Topology.IsInducing f := by
      have h1 : Topology.IsInducing
          (fun y : (chartAt H x).source =>
            chartAt H x y.1) :=
        ((chartAt H x).isOpenEmbedding_restrict).isInducing
      have h2 : Topology.IsInducing (Set.inclusion hsub) :=
        (Topology.IsEmbedding.inclusion hsub).isInducing
      exact h1.comp h2
    have hsc : SecondCountableTopology (Metric.eball x (ENNReal.ofReal r₀)) :=
      hf_ind.secondCountableTopology
    exact ⟨r₀, hr₀_pos, hr₀_pos.le, hr₀_le1, hsc⟩
  have hrad_pos (x : X) : 0 < rad x := by
    obtain ⟨r₀, hr₀_pos, hr₀P⟩ := hP_pos x
    exact hr₀_pos.trans_le (le_csSup (hP_bdd x) hr₀P)
  have hP_mono (x : X) {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hP2 : P x r₂) : P x r₁ := by
    refine ⟨h1, h12.trans hP2.2.1, ?_⟩
    have hsub : Metric.eball x (ENNReal.ofReal r₁) ⊆ Metric.eball x (ENNReal.ofReal r₂) :=
      Metric.eball_subset_eball (ENNReal.ofReal_le_ofReal h12)
    have : SecondCountableTopology (Metric.eball x (ENNReal.ofReal r₂)) := hP2.2.2
    exact (Topology.IsEmbedding.inclusion hsub).isInducing.secondCountableTopology
  let B (x : X) : Set X := Metric.eball x (ENNReal.ofReal (rad x / 2))
  have hB_sc (x : X) : SecondCountableTopology (B x) := by
    have hlt : rad x / 2 < rad x := half_lt_self (hrad_pos x)
    obtain ⟨r₀, -, hr₀P⟩ := hP_pos x
    obtain ⟨r, hrP, hr_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀P⟩ hlt
    exact (hP_mono x (by linarith [hrad_pos x]) hr_gt.le hrP).2.2
  have hB_dense (x : X) :
      ∃ D : Set X, D ⊆ B x ∧ D.Countable ∧
        ∀ W : Set X, IsOpen W → (W ∩ B x).Nonempty → (D ∩ W).Nonempty := by
    have : SecondCountableTopology (B x) := hB_sc x
    obtain ⟨t, ht_cnt, ht_dense⟩ := TopologicalSpace.exists_countable_dense (B x)
    refine ⟨Subtype.val '' t, Subtype.coe_image_subset _ _, ht_cnt.image _, ?_⟩
    intro W hW ⟨w, hwW, hwB⟩
    have hW_open : IsOpen (Subtype.val ⁻¹' W : Set (B x)) :=
      hW.preimage continuous_subtype_val
    obtain ⟨⟨z, hzB⟩, hzt, hzW⟩ :=
      ht_dense.exists_mem_open hW_open ⟨⟨w, hwB⟩, hwW⟩
    exact ⟨z, ⟨⟨z, hzB⟩, hzt, rfl⟩, hzW⟩
  choose D hD_sub hD_cnt hD_dense using hB_dense
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let C : ℕ → Set X := Nat.rec {x₀} (fun _ s => s ∪ ⋃ x ∈ s, D x)
  have hC_cnt (k : ℕ) : (C k).Countable := by
    induction k with
    | zero => exact Set.countable_singleton x₀
    | succ k ih => exact ih.union (ih.biUnion fun x _ => hD_cnt x)
  let Cinf : Set X := ⋃ k : ℕ, C k
  have hCinf_cnt : Cinf.Countable := Set.countable_iUnion hC_cnt
  let U : Set X := ⋃ x ∈ Cinf, B x
  have hU_open : IsOpen U :=
    isOpen_biUnion fun x _ => Metric.isOpen_eball
  have hU_ne : U.Nonempty := by
    refine ⟨x₀, Set.mem_biUnion (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton x₀⟩) ?_⟩
    exact Metric.mem_eball_self (ENNReal.ofReal_pos.mpr (half_pos (hrad_pos x₀)))
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    let W : Set X := Metric.eball y (ENNReal.ofReal (rad y / 4))
    have hW_open : IsOpen W := Metric.isOpen_eball
    have hyW : y ∈ W :=
      Metric.mem_eball_self (ENNReal.ofReal_pos.mpr (by linarith [hrad_pos y]))
    obtain ⟨u, huW, huU⟩ := mem_closure_iff.mp hy W hW_open hyW
    obtain ⟨x, hxCinf, huBx⟩ := Set.mem_iUnion₂.mp huU
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxCinf
    obtain ⟨z, hzDx, hzW⟩ := hD_dense x W hW_open ⟨u, huW, huBx⟩
    have hzCinf : z ∈ Cinf := by
      refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩
      exact Set.mem_biUnion hxk hzDx
    have hzy : edist z y < ENNReal.ofReal (rad y / 4) := Metric.mem_eball.mp hzW
    have hlt34 : 3 * rad y / 4 < rad y := by linarith [hrad_pos y]
    obtain ⟨r₀, -, hr₀P⟩ := hP_pos y
    obtain ⟨r, hrP, hr_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀P⟩ hlt34
    let r' : ℝ := r - rad y / 4
    have hr'_gt : rad y / 2 < r' := by dsimp [r']; linarith
    have hr'_pos : 0 < r' := by linarith [hrad_pos y]
    have hr'_le1 : r' ≤ 1 := by dsimp [r']; linarith [hrP.2.1, hrad_pos y]
    have hball_sub : Metric.eball z (ENNReal.ofReal r') ⊆ Metric.eball y (ENNReal.ofReal r) := by
      intro w hw
      have hwz : edist w z < ENNReal.ofReal r' := Metric.mem_eball.mp hw
      have htri : edist w y ≤ edist w z + edist z y := edist_triangle w z y
      have hsum : edist w z + edist z y < ENNReal.ofReal r' + ENNReal.ofReal (rad y / 4) :=
        ENNReal.add_lt_add hwz hzy
      have heq : ENNReal.ofReal r' + ENNReal.ofReal (rad y / 4) = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add hr'_pos.le (by linarith [hrad_pos y])]
        congr 1; dsimp [r']; ring
      rw [heq] at hsum
      exact lt_of_le_of_lt htri hsum
    have hPz : P z r' := by
      refine ⟨hr'_pos.le, hr'_le1, ?_⟩
      have : SecondCountableTopology (Metric.eball y (ENNReal.ofReal r)) := hrP.2.2
      exact (Topology.IsEmbedding.inclusion hball_sub).isInducing.secondCountableTopology
    have hrad_z : r' ≤ rad z := le_csSup (hP_bdd z) hPz
    have hyBz : y ∈ B z := by
      have h1 : edist y z < ENNReal.ofReal (rad y / 4) := by rwa [edist_comm]
      have h2 : ENNReal.ofReal (rad y / 4) < ENNReal.ofReal (rad z / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (half_pos (hrad_pos z))).mpr (by linarith)
      exact lt_trans h1 h2
    exact Set.mem_biUnion hzCinf hyBz
  have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ hU_ne
  have : Countable Cinf := hCinf_cnt.to_subtype
  have hCinf_small : Small.{0} Cinf := small_of_countable
  have hB_small : ∀ x : X, x ∈ Cinf → Small.{0} (B x) := by
    intro x _
    have : SecondCountableTopology (B x) := hB_sc x
    exact small_of_secondCountable_t2
  have hU_small : Small.{0} U :=
    @small_biUnion.{0} _ _ Cinf hCinf_small (fun x _ => B x) hB_small
  rw [hU_univ] at hU_small
  exact small_of_surjective (f := fun x : (Set.univ : Set X) => x.1)
    (fun x => ⟨⟨x, Set.mem_univ x⟩, rfl⟩)


theorem small_of_connected_riemannian_manifold
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    Small.{0} E ∧ Small.{0} H ∧ Small.{0} M := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  letI : SecondCountableTopology E := e.toHomeomorph.isInducing.secondCountableTopology
  letI : SecondCountableTopology H := I.toHomeomorph.isInducing.secondCountableTopology
  letI : LocallyCompactSpace E := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    obtain ⟨g, hg, hinner⟩ :=
      (inferInstance : IsContMDiffRiemannianBundle I ∞ E
        (fun x : M => TangentSpace I x)).exists_contMDiff
    exact ⟨g, hg.continuous, hinner⟩
  have hConnected : ConnectedSpace M := inferInstance
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  letI : ConnectedSpace M := hConnected
  refine ⟨small_of_injective e.injective, ?_, ?_⟩
  · exact small_of_injective (e.injective.comp I.toHomeomorph.injective)
  · exact small_of_connected_locally_second_countable (H := H)

end TaghaviUniverseAudit

end

section

open scoped Manifold ContDiff Topology
open Set Filter

namespace TaghaviTransport

/-- Transfer a boundaryless atlas along homeomorphisms of its base and its model.
Both coordinate identities hold on the entire types, including off the chart domains. -/
theorem exists_transported_atlas
    {E W H N N0 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace N0] (L : E ≃L[ℝ] W) (b : N0 ≃ₜ N) :
    ∃ cs : ChartedSpace W N0, letI := cs
      IsManifold (𝓘(ℝ, W)) ∞ N0 ∧
      (∀ x y : N0, extChartAt (𝓘(ℝ, W)) x y = L (extChartAt I (b x) (b y))) ∧
      (∀ (x : N0) (v : W), (extChartAt (𝓘(ℝ, W)) x).symm v =
        b.symm ((extChartAt I (b x)).symm (L.symm v))) ∧
      (∀ x y : N0, y ∈ (extChartAt (𝓘(ℝ, W)) x).source ↔
        b y ∈ (extChartAt I (b x)).source) := by
  let m := I.toHomeomorph.trans L.toHomeomorph
  let T (c : OpenPartialHomeomorph N H) : OpenPartialHomeomorph N0 W :=
    (b.toOpenPartialHomeomorph.trans c).trans m.toOpenPartialHomeomorph
  let cs : ChartedSpace W N0 :=
    { atlas := T '' atlas H N
      chartAt := fun x => T (chartAt H (b x))
      mem_chart_source := fun x => by simp [T]
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas H (b x), rfl⟩ }
  refine ⟨cs, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  case refine_2 =>
    intro x y
    rw [extChartAt_source, extChartAt_source]
    change y ∈ (T (chartAt H (b x))).source ↔ b y ∈ (chartAt H (b x)).source
    simp [T]
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ]
  have h := ((contDiffGroupoid ∞ I).compatible hc hd).1
  change ContDiffOn ℝ ∞ (I ∘ (c.symm.trans d) ∘ I.symm)
    (I.symm ⁻¹' (c.symm.trans d).source ∩ range I) at h
  have maps : MapsTo L.symm ((T c).symm.trans (T d)).source
      (I.symm ⁻¹' (c.symm.trans d).source ∩ range I) := by
    intro w hw
    refine ⟨?_, I.range_eq_univ.symm ▸ mem_univ _⟩
    simpa [T, m, ModelWithCorners.toHomeomorph] using hw
  refine (L.contDiff.comp_contDiffOn (h.comp L.symm.contDiff.contDiffOn maps)).congr ?_
  intro w _
  simp [T, m, ModelWithCorners.toHomeomorph, Function.comp_def]

/-- A fixed linear coordinate formula determines smoothness and the full tangent map. -/
theorem regular_of_linear_chart_formula
    {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] (J : ModelWithCorners ℝ E' H')
    [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H' M']
    (f : M → M') (hf : Continuous f) (P : E →L[ℝ] E')
    (h : ∀ x y, extChartAt J (f x) (f y) = P (extChartAt I x y)) :
    ContMDiff I J ∞ f ∧ ∀ x, mfderiv I J f x = P := by
  have eq_near (x : M) : writtenInExtChartAt I J x f =ᶠ[𝓝 (extChartAt I x x)] P := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    change extChartAt J (f x) (f ((extChartAt I x).symm z)) = P z
    rw [h, (extChartAt I x).right_inv hz]
  have hs : ContMDiff I J ∞ f := by
    intro x
    exact contMDiffAt_iff.mpr ⟨hf.continuousAt,
      (P.contDiff.contDiffAt.congr_of_eventuallyEq (eq_near x)).contDiffWithinAt⟩
  refine ⟨hs, fun x => ?_⟩
  have hd := (hs x).mdifferentiableAt (by simp)
  simp only [mfderiv, hd, ↓reduceIte, I.range_eq_univ, fderivWithin_univ]
  rw [(eq_near x).fderiv_eq, P.fderiv]

end TaghaviTransport

end

section

open Bundle FiberBundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Bundle Topology

namespace TaghaviMetricTransport

variable {E W H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ W K}
  [IsManifold I ∞ M] [IsManifold J ∞ N]

set_option synthInstance.maxHeartbeats 80000 in
/-- Comparison of the inner products in transported tangent coordinates. -/
theorem exists_transported_metric
    (e : N ≃ₜ M) (L : W ≃L[ℝ] E)
    (he : ContMDiff J I ∞ e)
    (hsource : ∀ a x : N, x ∈ (extChartAt J a).source ↔ e x ∈ (extChartAt I (e a)).source)
    (htriv : ∀ a x : N, x ∈ (extChartAt J a).source → ∀ u : W,
      L ((trivializationAt W (TangentSpace J) a).symmL ℝ x u) =
      (trivializationAt E (TangentSpace I) (e a)).symmL ℝ (e x) (L u))
    [g : RiemannianBundle (fun x : M => TangentSpace I x)]
    [hSmooth : IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    ∃ r : RiemannianBundle (fun x : N => TangentSpace J x),
      letI := r
      IsContMDiffRiemannianBundle J ∞ W (fun x : N => TangentSpace J x) ∧
        ∀ (x : N) (u v : TangentSpace J x),
          inner ℝ u v = g.g.inner (e x) (L u) (L v) := by
  let B : (E →L[ℝ] E →L[ℝ] ℝ) ≃L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ) :=
    L.symm.arrowCongr (L.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  have hB (A : E →L[ℝ] E →L[ℝ] ℝ) (u v : W) : B A u v = A (L u) (L v) := by
    simp [B]
  obtain ⟨gX, hgX, hInner⟩ := hSmooth.exists_contMDiff
  let gN (x : N) : TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ :=
    B (gX (e x))
  have hSmoothN : ContMDiff J (J.prod 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ)) ∞
      (fun x : N => TotalSpace.mk' (W →L[ℝ] W →L[ℝ] ℝ) x (gN x)) := by
    intro a
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hgChart := ((contMDiffAt_hom_bundle _).mp (hgX (e a))).2
    let pre : (E →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ) :=
      L.toContinuousLinearMap.precomp ℝ
    have hPre : ContMDiffAt J 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ)) ∞
        (fun _ : N => pre) a := contMDiffAt_const
    have hL : ContMDiffAt J 𝓘(ℝ, W →L[ℝ] E) ∞
        (fun _ : N => L.toContinuousLinearMap) a := contMDiffAt_const
    have hcomp := hPre.clm_comp ((hgChart.comp a (he a)).clm_comp hL)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds K a] with x hx
    have hx' : e x ∈ (chartAt H (e a)).source := by
      simpa only [extChartAt_source] using
        (hsource a x).mp (by simpa only [extChartAt_source] using hx)
    have hN : x ∈ (trivializationAt W (TangentSpace J) a).baseSet := hx
    have hM : e x ∈ (trivializationAt E (TangentSpace I) (e a)).baseSet := hx'
    symm
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun p : M => TangentSpace I p →L[ℝ] ℝ) (e a) (e x) (e a) (e x) (gX (e x)) (L u) (L v) =
        inCoordinates W (TangentSpace J) (W →L[ℝ] ℝ)
          (fun p : N => TangentSpace J p →L[ℝ] ℝ) a x a x (gN x) u v
    rw [inCoordinates_apply_eq₂ hM hM (by simp), inCoordinates_apply_eq₂ hN hN (by simp)]
    simp
    have hu := htriv a x (by simpa only [extChartAt_source] using hx) u
    have hv := htriv a x (by simpa only [extChartAt_source] using hx) v
    have hh := (congrArg₂ (fun s t : E => gX (e x) s t) hu.symm hv.symm).trans
      (hB (gX (e x))
        ((trivializationAt W (TangentSpace J) a).symmL ℝ x u)
        ((trivializationAt W (TangentSpace J) a).symmL ℝ x v)).symm
    simpa only [gN, Trivialization.symmL_apply (R := ℝ) _ hN,
      Trivialization.symmL_apply (R := ℝ) _ hM] using! hh
  have hpair (x : N) (u v : TangentSpace J x) :
      gN x u v = g.g.inner (e x) (L u) (L v) :=
    (hB _ _ _).trans (hInner (e x) (L u) (L v)).symm
  let m : ContMDiffRiemannianMetric J ∞ W (fun x : N => TangentSpace J x) :=
    { inner := gN
      symm := fun x u v => (hpair x u v).trans ((g.g.symm (e x) (L u) (L v)).trans (hpair x v u).symm)
      pos := fun x u hu => (hpair x u u).symm ▸ g.g.pos (e x) (L u) (by
        intro heq
        apply hu
        exact L.injective (heq.trans (L.map_zero).symm))
      isVonNBounded := by
        intro x
        have hOld := g.g.isVonNBounded (e x)
        change Bornology.IsVonNBounded ℝ {v : E | g.g.inner (e x) v v < 1} at hOld
        change Bornology.IsVonNBounded ℝ {v : W | gN x v v < 1}
        rw [NormedSpace.isVonNBounded_iff] at hOld ⊢
        convert L.antilipschitz.isBounded_preimage hOld using 1
        ext u
        change gN x u u < 1 ↔ g.g.inner (e x) (L u) (L u) < 1
        exact Iff.of_eq (congrArg (fun r : ℝ => r < 1)
          (hpair x (show TangentSpace J x from u) (show TangentSpace J x from u)))
      contMDiff := hSmoothN }
  let r : RiemannianBundle (fun x : N => TangentSpace J x) := ⟨m.toRiemannianMetric⟩
  let _ := r
  refine ⟨r, ?_, ?_⟩
  · exact ⟨gN, hSmoothN, fun _ _ _ => rfl⟩
  · intro x u v
    exact (hB _ _ _).trans (hInner (e x) (L u) (L v)).symm

end TaghaviMetricTransport

end

section

open _root_ renaming TangentSpace → Tan
open _root_ renaming NormedAddCommGroup → NormedAdd
open _root_ renaming NormedSpace → NSpace
open _root_ renaming ModelWithCorners → CornerModel
open _root_ renaming T2Space → Hausdorff
open _root_ renaming TopologicalSpace → TopSpace
open _root_ renaming FiniteDimensional → FinDim
open _root_ renaming IsContMDiffRiemannianBundle → SmoothMetric
open _root_ renaming Bundle.RiemannianBundle → MetricBundle
open _root_ renaming EuclideanSpace → Euclidean
open _root_ renaming MDifferentiableAt → MfDiffAt
open _root_ renaming HasFDerivAt → HasFDeriv
open _root_ renaming DifferentiableAt → DiffAt
open _root_ renaming ContinuousAt → ContAt
open _root_ renaming Module.finrank → finRank
open _root_ renaming ContinuousLinearMap.id → clId
open _root_ renaming ContinuousLinearMap.ext → clExt
open _root_ renaming ContinuousMap.const → cConst
open _root_ renaming FiniteDimensional.complete → finComplete
open _root_ renaming Ring.inverse → ringInv
open _root_ renaming Filter.Eventually.of_forall → always
open _root_ renaming Function.comp_apply → compApply

namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
variable [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem mdifferentiableAt_inner_vector {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    MDiffAt (fun p => inner ℝ (X p) (Y p)) q := by
  exact @MDifferentiableAt.inner_bundle
    E _ _ H _ I M _ _ E _ _ (fun x : M => Tan I x) _
    (fun x => inferInstance) (fun x => inferInstance) _ _
    E _ _ H _ I M _ _ _ (fun x : M => x) X Y q hX hY
theorem koszul_tensorial_right {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : MDiffAt (T% Y) q) :
    TensorialAt I E (fun Z => koszul I X Y Z q) q where
  smul {f Z} hf hZ := by
    letI : CompleteSpace E := finComplete ℝ E
    have hYZ : MDiffAt (fun p => inner ℝ (Y p) (Z p)) q := mdifferentiableAt_inner_vector I hY hZ
    have hZX : MDiffAt (fun p => inner ℝ (Z p) (X p)) q := mdifferentiableAt_inner_vector I hZ hX
    simp only [koszul, Pi.smul_apply', real_inner_smul_right, real_inner_smul_left, smul_eq_mul]
    rw [mvfderiv_fun_mul hf hYZ, mvfderiv_fun_mul hf hZX,
      mlieBracket_smul_right hf hZ, mlieBracket_smul_left hf hZ]
    simp only [map_smul, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm (Z q) (X q)]
    ring
  add {Z W} hZ hW := by
    letI : CompleteSpace E := finComplete ℝ E
    have hYZ : MDiffAt (fun p => inner ℝ (Y p) (Z p)) q := mdifferentiableAt_inner_vector I hY hZ
    have hYW : MDiffAt (fun p => inner ℝ (Y p) (W p)) q := mdifferentiableAt_inner_vector I hY hW
    have hZX : MDiffAt (fun p => inner ℝ (Z p) (X p)) q := mdifferentiableAt_inner_vector I hZ hX
    have hWX : MDiffAt (fun p => inner ℝ (W p) (X p)) q := mdifferentiableAt_inner_vector I hW hX
    simp only [koszul, Pi.add_apply, inner_add_right, inner_add_left]
    rw [mvfderiv_fun_add hYZ hYW, mvfderiv_fun_add hZX hWX,
      mlieBracket_add_right hZ hW, mlieBracket_add_left hZ hW]
    simp only [map_add, add_apply, inner_add_right]
    ring
theorem inner_connection_eq_koszul {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : MDiffAt (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    inner ℝ (connection I X Y q) (Z q) = koszul I X Y Z q := by
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  let b := stdOrthonormalBasis ℝ (Tan I q)
  let K := TensorialAt.mkHom (fun Z => koszul I X Y Z q) q (koszul_tensorial_right I hX hY)
  calc
    inner ℝ (connection I X Y q) (Z q) =
        ∑ i, K (b i) * inner ℝ (b i) (Z q) := by
          change inner ℝ (∑ i, K (b i) • b i) (Z q) = _
          simp only [sum_inner, real_inner_smul_left]
    _ = K (∑ i, inner ℝ (b i) (Z q) • b i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = K (Z q) := by rw [b.sum_repr']
    _ = koszul I X Y Z q := TensorialAt.mkHom_apply _ hZ
theorem koszul_add_swap_right (X Y Z : Vector I M) (q : M) :
    koszul I X Y Z q + koszul I X Z Y q =
      mvfderiv I (fun p => inner ℝ (Y p) (Z p)) q (X q) := by
  have hZY : (fun p => inner ℝ (Z p) (Y p)) = (fun p => inner ℝ (Y p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hZX : (fun p => inner ℝ (Z p) (X p)) = (fun p => inner ℝ (X p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hYX : (fun p => inner ℝ (Y p) (X p)) = (fun p => inner ℝ (X p) (Y p)) :=
    funext fun p => real_inner_comm _ _
  simp only [koszul, hZY, hZX, hYX]
  rw [mlieBracket_swap_apply (V := Y) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [inner_neg_right]
  ring
theorem koszul_sub_swap_left (X Y Z : Vector I M) (q : M) :
    koszul I X Y Z q - koszul I Y X Z q =
      inner ℝ (mlieBracket I X Y q) (Z q) := by
  have hZY : (fun p => inner ℝ (Z p) (Y p)) = (fun p => inner ℝ (Y p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hZX : (fun p => inner ℝ (Z p) (X p)) = (fun p => inner ℝ (X p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hYX : (fun p => inner ℝ (Y p) (X p)) = (fun p => inner ℝ (X p) (Y p)) :=
    funext fun p => real_inner_comm _ _
  simp only [koszul, hZY, hZX, hYX]
  rw [mlieBracket_swap_apply (V := Y) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [inner_neg_right]
  rw [real_inner_comm (mlieBracket I X Y q) (Z q)]
  ring
theorem connection_metric_compatible {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    mvfderiv I (fun p => inner ℝ (Y p) (Z p)) q (X q) =
      inner ℝ (connection I X Y q) (Z q) +
      inner ℝ (Y q) (connection I X Z q) := by
  rw [real_inner_comm (connection I X Z q) (Y q),
    inner_connection_eq_koszul I hX hY hZ,
    inner_connection_eq_koszul I hX hZ hY]
  exact (koszul_add_swap_right I X Y Z q).symm
theorem connection_torsion_free {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I X Y q - connection I Y X q = mlieBracket I X Y q := by
  apply ext_inner_right ℝ
  intro z
  let Z := extend E z
  have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
  have hz : Z q = z := extend_apply_self E z
  rw [← hz, inner_sub_left, inner_connection_eq_koszul I hX hY hZ,
    inner_connection_eq_koszul I hY hX hZ]
  exact koszul_sub_swap_left I X Y Z q
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem koszul_tensorial_left {Y Z : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    TensorialAt I E (fun X => koszul I X Y Z q) q where
  smul {f X} hf hX := by
    letI : CompleteSpace E := finComplete ℝ E
    have hZX := mdifferentiableAt_inner_vector I hZ hX
    have hXY := mdifferentiableAt_inner_vector I hX hY
    simp only [koszul, Pi.smul_apply', real_inner_smul_right,
      real_inner_smul_left, smul_eq_mul]
    rw [mvfderiv_fun_mul hf hZX, mvfderiv_fun_mul hf hXY,
      mlieBracket_smul_left hf hX, mlieBracket_smul_right hf hX]
    simp only [map_smul, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm (Y q) (X q)]
    ring
  add {X W} hX hW := by
    letI : CompleteSpace E := finComplete ℝ E
    have hZX := mdifferentiableAt_inner_vector I hZ hX
    have hZW := mdifferentiableAt_inner_vector I hZ hW
    have hXY := mdifferentiableAt_inner_vector I hX hY
    have hWY := mdifferentiableAt_inner_vector I hW hY
    simp only [koszul, Pi.add_apply, inner_add_right, inner_add_left]
    rw [mvfderiv_fun_add hZX hZW, mvfderiv_fun_add hXY hWY,
      mlieBracket_add_left hX hW, mlieBracket_add_right hX hW]
    simp only [map_add, add_apply, inner_add_right]
    ring
theorem connection_tensorial_left {Y : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) :
    TensorialAt I E (fun X => connection I X Y q) q where
  smul {f X} hf hX := by
    apply ext_inner_right ℝ
    intro z
    let Z : Vector I M := extend E z
    have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
    have hz : Z q = z := extend_apply_self E z
    rw [← hz, real_inner_smul_left,
      inner_connection_eq_koszul I (hf.smul_section hX) hY hZ,
      inner_connection_eq_koszul I hX hY hZ]
    exact (koszul_tensorial_left I hY hZ).smul hf hX
  add {X W} hX hW := by
    apply ext_inner_right ℝ
    intro z
    let Z : Vector I M := extend E z
    have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
    have hz : Z q = z := extend_apply_self E z
    rw [← hz, inner_add_left,
      inner_connection_eq_koszul I (mdifferentiableAt_add_section hX hW) hY hZ,
      inner_connection_eq_koszul I hX hY hZ,
      inner_connection_eq_koszul I hW hY hZ]
    exact (koszul_tensorial_left I hY hZ).add hX hW
theorem connection_congr_left {X X' Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hX' : MDiffAt (T% X') q)
    (hY : MDiffAt (T% Y) q) (h : X q = X' q) :
    connection I X Y q = connection I X' Y q :=
  (connection_tensorial_left I hY).pointwise hX hX' h
theorem connection_add_right {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    connection I X (Y + Z) q = connection I X Y q + connection I X Z q := by
  have hYZ := mdifferentiableAt_add_section hY hZ
  have h1 := connection_torsion_free I hX hYZ
  have h2 := connection_torsion_free I hX hY
  have h3 := connection_torsion_free I hX hZ
  have h4 := (connection_tensorial_left I hX).add hY hZ
  have h5 := mlieBracket_add_right (V := X) hY hZ
  rw [h4, h5] at h1
  rw [← h2, ← h3] at h1
  have h : connection I X (Y + Z) q - (connection I Y X q + connection I Z X q) =
      (connection I X Y q + connection I X Z q) -
        (connection I Y X q + connection I Z X q) := by
    rw [h1]
    abel
  exact sub_left_inj.mp h
theorem connection_smul_right {X Y : Vector I M} {q : M} {f : M → ℝ}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q)
    (hf : MDiffAt f q) :
    connection I X (f • Y) q =
      f q • connection I X Y q + (mvfderiv I f q (X q)) • Y q := by
  letI : CompleteSpace E := finComplete ℝ E
  have h1 := connection_torsion_free I hX (hf.smul_section hY)
  have h2 := connection_torsion_free I hX hY
  have h3 := (connection_tensorial_left I hX).smul hf hY
  have h4 := mlieBracket_smul_right (V := X) hf hY
  rw [h3, h4] at h1
  rw [← h2, smul_sub] at h1
  have h : connection I X (f • Y) q - f q • connection I Y X q =
      (f q • connection I X Y q + (mvfderiv I f q (X q)) • Y q) -
        f q • connection I Y X q := by
    rw [h1]
    abel
  exact sub_left_inj.mp h
theorem connection_zero_left {Y : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) : connection I 0 Y q = 0 :=
  (connection_tensorial_left I hY).zero
theorem connection_neg_left {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I (-X) Y q = -connection I X Y q := by
  have he : (fun _ : M => (-1 : ℝ)) • X = -X := by ext x; simp
  have h := (connection_tensorial_left I hY).smul
    (f := fun _ : M => (-1 : ℝ)) mdifferentiableAt_const hX
  simpa only [he, neg_one_smul] using h
theorem connection_zero_right {X : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) : connection I X 0 q = 0 := by
  have h := connection_torsion_free I hX (mdifferentiableAt_zeroSection ..)
  change connection I X 0 q - connection I 0 X q = mlieBracket I X 0 q at h
  simpa only [connection_zero_left I hX, mlieBracket_zero_right, Pi.zero_apply,
    sub_zero] using h
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem contMDiffAt_inner_vector {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (fun p => inner ℝ (X p) (Y p)) q := by
  exact @ContMDiffAt.inner_bundle
    E _ _ H _ I ∞ M _ _ E _ _ (fun x : M => Tan I x) _
    (fun x => inferInstance) (fun x => inferInstance) _ _
    E _ _ H _ I M _ _ _ (fun x : M => x) X Y q hX hY
theorem contMDiffAt_mvfderiv_apply_vector {f : M → ℝ} {X : Vector I M} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q) :
    CMDiffAt ∞ (fun p => mvfderiv I f p (X p)) q := by
  have hd := ContMDiffAt.clm_apply_of_inCoordinates
    (hf.mfderiv_const (m := ∞) (by simp)) hX hf
  have hs := (contMDiffAt_totalSpace.mp hd).2
  convert! hs using 1
  ext p
  simp [mvfderiv, NormedSpace.fromTangentSpace]
  rfl
theorem contMDiffAt_koszul {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    CMDiffAt ∞ (fun p => koszul I X Y Z p) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hYZ := contMDiffAt_inner_vector I hY hZ
  have hZX := contMDiffAt_inner_vector I hZ hX
  have hXY := contMDiffAt_inner_vector I hX hY
  have hXZ := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZ (by simp)
  have hYX := hY.mlieBracket_vectorField (m := ⊤) (n := ⊤) hX (by simp)
  have hZY := hZ.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  have hnum := (((((contMDiffAt_mvfderiv_apply_vector I hYZ hX).add
    (contMDiffAt_mvfderiv_apply_vector I hZX hY)).sub
    (contMDiffAt_mvfderiv_apply_vector I hXY hZ)).sub
    (contMDiffAt_inner_vector I hY hXZ)).sub
    (contMDiffAt_inner_vector I hZ hYX)).add
    (contMDiffAt_inner_vector I hX hZY)
  convert! hnum.div₀ (contMDiffAt_const (c := (2 : ℝ))) (by norm_num) using 1
end OMA.S_mo_473763.Type0Ricci
namespace OMA.Type0GramRegularity
open scoped BigOperators Manifold ContDiff Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  {I : CornerModel ℝ E H} [TopSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {q : M} {n : ℕ∞ω}
theorem contMDiffAt_det {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q) :
    CMDiffAt n (fun p => (A p).det) q := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hA (σ i) i)
theorem contMDiffAt_adjugate {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q) (i j : ι) :
    CMDiffAt n (fun p => (A p).adjugate i j) q := by
  simp only [Matrix.adjugate_apply]
  apply contMDiffAt_det
  intro k l
  by_cases hk : k = j
  · subst k
    simpa using (contMDiffAt_const (c := (Pi.single i (1 : ℝ) : ι → ℝ) l)
      (I := I) (n := n))
  · simpa [Matrix.updateRow_apply, hk] using hA k l
theorem contMDiffAt_inverse {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q)
    (hdet : (A q).det ≠ 0) (i j : ι) :
    CMDiffAt n (fun p => (A p)⁻¹ i j) q := by
  convert! ((contMDiffAt_det hA).inv₀ hdet).mul (contMDiffAt_adjugate hA i j) using 1
  ext p
  simp [Matrix.inv_def, Ring.inverse_eq_inv]
theorem gram_inv_mul_pairings {V : Type*} [NormedAdd V] [InnerProductSpace ℝ V]
    (b : Module.Basis ι ℝ V) (v : V) :
    (Matrix.gram ℝ b)⁻¹ *ᵥ (fun i => inner ℝ v (b i)) = b.repr v := by
  have hdet : (Matrix.gram ℝ b).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hp : (fun i => inner ℝ v (b i)) = Matrix.gram ℝ b *ᵥ (b.repr v) := by
    funext i
    conv_lhs => rw [← b.sum_repr v]
    simp only [sum_inner, real_inner_smul_left, Matrix.mulVec, dotProduct, Matrix.gram_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (b i) (b j), mul_comm]
  rw [hp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]
end OMA.Type0GramRegularity
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_contMDiffAt {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (T% (connection I X Y)) q := by
  classical
  let e := trivializationAt E (Tan I : M → Type _) q
  let b := Module.Basis.ofVectorSpace ℝ E
  let S := e.localFrame b
  let G := fun p : M => Matrix.gram ℝ (fun i => S i p)
  let K := fun p : M => fun i => koszul I X Y (S i) p
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have hS : ∀ j, CMDiffAt ∞ (T% (S j)) q := fun j =>
    contMDiffAt_localFrame_of_mem (I := I) ∞ e b j hq
  have hG : ∀ i j, CMDiffAt ∞ (fun p => G p i j) q := fun i j =>
    contMDiffAt_inner_vector I (hS i) (hS j)
  have hK : ∀ j, CMDiffAt ∞ (fun p => K p j) q := fun j =>
    contMDiffAt_koszul I hX hY (hS j)
  have hframe (p : M) (hp : p ∈ e.baseSet) :
      (fun i => S i p) = (e.basisAt b hp) := by
    funext i
    exact e.localFrame_apply_of_mem_baseSet b hp
  have hdet : (G q).det ≠ 0 := by
    change (Matrix.gram ℝ (fun i => S i q)).det ≠ 0
    rw [hframe q hq]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (e.basisAt b hq).linearIndependent
  have hsol : ∀ i, CMDiffAt ∞ (fun p => ((G p)⁻¹ *ᵥ K p) i) q := by
    intro i
    change CMDiffAt ∞ (fun p => ∑ j, (G p)⁻¹ i j * K p j) q
    exact ContMDiffAt.sum fun j _ =>
      (Type0GramRegularity.contMDiffAt_inverse hG hdet i j).mul (hK j)
  have hXnear : ∀ᶠ p in 𝓝 q, MDiffAt (T% X) p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hX.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  have hYnear : ∀ᶠ p in 𝓝 q, MDiffAt (T% Y) p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hY.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  apply (contMDiffAt_iff_localFrameCoeff (I := I) (e := e) b hq).mpr
  intro i
  apply (hsol i).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq, hXnear, hYnear] with p hp hXp hYp
  change e.localFrameCoeff I b i p (connection I X Y p) = ((G p)⁻¹ *ᵥ K p) i
  rw [e.localFrameCoeff_apply_of_mem_baseSet b hp]
  have hpair : K p = fun j => inner ℝ (connection I X Y p) ((e.basisAt b hp) j) := by
    funext j
    rw [← e.localFrame_apply_of_mem_baseSet b hp]
    exact (inner_connection_eq_koszul I hXp hYp
      ((contMDiffAt_localFrame_of_mem (I := I) ∞ e b j hp).mdifferentiableAt (by simp))).symm
  change _ = ((Matrix.gram ℝ (fun j => S j p))⁻¹ *ᵥ K p) i
  rw [hframe p hp, hpair, Type0GramRegularity.gram_inv_mul_pairings]
theorem curvature_contMDiffAt {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    CMDiffAt ∞ (T% (curvature I X Y Z)) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hXY := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  exact ((connection_contMDiffAt I hX (connection_contMDiffAt I hY hZ)).sub_section
    (connection_contMDiffAt I hY (connection_contMDiffAt I hX hZ))).sub_section
    (connection_contMDiffAt I hXY hZ)
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem contMDiffAt_mlieBracket_vector {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (T% (mlieBracket I X Y)) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  exact hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
theorem eventually_mdiffAt_vector {X : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) :
    ∀ᶠ p in 𝓝 q, MDiffAt (T% X) p := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
    (hX.of_le (by simp))
  exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
theorem eventually_mdiffAt_scalar {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) : ∀ᶠ p in 𝓝 q, MDiffAt f p := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
    (hf.of_le (by simp))
  exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
theorem eventually_mlieBracket_smul_right {X Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (f • Z) =ᶠ[𝓝 q]
      ((fun p => mvfderiv I f p (X p)) • Z + f • mlieBracket I X Z) := by
  letI : CompleteSpace E := finComplete ℝ E
  filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hZ]
    with p hfp hZp
  exact mlieBracket_smul_right hfp hZp
theorem mlieBracket_nested_smul {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (mlieBracket I Y (f • Z)) q =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q) • Z q
      + mvfderiv I f q (Y q) • mlieBracket I X Z q
      + mvfderiv I f q (X q) • mlieBracket I Y Z q
      + f q • mlieBracket I X (mlieBracket I Y Z) q := by
  letI : CompleteSpace E := finComplete ℝ E
  have hDY := contMDiffAt_mvfderiv_apply_vector I hf hY
  have hYZ := contMDiffAt_mlieBracket_vector I hY hZ
  have he := eventually_mlieBracket_smul_right (X := Y) I hf hZ
  rw [EventuallyEq.rfl.mlieBracket_vectorField_eq he,
    mlieBracket_add_right
      ((hDY.smul_section hZ).mdifferentiableAt (by simp))
      ((hf.smul_section hYZ).mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hDY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hYZ.mdifferentiableAt (by simp))]
  abel
theorem mvfderiv_mlieBracket_smul {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    (mvfderiv I f q (mlieBracket I X Y q)) • Z q =
      (mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q)
       - mvfderiv I (fun p => mvfderiv I f p (X p)) q (Y q)) • Z q := by
  letI : CompleteSpace E := finComplete ℝ E
  haveI : IsManifold I (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hJac := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) ((hf.smul_section hZ).of_le h2)
  have hJacZ := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) (hZ.of_le h2)
  rw [mlieBracket_nested_smul I hf hY hZ,
    mlieBracket_nested_smul I hf hX hZ,
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))]
      at hJac
  rw [hJacZ, smul_add] at hJac
  rw [sub_smul]
  linear_combination (norm := abel) -hJac
theorem mvfderiv_mlieBracket {X Y : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) :
    mvfderiv I f q (mlieBracket I X Y q) =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q)
      - mvfderiv I (fun p => mvfderiv I f p (X p)) q (Y q) := by
  by_cases h : Subsingleton (Tan I q)
  · letI := h
    simp only [Subsingleton.elim (mlieBracket I X Y q) 0,
      Subsingleton.elim (X q) 0, Subsingleton.elim (Y q) 0, map_zero, sub_self]
  · haveI : Nontrivial (Tan I q) := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨v, hv⟩ := exists_ne (0 : Tan I q)
    have he := mvfderiv_mlieBracket_smul I hf hX hY
      (FiberBundle.contMDiffAt_extend I E (k := ∞) v)
    rw [FiberBundle.extend_apply_self] at he
    exact (smul_left_injective ℝ hv) he
theorem mvfderiv_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (h : f =ᶠ[𝓝 q] g) : mvfderiv I f q = mvfderiv I g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq]
theorem mvfderiv_mvfderiv_inner {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    mvfderiv I (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) q (X q) =
      inner ℝ (connection I X (connection I Y Z) q) (W q)
      + inner ℝ (connection I Y Z q) (connection I X W q)
      + inner ℝ (connection I X Z q) (connection I Y W q)
      + inner ℝ (Z q) (connection I X (connection I Y W) q) := by
  have hYZ := connection_contMDiffAt I hY hZ
  have hYW := connection_contMDiffAt I hY hW
  have hpair₁ := (contMDiffAt_inner_vector I hYZ hW).mdifferentiableAt (by simp)
  have hpair₂ := (contMDiffAt_inner_vector I hZ hYW).mdifferentiableAt (by simp)
  have he : (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (connection I Y Z p) (W p) + inner ℝ (Z p) (connection I Y W p)) := by
    filter_upwards [eventually_mdiffAt_vector I hY, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hYp hZp hWp
    exact connection_metric_compatible I hYp hZp hWp
  have heq : mvfderiv I (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) q =
      mvfderiv I (fun p => inner ℝ (connection I Y Z p) (W p) +
        inner ℝ (Z p) (connection I Y W p)) q := by
    exact mvfderiv_eq_of_eventuallyEq I he
  rw [heq, mvfderiv_fun_add hpair₁ hpair₂, add_apply,
    connection_metric_compatible I (hX.mdifferentiableAt (by simp))
      (hYZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    connection_metric_compatible I (hX.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) (hYW.mdifferentiableAt (by simp))]
  ring
theorem curvature_inner_skew_last {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    inner ℝ (curvature I X Y Z q) (W q) =
      -inner ℝ (Z q) (curvature I X Y W q) := by
  have hXY := contMDiffAt_mlieBracket_vector I hX hY
  have hcomm := mvfderiv_mlieBracket I (contMDiffAt_inner_vector I hZ hW) hX hY
  rw [connection_metric_compatible I (hXY.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    mvfderiv_mvfderiv_inner I hX hY hZ hW,
    mvfderiv_mvfderiv_inner I hY hX hZ hW] at hcomm
  simp only [curvature, inner_sub_left, inner_sub_right]
  linear_combination -hcomm
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem koszul_congr_of_eventuallyEq
    {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') (hZ : Z =ᶠ[𝓝 q] Z') :
    koszul I X Y Z q = koszul I X' Y' Z' q := by
  have hYZ : (fun p => inner ℝ (Y p) (Z p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (Y' p) (Z' p)) := by
    filter_upwards [hY, hZ] with p hp hq
    rw [hp, hq]
  have hZX : (fun p => inner ℝ (Z p) (X p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (Z' p) (X' p)) := by
    filter_upwards [hZ, hX] with p hp hq
    rw [hp, hq]
  have hXY : (fun p => inner ℝ (X p) (Y p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (X' p) (Y' p)) := by
    filter_upwards [hX, hY] with p hp hq
    rw [hp, hq]
  simp only [koszul, mvfderiv, hYZ.mfderiv_eq, hZX.mfderiv_eq, hXY.mfderiv_eq,
    hX.self_of_nhds, hY.self_of_nhds, hZ.self_of_nhds,
    hX.mlieBracket_vectorField_eq hZ, hY.mlieBracket_vectorField_eq hX,
    hZ.mlieBracket_vectorField_eq hY]
  rfl
theorem connection_congr_of_eventuallyEq {X X' Y Y' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    connection I X Y q = connection I X' Y' q := by
  unfold connection
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact koszul_congr_of_eventuallyEq I hX hY (Filter.EventuallyEq.refl _ _)
theorem connection_eventuallyEq {X X' Y Y' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    connection I X Y =ᶠ[𝓝 q] connection I X' Y' := by
  filter_upwards [hX.eventuallyEq_nhds, hY.eventuallyEq_nhds] with p hp hq
  exact connection_congr_of_eventuallyEq I hp hq
theorem curvature_congr_of_eventuallyEq
    {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') (hZ : Z =ᶠ[𝓝 q] Z') :
    curvature I X Y Z q = curvature I X' Y' Z' q := by
  simp only [curvature,
    connection_congr_of_eventuallyEq I hX (connection_eventuallyEq I hY hZ),
    connection_congr_of_eventuallyEq I hY (connection_eventuallyEq I hX hZ),
    connection_congr_of_eventuallyEq I (hX.mlieBracket_vectorField hY) hZ]
theorem curvature_skew_left {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    curvature I X Y Z q = -curvature I Y X Z q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hb := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  have hswap : mlieBracket I Y X = -mlieBracket I X Y := mlieBracket_swap
  unfold curvature
  rw [hswap, connection_neg_left I (hb.mdifferentiableAt (by simp)) hZ]
  abel
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_const_smul_left {X Y : Vector I M} {q : M} (a : ℝ)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I (a • X) Y q = a • connection I X Y q :=
  (connection_tensorial_left I hY).smul (f := fun _ => a) mdifferentiableAt_const hX
theorem connection_const_smul_right {X Y : Vector I M} {q : M} (a : ℝ)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I X (a • Y) q = a • connection I X Y q := by
  have he : ((fun _ : M => a) • Y : Vector I M) = a • Y := by ext x; rfl
  simpa only [he, mvfderiv_const, zero_apply, zero_smul, add_zero] using
    (connection_smul_right I hX hY (f := fun _ => a) mdifferentiableAt_const)
theorem curvature_add_first {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I (X + W) Y Z q = curvature I X Y Z q + curvature I W Y Z q := by
  have hC : connection I (X + W) Z =ᶠ[𝓝 q] connection I X Z + connection I W Z := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hW,
      eventually_mdiffAt_vector I hZ] with p hpX hpW hpZ
    exact (connection_tensorial_left I hpZ).add hpX hpW
  have hB : mlieBracket I (X + W) Y =ᶠ[𝓝 q] mlieBracket I X Y + mlieBracket I W Y := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hW] with p hpX hpW
    exact mlieBracket_add_left hpX hpW
  have hbX := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hbW := (contMDiffAt_mlieBracket_vector I hW hY).mdifferentiableAt (by simp)
  have hcX := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcW := (connection_contMDiffAt I hW hZ).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hw := hW.mdifferentiableAt (by simp)
  unfold curvature
  rw [(connection_tensorial_left I hcYZ).add hx hw,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hC,
    connection_add_right I hy hcX hcW,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (Filter.EventuallyEq.refl _ _),
    (connection_tensorial_left I hz).add hbX hbW]
  abel
theorem curvature_smul_first {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I (f • X) Y Z q = f q • curvature I X Y Z q := by
  letI : CompleteSpace E := finComplete ℝ E
  let D : M → ℝ := fun p => mvfderiv I f p (Y p)
  have hD : CMDiffAt ∞ D q := contMDiffAt_mvfderiv_apply_vector I hf hY
  have hC : connection I (f • X) Z =ᶠ[𝓝 q] f • connection I X Z := by
    filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hX,
      eventually_mdiffAt_vector I hZ] with p hfp hpX hpZ
    exact (connection_tensorial_left I hpZ).smul hfp hpX
  have hB : mlieBracket I (f • X) Y =ᶠ[𝓝 q]
      (-D) • X + f • mlieBracket I X Y := by
    filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hX]
      with p hfp hpX
    exact mlieBracket_smul_left hfp hpX
  have hb := contMDiffAt_mlieBracket_vector I hX hY
  have hcXZ := connection_contMDiffAt I hX hZ
  have hcYZ := connection_contMDiffAt I hY hZ
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hff := hf.mdifferentiableAt (by simp)
  have hd : MDiffAt (-D) q := by
    convert! hD.neg.mdifferentiableAt (by simp) using 1
  unfold curvature
  rw [(connection_tensorial_left I (hcYZ.mdifferentiableAt (by simp))).smul hff hx,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (EventuallyEq.refl _ _) hC,
    connection_smul_right I hy (hcXZ.mdifferentiableAt (by simp)) hff,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (EventuallyEq.refl _ _),
    (connection_tensorial_left I hz).add (hd.smul_section hx)
      (hff.smul_section (hb.mdifferentiableAt (by simp))),
    (connection_tensorial_left I hz).smul hd hx,
    (connection_tensorial_left I hz).smul hff (hb.mdifferentiableAt (by simp))]
  simp only [Pi.neg_apply, D, neg_smul, smul_sub]
  abel
theorem curvature_smul_second {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X (f • Y) Z q = f q • curvature I X Y Z q := by
  rw [curvature_skew_left I hX (hf.smul_section hY) (hZ.mdifferentiableAt (by simp)),
    curvature_smul_first I hf hY hX hZ,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp))]
  simp
theorem curvature_smul_third {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y (f • Z) q = f q • curvature I X Y Z q := by
  apply ext_inner_right ℝ
  intro w
  let W : Vector I M := extend E w
  have hw : W q = w := extend_apply_self E w
  have hW : CMDiffAt ∞ (T% W) q := contMDiffAt_extend I E w
  rw [← hw, curvature_inner_skew_last I hX hY (hf.smul_section hZ) hW,
    real_inner_smul_left, curvature_inner_skew_last I hX hY hZ hW]
  simp only [Pi.smul_apply', real_inner_smul_left]
  ring
theorem curvature_add_second {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I X (Y + W) Z q = curvature I X Y Z q + curvature I X W Z q := by
  rw [curvature_skew_left I hX (hY.add_section hW) (hZ.mdifferentiableAt (by simp)),
    curvature_add_first I hY hX hZ hW,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp)),
    curvature_skew_left I hW hX (hZ.mdifferentiableAt (by simp))]
  abel
theorem curvature_add_third {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I X Y (Z + W) q = curvature I X Y Z q + curvature I X Y W q := by
  have hCX : connection I X (Z + W) =ᶠ[𝓝 q] connection I X Z + connection I X W := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hpX hpZ hpW
    exact connection_add_right I hpX hpZ hpW
  have hCY : connection I Y (Z + W) =ᶠ[𝓝 q] connection I Y Z + connection I Y W := by
    filter_upwards [eventually_mdiffAt_vector I hY, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hpY hpZ hpW
    exact connection_add_right I hpY hpZ hpW
  have hb := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hcXZ := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcXW := (connection_contMDiffAt I hX hW).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hcYW := (connection_contMDiffAt I hY hW).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hw := hW.mdifferentiableAt (by simp)
  unfold curvature
  rw [connection_congr_of_eventuallyEq I (X := X) (X' := X) (Filter.EventuallyEq.refl _ _) hCY,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hCX,
    connection_add_right I hx hcYZ hcYW,
    connection_add_right I hy hcXZ hcXW,
    connection_add_right I hb hz hw]
  abel
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem tangent_extend_add_eventually {q : M} (u v : Tan I q) :
    (extend E (u + v) : Vector I M) =ᶠ[𝓝 q]
      (extend E u : Vector I M) + (extend E v : Vector I M) := by
  let e := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) (u + v)) =
    (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) u) +
    (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) v)
  simp only [map_add]
theorem tangent_extend_smul_eventually {q : M} (c : ℝ) (v : Tan I q) :
    (extend E (c • v) : Vector I M) =ᶠ[𝓝 q] c • (extend E v : Vector I M) := by
  let e := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) (c • v)) =
    c • (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) v)
  simp only [map_smul]
end OMA.S_mo_473763.Type0Ricci

namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]

/-- Smooth scalar-linearity makes a smooth tensor depend only on a field's value. -/
theorem smooth_tensorial_pointwise {A : Type*} [AddCommGroup A] [Module ℝ A]
    (Φ : Vector I M → A) {q : M}
    (hsmul : ∀ {f : M → ℝ} {X : Vector I M},
      CMDiffAt ∞ f q → CMDiffAt ∞ (T% X) q → Φ (f • X) = f q • Φ X)
    (hadd : ∀ {X Y : Vector I M},
      CMDiffAt ∞ (T% X) q → CMDiffAt ∞ (T% Y) q → Φ (X + Y) = Φ X + Φ Y)
    {X Y : Vector I M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hXY : X q = Y q) : Φ X = Φ Y := by
  classical
  have hlocal {U V : Vector I M}
      (hU : CMDiffAt ∞ (T% U) q) (hV : CMDiffAt ∞ (T% V) q)
      (hUV : U =ᶠ[𝓝 q] V) : Φ U = Φ V := by
    let ψ : M → ℝ := fun p => if U p = V p then 1 else 0
    have hψq : ψ q = 1 := by simp [ψ, hUV.self_of_nhds]
    have hψ : CMDiffAt ∞ ψ q := by
      apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hUV] with p hp
      simp [ψ, hp]
    have he : ψ • U = ψ • V := by
      funext p
      simp only [Pi.smul_apply', ψ]
      split_ifs with hp <;> simp [hp]
    calc
      Φ U = Φ (ψ • U) := by rw [hsmul hψ hU, hψq, one_smul]
      _ = Φ (ψ • V) := by rw [he]
      _ = Φ V := by rw [hsmul hψ hV, hψq, one_smul]
  have hzero : Φ 0 = 0 := by
    have h0 : CMDiffAt ∞ (T% (0 : Vector I M)) q := contMDiffAt_zeroSection ..
    calc
      Φ 0 = Φ ((0 : M → ℝ) • (0 : Vector I M)) := by simp
      _ = (0 : M → ℝ) q • Φ 0 := hsmul contMDiffAt_const h0
      _ = 0 := by simp
  have hsum {s : Finset (Module.Basis.ofVectorSpaceIndex ℝ E)}
      (U : (Module.Basis.ofVectorSpaceIndex ℝ E) → Vector I M) (hU : ∀ i ∈ s, CMDiffAt ∞ (T% (U i)) q) :
      Φ (fun p => ∑ i ∈ s, U i p) = ∑ i ∈ s, Φ (U i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hzero
    | insert a s ha ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hU
      simp only [Finset.sum_insert ha, ← ih hU.2]
      exact hadd hU.1 (ContMDiffAt.sum_section hU.2)
  let t := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  let b := Module.Basis.ofVectorSpace ℝ E
  let S := t.localFrame b
  let c := t.localFrameCoeff I b
  have hS (i) : CMDiffAt ∞ (T% (S i)) q :=
    contMDiffAt_localFrame_of_mem ∞ t b i hq
  have hc {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) (i) :
      CMDiffAt ∞ (LinearMap.piApply (c i) Z) q :=
    contMDiffAt_localFrameCoeff b hq hZ i
  have hΦeq {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) :
      Φ Z = Φ (fun p => ∑ i, c i p (Z p) • S i p) :=
    hlocal hZ
      (ContMDiffAt.sum_section fun i _ => (hc hZ i).smul_section (hS i))
      (t.eventually_eq_localFrame_sum_coeff_smul b hq)
  have hframeSum {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) :
      Φ (fun p => ∑ i, c i p (Z p) • S i p) =
        ∑ i, Φ ((LinearMap.piApply (c i) Z) • S i) := by
    simpa using hsum (s := Finset.univ)
      (fun i => (LinearMap.piApply (c i) Z) • S i)
      (fun i _ => (hc hZ i).smul_section (hS i))
  rw [hΦeq hX, hΦeq hY, hframeSum hX, hframeSum hY]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    Φ ((LinearMap.piApply (c i) X) • S i) = c i q (X q) • Φ (S i) :=
      hsmul (hc hX i) (hS i)
    _ = c i q (Y q) • Φ (S i) := by rw [hXY]
    _ = Φ ((LinearMap.piApply (c i) Y) • S i) :=
      (hsmul (hc hY i) (hS i)).symm

theorem curvature_congr_pointwise {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hX' : CMDiffAt ∞ (T% X') q)
    (hY : CMDiffAt ∞ (T% Y) q) (hY' : CMDiffAt ∞ (T% Y') q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hZ' : CMDiffAt ∞ (T% Z') q)
    (heX : X q = X' q) (heY : Y q = Y' q) (heZ : Z q = Z' q) :
    curvature I X Y Z q = curvature I X' Y' Z' q := by
  trans curvature I X' Y Z q
  · exact smooth_tensorial_pointwise I (fun U => curvature I U Y Z q)
      (fun hf hU => curvature_smul_first I hf hU hY hZ)
      (fun hU hV => curvature_add_first I hU hY hZ hV) hX hX' heX
  trans curvature I X' Y' Z q
  · exact smooth_tensorial_pointwise I (fun U => curvature I X' U Z q)
      (fun hf hU => curvature_smul_second I hf hX' hU hZ)
      (fun hU hV => curvature_add_second I hX' hU hZ hV) hY hY' heY
  · exact smooth_tensorial_pointwise I (fun U => curvature I X' Y' U q)
      (fun hf hU => curvature_smul_third I hf hX' hY' hU)
      (fun hU hV => curvature_add_third I hX' hY' hU hV) hZ hZ' heZ

theorem curvature_eq_extend {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q =
      curvature I (extend E (X q)) (extend E (Y q)) (extend E (Z q)) q := by
  apply curvature_congr_pointwise I hX (contMDiffAt_extend I E (X q))
    hY (contMDiffAt_extend I E (Y q)) hZ (contMDiffAt_extend I E (Z q)) <;>
    simp only [extend_apply_self]

/-- Ricci is the trace of the curvature contraction, without naming an auxiliary definition. -/
theorem exists_ricci_endomorphism (q : M) (u v : Tan I q) :
    ∃ R : Tan I q →ₗ[ℝ] Tan I q,
      (∀ w, R w = curvature I (extend E w) (extend E u) (extend E v) q) ∧
      ricci I q u v = LinearMap.trace ℝ (Tan I q) R := by
  let R : Tan I q →ₗ[ℝ] Tan I q :=
    { toFun := fun w => curvature I (extend E w) (extend E u) (extend E v) q
      map_add' := by
        intro w w'
        trans curvature I ((extend E w : Vector I M) + extend E w') (extend E u) (extend E v) q
        · exact curvature_congr_of_eventuallyEq I (tangent_extend_add_eventually I w w')
            (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
        · exact curvature_add_first I (contMDiffAt_extend I E w) (contMDiffAt_extend I E u)
            (contMDiffAt_extend I E v) (contMDiffAt_extend I E w')
      map_smul' := by
        intro c w
        change curvature I (extend E (c • w)) (extend E u) (extend E v) q = _
        trans curvature I (c • (extend E w : Vector I M)) (extend E u) (extend E v) q
        · exact curvature_congr_of_eventuallyEq I (tangent_extend_smul_eventually I c w)
            (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
        · exact curvature_smul_first I (f := fun _ => c) contMDiffAt_const
            (contMDiffAt_extend I E w) (contMDiffAt_extend I E u) (contMDiffAt_extend I E v) }
  refine ⟨R, fun _ => rfl, ?_⟩
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (Tan I q))]
  rfl

end OMA.S_mo_473763.Type0Ricci

end

section

namespace HamiltonianTransport
open OMA.S_mo_473763 Bundle FiberBundle VectorField Filter Topology
open scoped Manifold ContDiff Bundle

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]

open OMA.S_mo_473763.Type0Ricci
variable {d : M ≃ₘ⟮I, J⟯ N} {A : ∀ q : M, TangentSpace I q ≃L[ℝ] TangentSpace J (d q)}
  (hd : ∀ q : M, mfderiv I J d q = (A q).toContinuousLinearMap)
  (hi : ∀ (q : M) (u v : TangentSpace I q), inner ℝ (A q u) (A q v) = inner ℝ u v)

include hd in
theorem pull_apply (X : Vector J N) (q : M) : mpullback I J d X q = (A q).symm (X (d q)) := by
  rw [mpullback_apply, hd, ContinuousLinearMap.inverse_equiv]
  rfl

include hd in
theorem map_pull (X : Vector J N) (q : M) : A q (mpullback I J d X q) = X (d q) := by
  rw [(pull_apply hd), ContinuousLinearEquiv.apply_symm_apply]

include hd hi in
theorem inner_pull (X Y : Vector J N) (q : M) :
    inner ℝ (mpullback I J d X q) (mpullback I J d Y q) = inner ℝ (X (d q)) (Y (d q)) := by
  rw [← hi q (mpullback I J d X q) (mpullback I J d Y q), map_pull hd, map_pull hd]

include hd in
theorem pull_mdiff {X : Vector J N} {q : M} (hX : MDiffAt (T% X) (d q)) :
    MDiffAt (T% (mpullback I J d X)) q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact hX.mpullback_vectorField (f := d) (x₀ := q) d.contMDiffAt ⟨A q, (hd q).symm⟩
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

include hd in
theorem pull_smooth {X : Vector J N} {q : M} (hX : CMDiffAt ∞ (T% X) (d q)) :
    CMDiffAt ∞ (T% (mpullback I J d X)) q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact hX.mpullback_vectorField_preimage (f := d) (x₀ := q) d.contMDiffAt ⟨A q, (hd q).symm⟩ (by simp)

include hd hi in
theorem deriv_inner {Y Z : Vector J N} (X : Vector J N) {q : M}
    (hY : MDiffAt (T% Y) (d q)) (hZ : MDiffAt (T% Z) (d q)) :
    mvfderiv I (fun p ↦ inner ℝ (mpullback I J d Y p) (mpullback I J d Z p)) q (mpullback I J d X q) =
      mvfderiv J (fun p ↦ inner ℝ (Y p) (Z p)) (d q) (X (d q)) := by
  have he : (fun p ↦ inner ℝ (mpullback I J d Y p) (mpullback I J d Z p)) = (fun p ↦ inner ℝ (Y p) (Z p)) ∘ d :=
    funext ((inner_pull hd hi) Y Z)
  rw [he, mvfderiv_comp_apply q (mdifferentiableAt_inner_vector J hY hZ)
    (d.mdifferentiable (by simp) q), hd]
  exact congrArg _ ((map_pull hd) X q)

theorem lie_pull {X Y : Vector J N} {q : M}
    (hX : MDiffAt (T% X) (d q)) (hY : MDiffAt (T% Y) (d q)) :
    mlieBracket I (mpullback I J d X) (mpullback I J d Y) q = mpullback I J d (mlieBracket J X Y) q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold J (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold J 2 N)
  exact (mpullback_mlieBracket (f := d) (x₀ := q) hX hY d.contMDiffAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).symm

include hd hi in
theorem koszul_pull {X Y Z : Vector J N} {q : M}
    (hX : MDiffAt (T% X) (d q)) (hY : MDiffAt (T% Y) (d q))
    (hZ : MDiffAt (T% Z) (d q)) :
    koszul I (mpullback I J d X) (mpullback I J d Y) (mpullback I J d Z) q = koszul J X Y Z (d q) := by
  unfold koszul
  rw [deriv_inner hd hi X hY hZ, deriv_inner hd hi Y hZ hX, deriv_inner hd hi Z hX hY]
  simp only [lie_pull hX hZ, lie_pull hY hX, lie_pull hZ hY, inner_pull hd hi]

include hd hi in
theorem connection_pull {X Y : Vector J N} {q : M}
    (hX : MDiffAt (T% X) (d q)) (hY : MDiffAt (T% Y) (d q)) :
    connection I (mpullback I J d X) (mpullback I J d Y) q = mpullback I J d (connection J X Y) q := by
  apply (A q).injective
  rw [(map_pull hd)]
  apply ext_inner_right ℝ
  intro w
  let Z : Vector J N := extend F w
  have hZ : MDiffAt (T% Z) (d q) :=
    (contMDiffAt_extend (k := ∞) J F w).mdifferentiableAt (by simp)
  have hw : A q (mpullback I J d Z q) = w := ((map_pull hd) Z q).trans (extend_apply_self ..)
  calc
    inner ℝ (A q (connection I (mpullback I J d X) (mpullback I J d Y) q)) w =
        inner ℝ (connection I (mpullback I J d X) (mpullback I J d Y) q) (mpullback I J d Z q) := by rw [← hw, hi]
    _ = koszul I (mpullback I J d X) (mpullback I J d Y) (mpullback I J d Z) q :=
      inner_connection_eq_koszul I ((pull_mdiff hd) hX) ((pull_mdiff hd) hY) ((pull_mdiff hd) hZ)
    _ = koszul J X Y Z (d q) := (koszul_pull hd hi) hX hY hZ
    _ = inner ℝ (connection J X Y (d q)) (Z (d q)) := (inner_connection_eq_koszul J hX hY hZ).symm
    _ = inner ℝ (connection J X Y (d q)) w := by rw [show Z (d q) = w from extend_apply_self ..]

include hd hi in
theorem connection_pull_germ {X Y : Vector J N} {q : M}
    (hX : CMDiffAt ∞ (T% X) (d q)) (hY : CMDiffAt ∞ (T% Y) (d q)) :
    connection I (mpullback I J d X) (mpullback I J d Y) =ᶠ[𝓝 q] mpullback I J d (connection J X Y) := by
  filter_upwards [(d.continuous.tendsto q).eventually (eventually_mdiffAt_vector J hX),
    (d.continuous.tendsto q).eventually (eventually_mdiffAt_vector J hY)] with p hp hp'
  exact (connection_pull hd hi) hp hp'

include hd hi in
theorem curvature_pull {X Y Z : Vector J N} {q : M}
    (hX : CMDiffAt ∞ (T% X) (d q)) (hY : CMDiffAt ∞ (T% Y) (d q))
    (hZ : CMDiffAt ∞ (T% Z) (d q)) :
    curvature I (mpullback I J d X) (mpullback I J d Y) (mpullback I J d Z) q = mpullback I J d (curvature J X Y Z) q := by
  have hbr : mlieBracket I (mpullback I J d X) (mpullback I J d Y) =ᶠ[𝓝 q] mpullback I J d (mlieBracket J X Y) := by
    filter_upwards [(d.continuous.tendsto q).eventually (eventually_mdiffAt_vector J hX),
      (d.continuous.tendsto q).eventually (eventually_mdiffAt_vector J hY)] with p hp hp'
    exact lie_pull hp hp'
  have hx : mpullback I J d X =ᶠ[𝓝 q] mpullback I J d X := EventuallyEq.rfl
  have hy : mpullback I J d Y =ᶠ[𝓝 q] mpullback I J d Y := EventuallyEq.rfl
  have hz : mpullback I J d Z =ᶠ[𝓝 q] mpullback I J d Z := EventuallyEq.rfl
  rw [curvature,
    connection_congr_of_eventuallyEq I hx ((connection_pull_germ hd hi) hY hZ),
    connection_congr_of_eventuallyEq I hy ((connection_pull_germ hd hi) hX hZ),
    connection_congr_of_eventuallyEq I hbr hz,
    (connection_pull hd hi) (hX.mdifferentiableAt (by simp)) ((connection_contMDiffAt J hY hZ).mdifferentiableAt (by simp)),
    (connection_pull hd hi) (hY.mdifferentiableAt (by simp)) ((connection_contMDiffAt J hX hZ).mdifferentiableAt (by simp)),
    (connection_pull hd hi) ((contMDiffAt_mlieBracket_vector J hX hY).mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))]
  simp only [(pull_apply hd), curvature, map_sub]

include hd hi in
theorem curvature_tensor {q : M} (u v w : TangentSpace I q) :
    A q (curvature I (extend E u) (extend E v) (extend E w) q) =
      curvature J (extend F (A q u)) (extend F (A q v)) (extend F (A q w)) (d q) := by
  let X : Vector J N := extend F (A q u)
  let Y : Vector J N := extend F (A q v)
  let Z : Vector J N := extend F (A q w)
  have hx : mpullback I J d X q = u := (A q).injective (((map_pull hd) X q).trans (extend_apply_self ..))
  have hy : mpullback I J d Y q = v := (A q).injective (((map_pull hd) Y q).trans (extend_apply_self ..))
  have hz : mpullback I J d Z q = w := (A q).injective (((map_pull hd) Z q).trans (extend_apply_self ..))
  have hsX : CMDiffAt ∞ (T% X) (d q) := contMDiffAt_extend J F (A q u)
  have hsY : CMDiffAt ∞ (T% Y) (d q) := contMDiffAt_extend J F (A q v)
  have hsZ : CMDiffAt ∞ (T% Z) (d q) := contMDiffAt_extend J F (A q w)
  have he := curvature_eq_extend I ((pull_smooth hd) hsX) ((pull_smooth hd) hsY) ((pull_smooth hd) hsZ)
  rw [hx, hy, hz] at he
  rw [← he, (curvature_pull hd hi) hsX hsY hsZ, (map_pull hd)]

include hd hi in
theorem ricci_map (q : M) (u v : TangentSpace I q) :
    ricci J (d q) (A q u) (A q v) = ricci I q u v := by
  obtain ⟨Rm, hem, htm⟩ := exists_ricci_endomorphism I q u v
  obtain ⟨Rn, hen, htn⟩ := exists_ricci_endomorphism J (d q) (A q u) (A q v)
  have he : (A q).toLinearEquiv.conj Rm = Rn := by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := (A q).surjective z
    change A q (Rm ((A q).symm (A q w))) = Rn (A q w)
    rw [ContinuousLinearEquiv.symm_apply_apply, hem, hen]
    exact curvature_tensor hd hi w u v
  rw [htn, htm, ← he, LinearMap.trace_conj']

include hd hi in
theorem einstein_iff : einstein I (M := M) ↔ einstein J (M := N) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro z u v
    obtain ⟨q, rfl⟩ := d.surjective z
    obtain ⟨u, rfl⟩ := (A q).surjective u
    obtain ⟨v, rfl⟩ := (A q).surjective v
    change ricci J (d q) (A q u) (A q v) = c * inner ℝ (A q u) (A q v)
    rw [ricci_map hd hi q u v, hi q u v, hc q u v]
  · rintro ⟨c, hc⟩
    exact ⟨c, fun q u v ↦ by rw [← (ricci_map hd hi) q, hc, hi]⟩

include hd hi in
/-- The Hamiltonian is preserved by the cotangent lift of an isometry. -/
theorem hamiltonian_lift (z : Cotangent I M) :
    hamiltonian J (M := N) ⟨d z.1, z.2.comp (A z.1).symm.toContinuousLinearMap⟩ = hamiltonian I z := by
  letI : FiniteDimensional ℝ (TangentSpace I z.1) := inferInstanceAs (FiniteDimensional ℝ E)
  letI : CompleteSpace (TangentSpace I z.1) := FiniteDimensional.complete ℝ _
  letI : FiniteDimensional ℝ (TangentSpace J (d z.1)) := inferInstanceAs (FiniteDimensional ℝ F)
  letI : CompleteSpace (TangentSpace J (d z.1)) := FiniteDimensional.complete ℝ _
  let u := (InnerProductSpace.toDual ℝ (TangentSpace I z.1)).symm z.2
  let α : TangentSpace J (d z.1) →L[ℝ] ℝ := z.2.comp (A z.1).symm.toContinuousLinearMap
  let v := (InnerProductSpace.toDual ℝ (TangentSpace J (d z.1))).symm α
  have huv : A z.1 u = v := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨w, rfl⟩ := (A z.1).surjective w
    rw [hi]
    change inner ℝ ((InnerProductSpace.toDual ℝ _).symm z.2) w =
      inner ℝ ((InnerProductSpace.toDual ℝ _).symm α) (A z.1 w)
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    change z.2 w = z.2 ((A z.1).symm (A z.1 w))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  change ricci J (d z.1) v v / inner ℝ v v = ricci I z.1 u u / inner ℝ u u
  rw [← huv, ricci_map hd hi, hi]

end HamiltonianTransport

end

section

namespace HamiltonianDescent.FaseRiduzione

open OMA.S_mo_473763 Bundle FiberBundle Set Filter
open scoped Manifold Bundle ContDiff Topology

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (L : W ≃L[ℝ] E)

theorem omega_invariant (v w : Phase W) :
    omega ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) v) ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) w) = omega v w := by
  change w.2 (L.symm (L v.1)) - v.2 (L.symm (L w.1)) = w.2 v.1 - v.2 w.1
  simp

theorem omega_pullback (v : Phase W) :
    (omega ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) v)).comp ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))).toContinuousLinearMap = omega v := by
  exact ContinuousLinearMap.ext (omega_invariant L v)

theorem hasFDerivAt_phase_pullback {H : Phase E → ℝ} {x v : Phase W}
    (h : HasFDerivAt H (omega ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) v)) ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) x)) :
    HasFDerivAt (H ∘ (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))) (omega v) x := by
  rw [← omega_pullback L v]
  exact h.comp x ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))).hasFDerivAt

variable {K H N M : Type*} [TopologicalSpace K] [TopologicalSpace H]
  (J : ModelWithCorners ℝ W K) (I : ModelWithCorners ℝ E H)
  [TopologicalSpace N] [ChartedSpace K N] [TopologicalSpace M] [ChartedSpace H M]
  (e : N ≃ₜ M)

theorem cotangent_ne_zero (z : Cotangent J N) :
    (⟨e z.1, z.2.comp L.symm.toContinuousLinearMap⟩ : Cotangent I M).2 ≠ 0 ↔ z.2 ≠ 0 := by
  apply not_congr
  let p : W →L[ℝ] ℝ := z.2
  change p.comp L.symm.toContinuousLinearMap = 0 ↔ p = 0
  constructor
  · intro h
    ext x
    have := congrArg (fun T : E →L[ℝ] ℝ => T (L x)) h
    simpa using this
  · intro h
    exact h ▸ rfl

variable [IsManifold J ∞ N] [IsManifold I ∞ M]

theorem cotangent_chart_fst (a z : Cotangent J N) :
    (extChartAt (cotangentModel J) a z).1 = extChartAt J a.1 z.1 := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply]

theorem cotangent_chart_snd (a z : Cotangent J N) :
    (extChartAt (cotangentModel J) a z).2 =
      z.2.comp ((trivializationAt W (TangentSpace J) a.1).symmL ℝ z.1) := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

theorem cotangent_chart_source (a z : Cotangent J N) :
    z ∈ (extChartAt (cotangentModel J) a).source ↔ z.1 ∈ (chartAt K a.1).source := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply]

variable [J.Boundaryless] [I.Boundaryless]
variable (hchart : ∀ a q, extChartAt I (e a) (e q) = L (extChartAt J a q))
  (hinv : ∀ a w, (extChartAt I (e a)).symm (L w) = e ((extChartAt J a).symm w))
  (hsource : ∀ a q, e q ∈ (chartAt H (e a)).source ↔ q ∈ (chartAt K a).source)

include hchart hinv in
theorem tangent_change (a b q : N) (v : W) :
    tangentCoordChange I (e a) (e b) (e q) (L v) = L (tangentCoordChange J a b q v) := by
  let f := extChartAt J b ∘ (extChartAt J a).symm
  have heq : extChartAt I (e b) ∘ (extChartAt I (e a)).symm = L ∘ f ∘ L.symm := by
    funext y
    obtain ⟨w, rfl⟩ := L.surjective y
    simp only [Function.comp_apply, hinv, hchart, ContinuousLinearEquiv.symm_apply_apply, f]
  simp only [tangentCoordChange, tangentBundleCore_coordChange_achart,
    ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  rw [heq, hchart, L.comp_fderiv, L.symm.comp_right_fderiv]
  simp [f]

include hchart hinv hsource in
theorem symmL_map (a q : N) (hq : q ∈ (chartAt K a).source) (v : W) :
    L (((trivializationAt W (TangentSpace J) a).symmL ℝ q) v) =
      ((trivializationAt E (TangentSpace I) (e a)).symmL ℝ (e q)) (L v) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hq,
      TangentBundle.symmL_trivializationAt_eq_core ((hsource a q).mpr hq)]
  exact (tangent_change L J I e hchart hinv a q q v).symm

include hchart hinv hsource in
theorem cotangent_chart_map (a z : Cotangent J N) (hz : z.1 ∈ (chartAt K a.1).source) :
    extChartAt (cotangentModel I) (⟨e a.1, a.2.comp L.symm.toContinuousLinearMap⟩ : Cotangent I M) (⟨e z.1, z.2.comp L.symm.toContinuousLinearMap⟩ : Cotangent I M) =
      (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (extChartAt (cotangentModel J) a z) := by
  apply Prod.ext
  · exact (cotangent_chart_fst I _ _).trans ((hchart a.1 z.1).trans
      (congrArg L (cotangent_chart_fst J a z).symm))
  · ext y
    obtain ⟨w, rfl⟩ := L.surjective y
    change (extChartAt (cotangentModel I) _ _).2 (L w) =
      (extChartAt (cotangentModel J) a z).2 (L.symm (L w))
    rw [cotangent_chart_snd I, cotangent_chart_snd J, L.symm_apply_apply]
    change z.2 (L.symm (((trivializationAt E (TangentSpace I) (e a.1)).symmL ℝ (e z.1)) (L w))) =
      z.2 (((trivializationAt W (TangentSpace J) a.1).symmL ℝ z.1) w)
    exact congrArg z.2 ((congrArg L.symm (symmL_map L J I e hchart hinv hsource a.1 z.1 hz w).symm).trans
      (L.symm_apply_apply _))


theorem contMDiff_of_chart_map (P : W ≃L[ℝ] E) (f : N → M)
    (hs : ∀ a z, z ∈ (extChartAt J a).source → f z ∈ (extChartAt I (f a)).source)
    (hc : ∀ a z, z ∈ (extChartAt J a).source →
      extChartAt I (f a) (f z) = P (extChartAt J a z)) : ContMDiff J I ∞ f := by
  intro a
  let c := extChartAt J a
  let d := extChartAt I (f a)
  have he : f =ᶠ[𝓝 a] d.symm ∘ P ∘ c := by
    filter_upwards [(isOpen_extChartAt_source (I := J) a).mem_nhds (mem_extChartAt_source a)] with z hz
    change f z = d.symm (P (c z))
    rw [← hc a z hz]
    exact (d.left_inv (hs a z hz)).symm
  have ht : P (c a) ∈ d.target := by
    rw [← hc a a (mem_extChartAt_source a)]
    exact d.map_source (mem_extChartAt_source _)
  have hsmooth : ContMDiffAt 𝓘(ℝ, E) I ∞ d.symm (P (c a)) :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds ht)
  exact (hsmooth.comp a (P.contDiff.contMDiff.contMDiffAt.comp a contMDiffAt_extChartAt)).congr_of_eventuallyEq he

include hchart hinv hsource in
theorem exists_cotangentDiffeomorph :
    ∃ d : Cotangent J N ≃ₘ⟮cotangentModel J, cotangentModel I⟯ Cotangent I M,
      (∀ z, d z = (⟨e z.1, z.2.comp L.symm.toContinuousLinearMap⟩ : Cotangent I M)) ∧
      (∀ a z, d z ∈ (extChartAt (cotangentModel I) (d a)).source ↔
        z ∈ (extChartAt (cotangentModel J) a).source) ∧
      (∀ a z, z ∈ (extChartAt (cotangentModel J) a).source →
        extChartAt (cotangentModel I) (d a) (d z) =
          (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (extChartAt (cotangentModel J) a z)) ∧
      (∀ z, (d z).2 ≠ 0 ↔ z.2 ≠ 0) := by
  let f : Cotangent J N ≃ Cotangent I M := {
    toFun z := ⟨e z.1, z.2.comp L.symm.toContinuousLinearMap⟩
    invFun z := ⟨e.symm z.1, z.2.comp L.toContinuousLinearMap⟩
    left_inv := by
      rintro ⟨q, p⟩
      apply Bundle.TotalSpace.ext (e.symm_apply_apply q)
      change HEq (((p : W →L[ℝ] ℝ).comp L.symm.toContinuousLinearMap).comp L.toContinuousLinearMap) (p : W →L[ℝ] ℝ)
      apply heq_of_eq
      ext x
      exact congrArg p (L.symm_apply_apply x)
    right_inv := by
      rintro ⟨q, p⟩
      apply Bundle.TotalSpace.ext (e.apply_symm_apply q)
      change HEq (((p : E →L[ℝ] ℝ).comp L.toContinuousLinearMap).comp L.symm.toContinuousLinearMap) (p : E →L[ℝ] ℝ)
      apply heq_of_eq
      ext x
      exact congrArg p (L.apply_symm_apply x) }
  let P := (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
  have hs (a z : Cotangent J N) :
      f z ∈ (extChartAt (cotangentModel I) (f a)).source ↔
      z ∈ (extChartAt (cotangentModel J) a).source := by
    rw [cotangent_chart_source I, cotangent_chart_source J]
    exact hsource _ _
  have hc (a z : Cotangent J N) (hz : z ∈ (extChartAt (cotangentModel J) a).source) :
      extChartAt (cotangentModel I) (f a) (f z) = P (extChartAt (cotangentModel J) a z) :=
    cotangent_chart_map L J I e hchart hinv hsource a z ((cotangent_chart_source J a z).mp hz)
  refine ⟨{toEquiv := f, contMDiff_toFun := ?_, contMDiff_invFun := ?_},
    fun _ => rfl, hs, hc, cotangent_ne_zero L J I e⟩
  · exact contMDiff_of_chart_map (cotangentModel J) (cotangentModel I) P f (fun a z => (hs a z).mpr) hc
  · apply contMDiff_of_chart_map (cotangentModel I) (cotangentModel J) P.symm f.symm
    · intro a z
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨z, rfl⟩ := f.surjective z
      simpa only [Equiv.symm_apply_apply] using (hs a z).mp
    · intro a z
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨z, rfl⟩ := f.surjective z
      intro hz
      simp only [Equiv.symm_apply_apply, hc a z ((hs a z).mp hz), ContinuousLinearEquiv.symm_apply_apply]

theorem obeys_of_cotangent_chart_map
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun q : N => TangentSpace J q)]
    [RiemannianBundle (fun q : M => TangentSpace I q)]
    (f : Cotangent J N ≃ₘ⟮cotangentModel J, cotangentModel I⟯ Cotangent I M)
    (hs : ∀ a z, z ∈ (extChartAt (cotangentModel J) a).source →
      f z ∈ (extChartAt (cotangentModel I) (f a)).source)
    (hc : ∀ a z, z ∈ (extChartAt (cotangentModel J) a).source →
      extChartAt (cotangentModel I) (f a) (f z) = (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (extChartAt (cotangentModel J) a z))
    (hH : ∀ z, hamiltonian I (f z) = hamiltonian J z)
    (hn : ∀ z, (f z).2 ≠ 0 ↔ z.2 ≠ 0)
    (X : Vector (cotangentModel J) (Cotangent J N)) (Y : Vector (cotangentModel I) (Cotangent I M))
    (hrel : ∀ z, mfderiv (cotangentModel J) (cotangentModel I) f z (X z) = Y (f z))
    (hy : obeysHamiltonianEquation I Y) : obeysHamiltonianEquation J X := by
  intro a z hnz hz
  let c := extChartAt (cotangentModel J) a
  let d := extChartAt (cotangentModel I) (f a)
  let P := (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
  have he : (d ∘ f) =ᶠ[𝓝 z] P ∘ c := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hz] with w hw
    exact hc a w hw
  have hv := he.mfderiv_eq (I := cotangentModel J) (I' := 𝓘(ℝ, Phase E))
  have hd' : MDifferentiableAt (cotangentModel I) 𝓘(ℝ, Phase E) d (f z) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hs a z hz)
  have hc' : MDifferentiableAt (cotangentModel J) 𝓘(ℝ, Phase W) c z :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)
  rw [mfderiv_comp z (I' := cotangentModel I) hd'
    (f.mdifferentiable (by simp) z),
    mfderiv_comp z (I' := 𝓘(ℝ, Phase W)) P.mdifferentiableAt
      hc', P.mfderiv_eq] at hv
  have hv' := DFunLike.congr_fun hv (X z)
  simp only [ContinuousLinearMap.comp_apply, hrel] at hv'
  have h := hy (f a) (f z) ((hn z).mpr hnz) (hs a z hz)
  change HasFDerivAt (hamiltonian I ∘ d.symm) (omega _) (d (f z)) at h
  rw [hv', hc a z hz] at h
  apply (hasFDerivAt_phase_pullback L h).congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds' (I := cotangentModel J) (c.map_source hz)] with w hw
  change hamiltonian J (c.symm w) = hamiltonian I (d.symm (P w))
  have hcs := c.map_target hw
  have hd : d (f (c.symm w)) = P w := (hc a (c.symm w) hcs).trans (congrArg P (c.right_inv hw))
  rw [← hd, d.left_inv (hs a _ hcs), hH]


end HamiltonianDescent.FaseRiduzione

end

section

namespace OMA.S_mo_473763

open Set
open scoped ContDiff Manifold

section IntegralCurve

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]

/-- Composing with a differentiable map takes integral curves to integral curves
of the related vector field, with the original time parameter. -/
theorem isMIntegralCurveAt_comp_of_related
    {f : M → N} (hf : MDifferentiable I J f) {X : Vector I M} {Y : Vector J N}
    (hrelated : ∀ z, mfderiv I J f z (X z) = Y (f z))
    {γ : ℝ → M} {t₀ : ℝ} (hγ : IsMIntegralCurveAt (I := I) γ X t₀) :
    IsMIntegralCurveAt (I := J) (f ∘ γ) Y t₀ := by
  refine hγ.mono (fun t ht ↦ ?_)
  have hcomp := (hf (γ t)).hasMFDerivAt.comp t ht
  refine hcomp.congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro a
  change mfderiv I J f (γ t) (SMul.smul (M := ℝ) a (X (γ t))) =
    SMul.smul (M := ℝ) a (Y (f (γ t)))
  exact ((mfderiv I J f (γ t)).map_smul a (X (γ t))).trans
    (congrArg (SMul.smul (M := ℝ) a) (hrelated (γ t)))

end IntegralCurve

section Cotangent

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

variable (e : Cotangent I M ≃ₘ^∞⟮cotangentModel I, cotangentModel J⟯ Cotangent J N)

/-- Evaluating the pushed-forward field at `e z` uses the derivative of `e` at `z`. -/
theorem transportCotangentField_related (X : Vector (cotangentModel I) (Cotangent I M))
    (z : Cotangent I M) :
    mfderiv (cotangentModel I) (cotangentModel J) e z (X z) =
      mfderiv (cotangentModel I) (cotangentModel J) e (e.symm (e z)) (X (e.symm (e z))) :=
  congrArg (fun w : Cotangent I M ↦
    (mfderiv (cotangentModel I) (cotangentModel J) e w (X w) : Phase F))
    (e.symm_apply_apply z).symm

/-- A cotangent diffeomorphism preserving the punctured bundle maps trajectories
of related vector fields to trajectories on the same set of times. -/
theorem isTrajectoryOn_comp_of_related
    (hnonzero : ∀ z, (e z).2 ≠ 0 ↔ z.2 ≠ 0)
    {X : Vector (cotangentModel I) (Cotangent I M)}
    {Y : Vector (cotangentModel J) (Cotangent J N)}
    (hrelated : ∀ z, mfderiv (cotangentModel I) (cotangentModel J) e z (X z) = Y (e z))
    {γ : ℝ → Cotangent I M} {S : Set ℝ} (hγ : isTrajectoryOn I X γ S) :
    isTrajectoryOn J Y (e ∘ γ) S := by
  intro t ht
  obtain ⟨hnt, hcurve⟩ := hγ t ht
  exact ⟨(hnonzero (γ t)).2 hnt,
    isMIntegralCurveAt_comp_of_related (e.mdifferentiable (by simp)) hrelated hcurve⟩

/-- Related fields on diffeomorphic cotangent bundles inherit stationarity or a
return trajectory at every point off the zero section. -/
theorem periodicOrStationary_of_related
    (hnonzero : ∀ z, (e z).2 ≠ 0 ↔ z.2 ≠ 0)
    {X : Vector (cotangentModel I) (Cotangent I M)}
    {Y : Vector (cotangentModel J) (Cotangent J N)}
    (hrelated : ∀ z, mfderiv (cotangentModel I) (cotangentModel J) e z (X z) = Y (e z))
    (hX : periodicOrStationary I X) : periodicOrStationary J Y := by
  intro w hw
  have he : Function.Surjective (e : Cotangent I M → Cotangent J N) := e.toEquiv.surjective
  obtain ⟨z, rfl⟩ := he w
  rcases hX z ((hnonzero z).1 hw) with hzero | ⟨T, hT, γ, hfirst, hlast, hγ⟩
  · left
    rw [← hrelated z, hzero, map_zero]
  · right
    exact ⟨T, hT, e ∘ γ, congrArg e hfirst, congrArg e hlast,
      isTrajectoryOn_comp_of_related e hnonzero hrelated hγ⟩

/-- The explicit pushed-forward field has the periodic-or-stationary property. -/
theorem periodicOrStationary_transportCotangentField
    (hnonzero : ∀ z, (e z).2 ≠ 0 ↔ z.2 ≠ 0)
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : periodicOrStationary I X) :
    periodicOrStationary J (fun w ↦
      mfderiv (cotangentModel I) (cotangentModel J) e (e.symm w) (X (e.symm w))) := by
  apply periodicOrStationary_of_related e hnonzero ?_ hX
  exact transportCotangentField_related e X

end Cotangent

end OMA.S_mo_473763

end

section

open Bundle FiberBundle Metric OMA.S_mo_473763
open scoped Bundle ContDiff Manifold

namespace TaghaviTransport

universe u v w

theorem periodicExample_to_type0 : periodicExample.{u, v, w} → periodicExample.{0, 0, 0} := by
  rintro ⟨E, H, M, gE, nE, fE, tH, I, bI, tM, cM, mM, sM, kM, h⟩
  letI := gE
  letI := nE
  letI := fE
  letI := tH
  letI := bI
  letI := tM
  letI := cM
  letI := mM
  letI := sM
  letI := kM
  rcases h with ⟨hNo, gM, hgM, X, hX, hP⟩
  letI := gM
  letI := hgM
  letI : Small.{0} M := (TaghaviUniverseAudit.small_of_connected_riemannian_manifold I).2.2
  let N := Shrink.{0} M
  let e : N ≃ₜ M := (Shrink.homeomorph M).symm
  letI : T2Space N := e.symm.t2Space
  letI : ConnectedSpace N := e.connectedSpace_iff.mpr inferInstance
  let W := Fin (Module.finrank ℝ E) → ℝ
  let L : W ≃L[ℝ] E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm :
      E ≃L[ℝ] W).symm
  obtain ⟨cN, hN, hcharts, hinverse, hsources⟩ := exists_transported_atlas I L.symm e
  letI := cN
  letI := hN
  let J := 𝓘(ℝ, W)
  have hforward (a q : N) : extChartAt I (e a) (e q) = L (extChartAt J a q) := by
    rw [hcharts a q, L.apply_symm_apply]
  have hbackward (a q : M) : extChartAt J (e.symm a) (e.symm q) = L.symm (extChartAt I a q) := by
    simpa only [e.apply_symm_apply] using hcharts (e.symm a) (e.symm q)
  have hinv (a : N) (v : W) :
      (extChartAt I (e a)).symm (L v) = e ((extChartAt J a).symm v) := by
    simpa only [e.apply_symm_apply, L.symm_symm] using (congrArg e (hinverse a v)).symm
  have hsrc (a q : N) : e q ∈ (chartAt H (e a)).source ↔ q ∈ (chartAt W a).source :=
    (by simpa only [extChartAt_source] using (hsources a q).symm)
  obtain ⟨hs, hd⟩ := regular_of_linear_chart_formula J I e e.continuous L.toContinuousLinearMap hforward
  obtain ⟨hs', hd'⟩ :=
    regular_of_linear_chart_formula I J e.symm e.symm.continuous L.symm.toContinuousLinearMap hbackward
  let d : N ≃ₘ⟮J, I⟯ M := ⟨e.toEquiv, hs, hs'⟩
  have htriv (a q : N) (hq : q ∈ (extChartAt J a).source) (v : W) :
      L ((trivializationAt W (TangentSpace J) a).symmL ℝ q v) =
        (trivializationAt E (TangentSpace I) (e a)).symmL ℝ (e q) (L v) :=
    HamiltonianDescent.FaseRiduzione.symmL_map L J I e hforward hinv hsrc a q
      (by simpa only [extChartAt_source] using hq) v
  have htriv' (a q : M) (hq : q ∈ (extChartAt I a).source) (v : E) :
      L.symm ((trivializationAt E (TangentSpace I) a).symmL ℝ q v) =
        (trivializationAt W (TangentSpace J) (e.symm a)).symmL ℝ (e.symm q) (L.symm v) := by
    have hinv' (p : M) (w : E) :
        (extChartAt J (e.symm p)).symm (L.symm w) = e.symm ((extChartAt I p).symm w) := by
      simpa only [e.apply_symm_apply, L.symm_symm, L.apply_symm_apply] using
        hinverse (e.symm p) (L.symm w)
    have hsrc' (p r : M) : e.symm r ∈ (chartAt W (e.symm p)).source ↔ r ∈ (chartAt H p).source := by
      simpa only [e.apply_symm_apply] using (hsrc (e.symm p) (e.symm r)).symm
    exact HamiltonianDescent.FaseRiduzione.symmL_map L.symm I J e.symm hbackward hinv' hsrc' a q
      (by simpa only [extChartAt_source] using hq) v
  refine ⟨W, W, N, inferInstance, inferInstance, inferInstance, inferInstance, J, inferInstance,
    inferInstance, cN, hN, inferInstance, inferInstance, ?_, ?_⟩
  · rintro ⟨gN, hgN, hEinstein⟩
    letI := gN
    letI := hgN
    have hsources' (a q : M) : q ∈ (extChartAt I a).source ↔
        e.symm q ∈ (extChartAt J (e.symm a)).source := by
      simpa only [e.apply_symm_apply] using (hsources (e.symm a) (e.symm q)).symm
    obtain ⟨gM', hgM', hInner'⟩ :=
      TaghaviMetricTransport.exists_transported_metric e.symm L.symm hs' hsources' htriv'
    letI := gM'
    letI := hgM'
    exact hNo ⟨gM', hgM', (HamiltonianTransport.einstein_iff (d := d.symm)
      (A := fun _ => L.symm) hd' (fun q u v => (hInner' q u v).symm)).mpr hEinstein⟩
  · obtain ⟨gN, hgN, hInner⟩ :=
      TaghaviMetricTransport.exists_transported_metric e L hs hsources htriv
    letI := gN
    letI := hgN
    obtain ⟨f, hf, hfs, hfc, hfn⟩ :=
      HamiltonianDescent.FaseRiduzione.exists_cotangentDiffeomorph L J I e hforward hinv hsrc
    have hHam (z : Cotangent J N) : hamiltonian I (f z) = hamiltonian J z := by
      rw [hf]
      exact HamiltonianTransport.hamiltonian_lift (d := d)
        (A := fun _ => L) hd (fun q u v => (hInner q u v).symm) z
    let Y : Vector (cotangentModel J) (Cotangent J N) := fun z =>
      mfderiv (cotangentModel I) (cotangentModel J) f.symm (f z) (X (f z))
    have hY (z : Cotangent J N) :
        mfderiv (cotangentModel J) (cotangentModel I) f z (Y z) = X (f z) := by
      have h := mfderiv_comp (f z) (f.mdifferentiable (by simp) (f.symm (f z)))
        (f.symm.mdifferentiable (by simp) (f z))
      rw [show (f : Cotangent J N → Cotangent I M) ∘ f.symm = id from funext f.apply_symm_apply,
        mfderiv_id, f.symm_apply_apply] at h
      exact (DFunLike.congr_fun h (X (f z))).symm
    have hfn' (z : Cotangent I M) : (f.symm z).2 ≠ 0 ↔ z.2 ≠ 0 := by
      exact (hfn (f.symm z)).symm.trans
        (Iff.of_eq (congrArg (fun w : Cotangent I M => w.2 ≠ 0) (f.apply_symm_apply z)))
    exact ⟨gN, hgN, Y, HamiltonianDescent.FaseRiduzione.obeys_of_cotangent_chart_map L J I f
      (fun a z hz => (hfs a z).mpr hz) hfc hHam hfn Y X hY hX,
      periodicOrStationary_transportCotangentField f.symm hfn' hP⟩

end TaghaviTransport

end

open Bundle Metric OMA.S_mo_473763
open scoped ContDiff Manifold

namespace OMA.R_mo_473763_R1

def H1 : Prop := ¬ periodicExample.{0, 0, 0}

def H2 : Prop :=
  ¬ admitsEinsteinMetric ((𝓡 2).prod (𝓡 1))
    (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

def H3 : Prop :=
  let J := (𝓡 2).prod (𝓡 1)
  let M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  ∃ _g : RiemannianBundle (fun q : M ↦ TangentSpace J q),
    ∃ _ : IsContMDiffRiemannianBundle J ∞
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) (fun q : M ↦ TangentSpace J q),
      ∃ X : Vector (cotangentModel J) (Cotangent J M),
        obeysHamiltonianEquation J X ∧ compactOrbits J X

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_473763.main := by
  intro hperiodic hnoEinstein hcompact
  refine ⟨fun h => hperiodic (TaghaviTransport.periodicExample_to_type0 h), ?_⟩
  letI : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  letI : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  refine ⟨EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
    ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)),
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    inferInstance, inferInstance, inferInstance, inferInstance, (𝓡 2).prod (𝓡 1),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  exact ⟨hnoEinstein, hcompact⟩

end OMA.R_mo_473763_R1
