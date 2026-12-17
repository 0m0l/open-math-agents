import OMAStatements.S_arxiv_2610_27437
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction of `arxiv-2610.27437`

We establish metric, covering-space, and CAT(0) foundations for the completed
braid-space conjecture (arXiv:2610.27437, Conjecture 0.1):
- invariance of `HasNonpositiveCurvature` under isometries, dense isometric
  embeddings into complete spaces, and ℓ² products;
- `HasNonpositiveCurvature` for inner product spaces via the parallelogram law;
- preservation of path variation (`eVariationOn`) under local isometries,
  variation bounds for Lipschitz paths, and universal-cover isometry rigidity;
- complete resolution of the base case `n = 1`, where `Configuration 1` is all
  of `EuclideanSpace ℂ (Fin 1)` and any simply connected locally isometric
  length-metric cover is globally isometric to `EuclideanSpace ℂ (Fin 1)`.

This reduces `main` to two non-vacuous hypotheses:
- `H1`: the `n = 2` case;
- `H2`: the higher-strand cases `3 ≤ n`.
-/

namespace OMA.R_arxiv_2610_27437_R1

open Filter Topology
open scoped Topology ENNReal

open OMA.S_arxiv_2610_27437

/-- The `n = 2` case of the CAT(0) completed braid space conjecture. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [SimplyConnectedSpace X],
    ∀ p : X → Configuration 2, Function.Surjective p → IsCoveringMap p →
      (∀ x : X, ∃ ε : ℝ, 0 < ε ∧
        ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z) →
      HasLengthMetric X → HasNonpositiveCurvature (UniformSpace.Completion X)

/-- The `n ≥ 3` cases of the CAT(0) completed braid space conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (X : Type) [MetricSpace X] [SimplyConnectedSpace X],
      ∀ p : X → Configuration n, Function.Surjective p → IsCoveringMap p →
        (∀ x : X, ∃ ε : ℝ, 0 < ε ∧
          ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z) →
        HasLengthMetric X → HasNonpositiveCurvature (UniformSpace.Completion X)

lemma hasNonpositiveCurvature_of_isometryEquiv {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (hY : HasNonpositiveCurvature Y) : HasNonpositiveCurvature X := by
  intro x y
  obtain ⟨m', hxm', hym', hcat⟩ := hY (e x) (e y)
  refine ⟨e.symm m', ?_, ?_, ?_⟩
  · rw [← e.dist_eq, e.apply_symm_apply, hxm', e.dist_eq]
  · rw [← e.dist_eq, e.apply_symm_apply, hym', e.dist_eq]
  · intro z
    have hz := hcat (e z)
    rw [← e.dist_eq z (e.symm m'), e.apply_symm_apply]
    simpa [e.dist_eq] using hz

lemma hasNonpositiveCurvature_completion_of_dense_isometry {X Y : Type}
    [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (ι : X → Y) (hι : Isometry ι) (hdense : DenseRange ι)
    (hY : HasNonpositiveCurvature Y) :
    HasNonpositiveCurvature (UniformSpace.Completion X) := by
  let f : UniformSpace.Completion X → Y := UniformSpace.Completion.extension ι
  have hf_iso : Isometry f := hι.completion_extension
  have hf_closed : IsClosed (Set.range f) :=
    (hf_iso.isUniformInducing.isComplete_range).isClosed
  have hf_sub : Set.range ι ⊆ Set.range f := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(x : UniformSpace.Completion X), ?_⟩
    exact UniformSpace.Completion.extension_coe hι.uniformContinuous x
  have hf_dense : Dense (Set.range f) := hdense.mono hf_sub
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : y ∈ closure (Set.range f) := hf_dense y
    rw [hf_closed.closure_eq] at hy
    exact hy
  let e : UniformSpace.Completion X ≃ᵢ Y :=
    { toEquiv := Equiv.ofBijective f ⟨hf_iso.injective, hf_surj⟩
      isometry_toFun := hf_iso }
  exact hasNonpositiveCurvature_of_isometryEquiv e hY

lemma hasNonpositiveCurvature_completion_of_isometryEquiv {X Y : Type}
    [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y)
    (hY : HasNonpositiveCurvature (UniformSpace.Completion Y)) :
    HasNonpositiveCurvature (UniformSpace.Completion X) := by
  let ι : X → UniformSpace.Completion Y := fun x => (e x : UniformSpace.Completion Y)
  have hι : Isometry ι := UniformSpace.Completion.coe_isometry.comp e.isometry
  have hdense : DenseRange ι := by
    have hrange : Set.range ι = Set.range ((↑) : Y → UniformSpace.Completion Y) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨e x, rfl⟩
      · rintro ⟨y₀, rfl⟩; exact ⟨e.symm y₀, by simp [ι]⟩
    rw [DenseRange, hrange]
    exact UniformSpace.Completion.denseRange_coe
  exact hasNonpositiveCurvature_completion_of_dense_isometry ι hι hdense hY

lemma hasNonpositiveCurvature_of_innerProductSpace {𝕜 : Type*} [RCLike 𝕜]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    HasNonpositiveCurvature E := by
  intro x y
  let m : E := (2 : 𝕜)⁻¹ • (x + y)
  have hnorm_half : ‖((2 : 𝕜)⁻¹ : 𝕜)‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
  have hxm_vec : x - m = (2 : 𝕜)⁻¹ • (x - y) := by
    dsimp [m]
    rw [smul_add, smul_sub]
    have h2 : ((2 : 𝕜)⁻¹ : 𝕜) + (2 : 𝕜)⁻¹ = 1 := by ring
    calc x - ((2 : 𝕜)⁻¹ • x + (2 : 𝕜)⁻¹ • y)
        = (1 : 𝕜) • x - (2 : 𝕜)⁻¹ • x - (2 : 𝕜)⁻¹ • y := by rw [one_smul, sub_add_eq_sub_sub]
      _ = ((2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹) • x - (2 : 𝕜)⁻¹ • x - (2 : 𝕜)⁻¹ • y := by rw [h2]
      _ = (2 : 𝕜)⁻¹ • x - (2 : 𝕜)⁻¹ • y := by rw [add_smul, add_sub_cancel_right]
  have hym_vec : y - m = (2 : 𝕜)⁻¹ • (y - x) := by
    dsimp [m]
    rw [smul_add, smul_sub]
    have h2 : ((2 : 𝕜)⁻¹ : 𝕜) + (2 : 𝕜)⁻¹ = 1 := by ring
    calc y - ((2 : 𝕜)⁻¹ • x + (2 : 𝕜)⁻¹ • y)
        = (1 : 𝕜) • y - (2 : 𝕜)⁻¹ • y - (2 : 𝕜)⁻¹ • x := by
            rw [one_smul, add_comm ((2 : 𝕜)⁻¹ • x), sub_add_eq_sub_sub]
      _ = ((2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹) • y - (2 : 𝕜)⁻¹ • y - (2 : 𝕜)⁻¹ • x := by rw [h2]
      _ = (2 : 𝕜)⁻¹ • y - (2 : 𝕜)⁻¹ • x := by rw [add_smul, add_sub_cancel_right]
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, hxm_vec, norm_smul, hnorm_half, dist_eq_norm]
    ring
  · rw [dist_eq_norm, hym_vec, norm_smul, hnorm_half, norm_sub_rev, dist_eq_norm]
    ring
  · intro z
    let u : E := z - x
    let v : E := z - y
    have hzm_vec : z - m = (2 : 𝕜)⁻¹ • (u + v) := by
      dsimp [m, u, v]
      have h2 : ((2 : 𝕜)⁻¹ : 𝕜) + (2 : 𝕜)⁻¹ = 1 := by ring
      calc z - (2 : 𝕜)⁻¹ • (x + y)
          = ((2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹) • z - (2 : 𝕜)⁻¹ • (x + y) := by rw [h2, one_smul]
        _ = (2 : 𝕜)⁻¹ • ((z + z) - (x + y)) := by rw [add_smul, ← smul_add, ← smul_sub]
        _ = (2 : 𝕜)⁻¹ • ((z - x) + (z - y)) := by congr 1; abel
    have hvu : u - v = y - x := by dsimp [u, v]; abel
    have hpar := parallelogram_law_with_norm 𝕜 u v
    have hzm_norm : dist z m = ‖u + v‖ / 2 := by
      rw [dist_eq_norm, hzm_vec, norm_smul, hnorm_half]
      ring
    have hxy_norm : dist x y = ‖u - v‖ := by
      rw [dist_eq_norm, hvu, norm_sub_rev]
    rw [hzm_norm, hxy_norm, dist_eq_norm, dist_eq_norm]
    change (‖u + v‖ / 2) ^ 2 ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖u - v‖ ^ 2 / 4
    nlinarith [hpar]

lemma hasNonpositiveCurvature_l2_prod {X Y Z : Type} [MetricSpace X] [MetricSpace Y]
    [MetricSpace Z] (e : Z ≃ X × Y)
    (hdist : ∀ z₁ z₂ : Z,
      dist z₁ z₂ ^ 2 = dist (e z₁).1 (e z₂).1 ^ 2 + dist (e z₁).2 (e z₂).2 ^ 2)
    (hX : HasNonpositiveCurvature X) (hY : HasNonpositiveCurvature Y) :
    HasNonpositiveCurvature Z := by
  intro x y
  obtain ⟨m₁, hxm₁, hym₁, hcat₁⟩ := hX (e x).1 (e y).1
  obtain ⟨m₂, hxm₂, hym₂, hcat₂⟩ := hY (e x).2 (e y).2
  let m : Z := e.symm (m₁, m₂)
  have hm : e m = (m₁, m₂) := e.apply_symm_apply (m₁, m₂)
  refine ⟨m, ?_, ?_, ?_⟩
  · have hsq : dist x m ^ 2 = (dist x y / 2) ^ 2 := by
      rw [hdist x m, hm, hxm₁, hxm₂]
      simp_rw [div_pow]
      rw [hdist x y]
      ring
    nlinarith [sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)) |>.mp hsq]
  · have hsq : dist y m ^ 2 = (dist x y / 2) ^ 2 := by
      rw [hdist y m, hm, hym₁, hym₂]
      simp_rw [div_pow]
      rw [hdist x y]
      ring
    nlinarith [sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)) |>.mp hsq]
  · intro z
    have h1 := hcat₁ (e z).1
    have h2 := hcat₂ (e z).2
    rw [hdist z m, hm, hdist z x, hdist z y, hdist x y]
    linarith

lemma eVariationOn_Icc_le_of_dist_le {X : Type*} [MetricSpace X]
    (f : Set.Icc (0 : ℝ) 1 → X) {a b : Set.Icc (0 : ℝ) 1}
    {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (f s) (f t) ≤ K * |s.1 - t.1|) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (K * (b.1 - a.1)) := by
  apply iSup_le
  rintro ⟨n, u, hu_mono, hu_mem⟩
  have hterm : ∀ i ∈ Finset.range n,
      edist (f (u (i + 1))) (f (u i)) ≤ ENNReal.ofReal (K * ((u (i + 1)).1 - (u i).1)) := by
    intro i _
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hle : (u i).1 ≤ (u (i + 1)).1 := hu_mono (Nat.le_succ i)
    have h1 := hlip (u (i + 1)) (hu_mem (i + 1)) (u i) (hu_mem i)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h1
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (K * ((u (i + 1)).1 - (u i).1)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, K * ((u (i + 1)).1 - (u i).1)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact mul_nonneg hK (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))
    _ = ENNReal.ofReal (K * ((u n).1 - (u 0).1)) := by
        congr 1
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (u i).1) n]
    _ ≤ ENNReal.ofReal (K * (b.1 - a.1)) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hK
        have h0 : a.1 ≤ (u 0).1 := (hu_mem 0).1
        have hn : (u n).1 ≤ b.1 := (hu_mem n).2
        linarith

lemma eVariationOn_comp_localIsometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p : X → Y)
    (hloc : ∀ x : X, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z)
    {x y : X} (γ : Path x y) :
    eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => p (γ t)) Set.univ =
      eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ := by
  choose ε hε_pos hε_iso using hloc
  let U : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) :=
    fun t => (fun s : Set.Icc (0 : ℝ) 1 => γ s) ⁻¹' Metric.ball (γ t) (ε (γ t))
  have hU_open : ∀ t, IsOpen (U t) := fun t =>
    Metric.isOpen_ball.preimage γ.continuous
  have hU_cover : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆ ⋃ t, U t := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hε_pos (γ t))⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hU_open hU_cover
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := m + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1N : (1 : ℝ) / (N : ℝ) < δ := by simpa [N] using hm
  let E : ℕ → Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨min ((k : ℝ) / (N : ℝ)) 1,
      ⟨le_min (div_nonneg (Nat.cast_nonneg k) hN_pos.le) zero_le_one, min_le_right _ _⟩⟩
  have hE_mono : Monotone E := by
    intro i j hij
    change min ((i : ℝ) / (N : ℝ)) 1 ≤ min ((j : ℝ) / (N : ℝ)) 1
    exact min_le_min_right 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN_pos.le)
  have hE0 : E 0 = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
    ext; simp [E]
  have hEN : E N = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := by
    ext; simp [E]
  have huniv_eq : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = Set.univ ∩ Set.Icc (E 0) (E N) := by
    ext t
    simp only [Set.mem_univ, Set.mem_inter_iff, Set.mem_Icc, true_and, true_iff]
    exact ⟨by rw [hE0]; exact t.2.1, by rw [hEN]; exact t.2.2⟩
  rw [huniv_eq,
    ← eVariationOn.sum (fun t : Set.Icc (0 : ℝ) 1 => p (γ t)) hE_mono (fun _ _ _ => Set.mem_univ _),
    ← eVariationOn.sum (fun t : Set.Icc (0 : ℝ) 1 => γ t) hE_mono (fun _ _ _ => Set.mem_univ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i < N := Finset.mem_range.mp hi
  obtain ⟨c, hc⟩ := hδ_ball (E i) (Set.mem_univ _)
  have hsub_iso : ∀ s ∈ Set.univ ∩ Set.Icc (E i) (E (i + 1)),
      ∀ t ∈ Set.univ ∩ Set.Icc (E i) (E (i + 1)),
      edist (p (γ s)) (p (γ t)) = edist (γ s) (γ t) := by
    intro s hs t ht
    have hdist_le : ∀ r ∈ Set.univ ∩ Set.Icc (E i) (E (i + 1)), r ∈ Metric.ball (E i) δ := by
      intro r hr
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hge : (E i).1 ≤ r.1 := hr.2.1
      have hle : r.1 ≤ (E (i + 1)).1 := hr.2.2
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have hEi : (E i).1 = (i : ℝ) / (N : ℝ) := by
        dsimp [E]
        apply min_eq_left
        rw [div_le_one hN_pos]
        exact Nat.cast_le.mpr hiN.le
      have hEi1 : (E (i + 1)).1 ≤ ((i + 1 : ℕ) : ℝ) / (N : ℝ) := min_le_left _ _
      have hdiff : ((i + 1 : ℕ) : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; ring
      linarith
    have hs_ball : γ s ∈ Metric.ball (γ c) (ε (γ c)) := hc (hdist_le s hs)
    have ht_ball : γ t ∈ Metric.ball (γ c) (ε (γ c)) := hc (hdist_le t ht)
    rw [edist_dist, edist_dist, hε_iso (γ c) (γ s) hs_ball (γ t) ht_ball]
  dsimp only [eVariationOn]
  congr 1 with q : 1
  congr 1 with j : 1
  exact hsub_iso _ (q.2.2.2 (j + 1)) _ (q.2.2.2 j)

lemma locallyPathConnectedSpace_of_isCoveringMap {X B : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [LocallyPathConnectedSpace B]
    (p : X → B) (hp : IsCoveringMap p) : LocallyPathConnectedSpace X := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_self]
  intro W hW
  obtain ⟨e, hx, _⟩ := hp.isLocalHomeomorph x
  have htarget : e.symm ⁻¹' (W ∩ e.source) ∩ e.target ∈ 𝓝 (e x) := by
    have h1 : W ∩ e.source ∈ 𝓝 x := Filter.inter_mem hW (e.open_source.mem_nhds hx)
    have h2 : e.symm ⁻¹' (W ∩ e.source) ∈ 𝓝 (e x) := by
      have hcont := e.continuousAt_symm (e.map_source hx)
      rw [ContinuousAt, e.left_inv hx] at hcont
      exact hcont h1
    exact Filter.inter_mem h2 (e.open_target.mem_nhds (e.map_source hx))
  obtain ⟨V, ⟨hV_nhds, hV_pc⟩, hV_sub⟩ := (path_connected_basis (e x)).mem_iff.mp htarget
  refine ⟨e.symm '' V, ?_, ?_, ?_⟩
  · have hpre : e ⁻¹' V ∩ e.source ∈ 𝓝 x :=
      Filter.inter_mem ((e.continuousAt hx).preimage_mem_nhds hV_nhds)
        (e.open_source.mem_nhds hx)
    refine Filter.mem_of_superset hpre ?_
    intro y ⟨hyV, hyS⟩
    exact ⟨e y, hyV, e.left_inv hyS⟩
  · exact hV_pc.image' (e.continuousOn_symm.mono (hV_sub.trans Set.inter_subset_right))
  · rintro _ ⟨v, hv, rfl⟩
    exact (hV_sub hv).1.1

lemma exists_homeomorph_of_simplyConnected_covering {X M B : Type}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace B]
    [SimplyConnectedSpace X] [SimplyConnectedSpace M] [LocallyPathConnectedSpace B]
    (p : X → B) (q : M → B)
    (hp_cov : IsCoveringMap p) (hq_surj : Function.Surjective q) (hq_cov : IsCoveringMap q) :
    ∃ φ : X ≃ₜ M, ∀ x : X, q (φ x) = p x := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isCoveringMap p hp_cov
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_isCoveringMap q hq_cov
  have : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨m₀, hm₀⟩ := hq_surj (p x₀)
  obtain ⟨F, ⟨hFx, hFq⟩, _⟩ :=
    hq_cov.existsUnique_continuousMap_lifts ⟨p, hp_cov.continuous⟩ x₀ m₀ hm₀
  obtain ⟨G, ⟨hGm, hGp⟩, _⟩ :=
    hp_cov.existsUnique_continuousMap_lifts ⟨q, hq_cov.continuous⟩ m₀ x₀ hm₀.symm
  have hGF : G.comp F = ContinuousMap.id X := by
    obtain ⟨_, _, huniq⟩ :=
      hp_cov.existsUnique_continuousMap_lifts ⟨p, hp_cov.continuous⟩ x₀ x₀ rfl
    have h1 : G.comp F = _ := huniq (G.comp F) ⟨by simp [hFx, hGm], by
      funext x
      have h1' := congr_fun hGp (F x)
      have h2' := congr_fun hFq x
      exact h1'.trans h2'⟩
    have h2 : ContinuousMap.id X = _ := huniq (ContinuousMap.id X) ⟨rfl, rfl⟩
    exact h1.trans h2.symm
  have hFG : F.comp G = ContinuousMap.id M := by
    obtain ⟨_, _, huniq⟩ :=
      hq_cov.existsUnique_continuousMap_lifts ⟨q, hq_cov.continuous⟩ m₀ m₀ rfl
    have h1 : F.comp G = _ := huniq (F.comp G) ⟨by simp [hGm, hFx], by
      funext m
      have h1' := congr_fun hFq (G m)
      have h2' := congr_fun hGp m
      exact h1'.trans h2'⟩
    have h2 : ContinuousMap.id M = _ := huniq (ContinuousMap.id M) ⟨rfl, rfl⟩
    exact h1.trans h2.symm
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := fun x => congr_fun (congr_arg DFunLike.coe hGF) x
    right_inv := fun m => congr_fun (congr_arg DFunLike.coe hFG) m
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous
  }, fun x => congr_fun hFq x⟩

lemma exists_isometryEquiv_of_universal_cover {X M B : Type}
    [MetricSpace X] [MetricSpace M] [MetricSpace B]
    [SimplyConnectedSpace X] [SimplyConnectedSpace M] [LocallyPathConnectedSpace B]
    (p : X → B) (q : M → B)
    (hp_cov : IsCoveringMap p)
    (hp_loc : ∀ x : X, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z)
    (hp_len : HasLengthMetric X)
    (hq_surj : Function.Surjective q) (hq_cov : IsCoveringMap q)
    (hq_loc : ∀ m : M, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ Metric.ball m ε, ∀ z ∈ Metric.ball m ε, dist (q y) (q z) = dist y z)
    (hq_len : HasLengthMetric M) :
    ∃ e : X ≃ᵢ M, ∀ x : X, q (e x) = p x := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_simplyConnected_covering p q hp_cov hq_surj hq_cov
  have hiso : Isometry φ := by
    intro x y
    rw [hp_len x y, hq_len (φ x) (φ y)]
    apply le_antisymm
    · apply le_iInf
      intro γ
      let γ' : Path (φ x) (φ y) := γ.map φ.continuous
      have hvar : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ' t) Set.univ =
          eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ := by
        calc eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ' t) Set.univ
            = eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => q (γ' t)) Set.univ :=
              (eVariationOn_comp_localIsometry q hq_loc γ').symm
          _ = eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => p (γ t)) Set.univ := by
              congr 1; funext t; exact hφ (γ t)
          _ = eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ :=
              eVariationOn_comp_localIsometry p hp_loc γ
      rw [← hvar]
      exact iInf_le _ γ'
    · apply le_iInf
      intro γ'
      let γ : Path x y :=
        (γ'.map φ.symm.continuous).cast (φ.symm_apply_apply x).symm (φ.symm_apply_apply y).symm
      have hvar : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ =
          eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ' t) Set.univ := by
        calc eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ
            = eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => p (γ t)) Set.univ :=
              (eVariationOn_comp_localIsometry p hp_loc γ).symm
          _ = eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => q (γ' t)) Set.univ := by
              congr 1; funext t
              change p (φ.symm (γ' t)) = q (γ' t)
              rw [← hφ (φ.symm (γ' t)), φ.apply_symm_apply]
          _ = eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ' t) Set.univ :=
              eVariationOn_comp_localIsometry q hq_loc γ'
      rw [← hvar]
      exact iInf_le _ γ
  exact ⟨{ toEquiv := φ.toEquiv, isometry_toFun := hiso }, hφ⟩

lemma isOpen_configuration (n : ℕ) :
    IsOpen {x : EuclideanSpace ℂ (Fin n) | Function.Injective (fun i : Fin n => x i)} := by
  have heq : {x : EuclideanSpace ℂ (Fin n) | Function.Injective (fun i : Fin n => x i)} =
      ⋂ (p : {p : Fin n × Fin n // p.1 ≠ p.2}),
        {x : EuclideanSpace ℂ (Fin n) | x p.1.1 ≠ x p.1.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall]
    constructor
    · intro hinj i j hij hxy
      exact hij (hinj hxy)
    · intro h i j hxy
      by_contra hij
      exact h i j hij hxy
  rw [heq]
  refine isOpen_iInter_of_finite fun p => ?_
  exact isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) p.1.1)
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) p.1.2)

lemma locallyPathConnectedSpace_configuration (n : ℕ) :
    LocallyPathConnectedSpace (Configuration n) :=
  (isOpen_configuration n).locallyPathConnectedSpace

lemma isCoveringMap_id_space (B : Type*) [TopologicalSpace B] :
    IsCoveringMap (id : B → B) := by
  intro x
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ?_
  refine ⟨inferInstance, Set.univ, Set.mem_univ x, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨{
    toFun := fun y => (⟨y.1, Set.mem_univ _⟩, ())
    invFun := fun y => ⟨y.1.1, Set.mem_univ _⟩
    left_inv := fun _ => rfl
    right_inv := fun ⟨_, u⟩ => by cases u; rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop
  }, fun _ => rfl⟩

lemma hasLengthMetric_of_isometryEquiv {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (hY : HasLengthMetric Y) : HasLengthMetric X := by
  intro x y
  rw [← e.edist_eq, hY (e x) (e y)]
  apply le_antisymm
  · apply le_iInf
    intro γ
    have hvar : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => (γ.map e.continuous) t) Set.univ =
        eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ := by
      dsimp only [eVariationOn]
      congr 1 with q : 1
      congr 1 with i : 1
      exact e.edist_eq _ _
    rw [← hvar]
    exact iInf_le _ (γ.map e.continuous)
  · apply le_iInf
    intro γ'
    let γ : Path x y :=
      (γ'.map e.symm.continuous).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
    have hvar : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ =
        eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ' t) Set.univ := by
      dsimp only [eVariationOn]
      congr 1 with q : 1
      congr 1 with i : 1
      exact e.symm.edist_eq _ _
    rw [← hvar]
    exact iInf_le _ γ

lemma hasLengthMetric_normedSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasLengthMetric E := by
  intro x y
  apply le_antisymm
  · apply le_iInf
    intro γ
    have h := eVariationOn.edist_le (fun t : Set.Icc (0 : ℝ) 1 => γ t)
      (Set.mem_univ (0 : Set.Icc (0 : ℝ) 1)) (Set.mem_univ (1 : Set.Icc (0 : ℝ) 1))
    simpa [γ.source, γ.target] using h
  · let γ : Path x y :=
      { toFun := fun t => (1 - t.1) • x + t.1 • y
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hle : eVariationOn (fun t : Set.Icc (0 : ℝ) 1 => γ t) Set.univ ≤ edist x y := by
      have huniv : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) =
          Set.Icc (0 : Set.Icc (0 : ℝ) 1) (1 : Set.Icc (0 : ℝ) 1) := by
        ext t; exact ⟨fun _ => ⟨t.2.1, t.2.2⟩, fun _ => Set.mem_univ t⟩
      rw [huniv, edist_dist]
      have hlip := eVariationOn_Icc_le_of_dist_le (fun t : Set.Icc (0 : ℝ) 1 => γ t)
        (a := (0 : Set.Icc (0 : ℝ) 1)) (b := (1 : Set.Icc (0 : ℝ) 1))
        (K := dist x y) dist_nonneg (fun s _ t _ => by
          change dist ((1 - s.1) • x + s.1 • y) ((1 - t.1) • x + t.1 • y) ≤
            dist x y * |s.1 - t.1|
          have hsub : ((1 - s.1) • x + s.1 • y) - ((1 - t.1) • x + t.1 • y) =
              (s.1 - t.1) • (y - x) := by
            simp only [sub_smul, one_smul, smul_sub]
            abel
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev, dist_eq_norm,
            mul_comm])
      simpa using hlip
    exact (iInf_le _ γ).trans hle

lemma case_one (X : Type) [MetricSpace X] [SimplyConnectedSpace X]
    (p : X → Configuration 1) (_ : Function.Surjective p) (hp_cov : IsCoveringMap p)
    (hp_loc : ∀ x : X, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z)
    (hp_len : HasLengthMetric X) :
    HasNonpositiveCurvature (UniformSpace.Completion X) := by
  let e1 : Configuration 1 ≃ᵢ EuclideanSpace ℂ (Fin 1) :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, fun i j _ => Subsingleton.elim i j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := isometry_subtype_coe }
  have : SimplyConnectedSpace (Configuration 1) :=
    e1.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace (Configuration 1) :=
    locallyPathConnectedSpace_configuration 1
  have hlen1 : HasLengthMetric (Configuration 1) :=
    hasLengthMetric_of_isometryEquiv e1 (hasLengthMetric_normedSpace (EuclideanSpace ℂ (Fin 1)))
  have hloc_id : ∀ m : Configuration 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ Metric.ball m ε, ∀ z ∈ Metric.ball m ε, dist (id y) (id z) = dist y z :=
    fun _ => ⟨1, one_pos, fun _ _ _ _ => rfl⟩
  obtain ⟨eX, _⟩ := exists_isometryEquiv_of_universal_cover p (id : Configuration 1 → Configuration 1)
    hp_cov hp_loc hp_len Function.surjective_id (isCoveringMap_id_space (Configuration 1))
    hloc_id hlen1
  let eFull : X ≃ᵢ EuclideanSpace ℂ (Fin 1) := eX.trans e1
  exact hasNonpositiveCurvature_completion_of_dense_isometry eFull eFull.isometry
    eFull.surjective.denseRange
    (hasNonpositiveCurvature_of_innerProductSpace (𝕜 := ℂ) (EuclideanSpace ℂ (Fin 1)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_27437.main := by
  intro h1 h2 n hn X _ _ p hp_surj hp_cov hp_loc hp_len
  by_cases hn1 : n = 1
  · subst hn1
    exact case_one X p hp_surj hp_cov hp_loc hp_len
  by_cases hn2 : n = 2
  · subst hn2
    exact h1 X p hp_surj hp_cov hp_loc hp_len
  · exact h2 n (by omega) X p hp_surj hp_cov hp_loc hp_len

end OMA.R_arxiv_2610_27437_R1
