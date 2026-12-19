import OMAStatements.S_wp_quantum_unique_ergodicity_conjecture

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R3

open scoped BigOperators ContDiff Manifold Matrix
open Filter Manifold MeasureTheory
open OMA.S_wp_quantum_unique_ergodicity_conjecture
  (Coordinates Ambient coordinateVector metricMatrix volumeDensity
   secondFundamentalForm laplaceBeltrami NegativelyCurved
   IsInducedVolume IsLaplaceEigenfunction)

noncomputable section

/-- Uniform spectral completeness of Laplace-Beltrami eigenfunctions on closed connected
smoothly embedded manifolds: every smooth function is uniformly approximated by finite
linear combinations of constants and positive-energy eigenfunctions. -/
def H1 : Prop :=
  ∀ (d e : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∀ (a : M → ℝ), ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
    ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (c₀ : ℝ) (c : Fin N → ℝ) (ψ : Fin N → M → ℝ) (lam : Fin N → ℝ),
        (∀ j, 0 < lam j) ∧
        (∀ j, IsLaplaceEigenfunction (d := d) embed (ψ j) (lam j)) ∧
        ∀ x : M, |a x - (c₀ + ∑ j : Fin N, c j * ψ j x)| < ε

/-- Vanishing of positive-energy eigenfunctions against quantum limits on closed connected
negatively curved manifolds: every weak-star limit probability measure of normalized
high-energy eigenfunction probability densities annihilates every fixed positive-energy
Laplace-Beltrami eigenfunction. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
  ∀ embed : M → Ambient e,
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    NegativelyCurved (d := d) embed →
  ∀ μ : Measure M,
    IsInducedVolume (d := d) embed μ →
    0 < μ Set.univ → μ Set.univ < ⊤ →
  ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
    (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
    Tendsto energy atTop atTop →
    (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
  ∀ (m : Measure M), IsProbabilityMeasure m →
  ∀ (φ : ℕ → ℕ), StrictMono φ →
    (∀ b : M → ℝ, Continuous b →
      Tendsto (fun k => ∫ x, b x * (f (φ k) x) ^ 2 ∂((μ Set.univ)⁻¹ • μ))
        atTop (nhds (∫ x, b x ∂m))) →
  ∀ (ψ : M → ℝ) (lam : ℝ), 0 < lam →
    IsLaplaceEigenfunction (d := d) embed ψ lam →
    ∫ x, ψ x ∂m = 0

-- ============================================================================
-- Pillar 1: Stone-Weierstrass smooth approximation on compact embedded manifolds
-- ============================================================================

lemma smooth_approx_continuous {d e : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {a : M → ℝ} (ha : Continuous a) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ g ∧
      ∀ x : M, |a x - g x| < ε := by
  let A : Subalgebra ℝ C(M, ℝ) :=
    { carrier := {f : C(M, ℝ) | ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ f}
      mul_mem' := fun hf hg => hf.mul hg
      one_mem' := contMDiff_const
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := contMDiff_const
      algebraMap_mem' := fun _ => contMDiff_const }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hemb_ne : embed x ≠ embed y := fun h => hxy (hemb.isEmbedding.injective h)
    have hcoord : ∃ i : Fin e, embed x i ≠ embed y i := by
      by_contra hall
      push Not at hall
      exact hemb_ne (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hcoord
    let p : C(M, ℝ) := ⟨fun q => embed q i, (EuclideanSpace.proj i).continuous.comp hemb.contMDiff.continuous⟩
    refine ⟨p, ⟨p, ?_, rfl⟩, hi⟩
    exact (EuclideanSpace.proj i).contDiff.contMDiff.comp hemb.contMDiff
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let fa : C(M, ℝ) := ⟨a, ha⟩
  have hmem : fa ∈ closure (A : Set C(M, ℝ)) := by
    have : fa ∈ (⊤ : Subalgebra ℝ C(M, ℝ)) := trivial
    rw [← htop] at this
    exact this
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨g, hgA, fun x => ?_⟩
  have hle : |fa x - g x| ≤ dist fa g := by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := fa) (g := g) x
  dsimp [fa] at hle
  exact lt_of_le_of_lt hle hdist

-- ============================================================================
-- Pillar 2: Prokhorov weak-* sequential compactness on compact manifolds
-- ============================================================================

lemma prokhorov_subsequence {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {ν : Measure M} [IsFiniteMeasure ν]
    {f : ℕ → M → ℝ} (hf_cont : ∀ n, Continuous (f n))
    (hf_norm : ∀ n, ∫ x, (f n x) ^ 2 ∂ν = 1) :
    ∃ (m : Measure M) (_ : IsProbabilityMeasure m) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ b : M → ℝ, Continuous b →
        Tendsto (fun k => ∫ x, b x * (f (φ k) x) ^ 2 ∂ν) atTop (nhds (∫ x, b x ∂m)) := by
  have hmet : TopologicalSpace.MetrizableSpace M :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let ρ : ℕ → M → ENNReal := fun n x => ENNReal.ofReal ((f n x) ^ 2)
  have hρ_meas : ∀ n, Measurable (ρ n) := fun n =>
    ENNReal.continuous_ofReal.measurable.comp ((hf_cont n).pow 2).measurable
  let μn : ℕ → Measure M := fun n => ν.withDensity (ρ n)
  have hprob : ∀ n, IsProbabilityMeasure (μn n) := by
    intro n
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun x => (f n x) ^ 2) ν :=
      ((hf_cont n).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => sq_nonneg (f n x))]
    rw [hf_norm n, ENNReal.ofReal_one]
  let P : ℕ → ProbabilityMeasure M := fun n => ⟨μn n, hprob n⟩
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure M)) :=
    isCompact_univ.isSeqCompact
  obtain ⟨mP, _, φ, hφ_mono, hφ_tendsto⟩ := hseq (fun n => Set.mem_univ (P n))
  refine ⟨(mP : Measure M), mP.prop, φ, hφ_mono, fun b hb => ?_⟩
  let b_bcf : BoundedContinuousFunction M ℝ := BoundedContinuousFunction.mkOfCompact ⟨b, hb⟩
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) b_bcf
  have hconv : (fun k => ∫ x, b_bcf x ∂((P ∘ φ) k : Measure M)) =
      (fun k => ∫ x, b x * (f (φ k) x) ^ 2 ∂ν) := by
    ext k
    change ∫ x, b x ∂(ν.withDensity (ρ (φ k))) = ∫ x, b x * (f (φ k) x) ^ 2 ∂ν
    rw [integral_withDensity_eq_integral_toReal_smul (hρ_meas (φ k))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ρ, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  rw [hconv] at hlim
  exact hlim

-- ============================================================================
-- Pillar 3: Coordinate invariance of the Laplace-Beltrami operator,
-- Green's First Identity, Divergence Theorem, and Mean-Zero Eigenfunctions
-- ============================================================================

-- Helper: fderiv of a function that is eventually 0 near z is 0
lemma fderiv_eq_zero_of_eventuallyEq_zero {d : ℕ} {g : Coordinates d → ℝ} {z : Coordinates d}
    (h0 : g =ᶠ[nhds z] 0) : fderiv ℝ g z = 0 := by
  have h1 : g =ᶠ[nhds z] fun _ => (0 : ℝ) := h0
  rw [h1.fderiv_eq, fderiv_const_apply]

-- 3.1a: Smoothness of f ∘ φ.symm on φ.target for any smooth f and chart φ in maximalAtlas
lemma contDiffAt_comp_chart_symm {d : ℕ} {M E : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {f : M → E} (hf : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, E)) ∞ f)
    {z : Coordinates d} (hz : z ∈ φ.target) :
    ContDiffAt ℝ ∞ (f ∘ φ.symm) z := by
  have h1 : ContMDiffOn (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Coordinates d)) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hφ
  have h2 : ContMDiffOn (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, E)) ∞ (f ∘ φ.symm) φ.target :=
    hf.comp_contMDiffOn h1
  have h3 : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, E)) ∞ (f ∘ φ.symm) z :=
    h2.contMDiffAt (φ.open_target.mem_nhds hz)
  exact contMDiffAt_iff_contDiffAt.mp h3

-- 3.1b: Transition map between maximalAtlas charts is smooth (both ways) and has injective derivative
lemma chart_transition_contDiffAt {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {φ₁ φ₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hφ₂ : φ₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {z : Coordinates d} (hz : z ∈ (φ₁.symm.trans φ₂).source) :
    ContDiffAt ℝ ∞ (φ₁.symm.trans φ₂) z := by
  have hmem := (contDiffGroupoid ∞ (𝓘(ℝ, Coordinates d))).compatible_of_mem_maximalAtlas hφ₁ hφ₂
  have hcm : ContMDiffOn (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Coordinates d)) ∞
      (φ₁.symm.trans φ₂) (φ₁.symm.trans φ₂).source :=
    contMDiffOn_of_mem_contDiffGroupoid hmem
  exact contMDiffAt_iff_contDiffAt.mp (hcm.contMDiffAt ((φ₁.symm.trans φ₂).open_source.mem_nhds hz))

lemma chart_transition_symm_contDiffAt {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {φ₁ φ₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hφ₂ : φ₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {w : Coordinates d} (hw : w ∈ (φ₁.symm.trans φ₂).target) :
    ContDiffAt ℝ ∞ (φ₁.symm.trans φ₂).symm w := by
  have hmem := (contDiffGroupoid ∞ (𝓘(ℝ, Coordinates d))).compatible_of_mem_maximalAtlas hφ₁ hφ₂
  have hsymm := (contDiffGroupoid ∞ (𝓘(ℝ, Coordinates d))).symm hmem
  have hcm : ContMDiffOn (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Coordinates d)) ∞
      (φ₁.symm.trans φ₂).symm (φ₁.symm.trans φ₂).symm.source :=
    contMDiffOn_of_mem_contDiffGroupoid hsymm
  exact contMDiffAt_iff_contDiffAt.mp
    (hcm.contMDiffAt ((φ₁.symm.trans φ₂).open_target.mem_nhds hw))

lemma chart_transition_fderiv_injective {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {φ₁ φ₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hφ₂ : φ₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {z : Coordinates d} (hz : z ∈ (φ₁.symm.trans φ₂).source) :
    Function.Injective (fderiv ℝ (φ₁.symm.trans φ₂) z) := by
  let τ := φ₁.symm.trans φ₂
  have hτ : ContDiffAt ℝ ∞ τ z := chart_transition_contDiffAt hφ₁ hφ₂ hz
  have hτs : ContDiffAt ℝ ∞ τ.symm (τ z) :=
    chart_transition_symm_contDiffAt hφ₁ hφ₂ (τ.map_source hz)
  have hcomp : (fun w => τ.symm (τ w)) =ᶠ[nhds z] id := by
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    exact τ.left_inv hw
  have h1 := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id] at h1
  have hd1 : DifferentiableAt ℝ τ z := hτ.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ τ.symm (τ z) := hτs.differentiableAt (by simp)
  have hchain : fderiv ℝ (fun w => τ.symm (τ w)) z = (fderiv ℝ τ.symm (τ z)).comp (fderiv ℝ τ z) :=
    fderiv_comp (𝕜 := ℝ) (g := τ.symm) (f := τ) z hd2 hd1
  rw [hchain] at h1
  intro u v huv
  have hu : (fderiv ℝ τ.symm (τ z)) ((fderiv ℝ τ z) u) = u := by
    simpa [ContinuousLinearMap.comp_apply] using congr_arg (fun L : Coordinates d →L[ℝ] Coordinates d => L u) h1
  have hv : (fderiv ℝ τ.symm (τ z)) ((fderiv ℝ τ z) v) = v := by
    simpa [ContinuousLinearMap.comp_apply] using congr_arg (fun L : Coordinates d →L[ℝ] Coordinates d => L v) h1
  rw [← hu, ← hv, huv]

-- 3.1c: Injectivity of fderiv (embed ∘ φ.symm) z for any smooth embedding and chart φ in maximalAtlas
lemma fderiv_embed_chart_injective {d e : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {φ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {z : Coordinates d} (hz : z ∈ φ.target) :
    Function.Injective (fderiv ℝ (embed ∘ φ.symm) z) := by
  let x := φ.symm z
  obtain ⟨F, _, _, himm⟩ := hemb.isImmersion
  have h := himm x
  let τ : OpenPartialHomeomorph (Coordinates d) (Coordinates d) := φ.symm.trans h.domChart
  have hzτ : z ∈ τ.source := ⟨hz, h.mem_domChart_source⟩
  have hτ_smooth : ContDiffAt ℝ ∞ τ z :=
    chart_transition_contDiffAt hφ h.domChart_mem_maximalAtlas hzτ
  have hτ_inj : Function.Injective (fderiv ℝ τ z) :=
    chart_transition_fderiv_injective hφ h.domChart_mem_maximalAtlas hzτ
  have heq : (fun w => h.codChart (embed (φ.symm w))) =ᶠ[nhds z]
      (fun w => h.equiv (τ w, (0 : F))) := by
    filter_upwards [τ.open_source.mem_nhds hzτ] with w hw
    have hw_dom : φ.symm w ∈ h.domChart.source := hw.2
    have htw : h.domChart (φ.symm w) ∈ (h.domChart.extend (𝓘(ℝ, Coordinates d))).target := by
      simpa using h.domChart.map_source hw_dom
    have hwi := h.writtenInCharts htw
    simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
      Function.comp_apply, id_eq] at hwi
    have hleft : h.domChart.symm (h.domChart (φ.symm w)) = φ.symm w := h.domChart.left_inv hw_dom
    simpa [τ, hleft] using hwi
  have hcod_diff : DifferentiableAt ℝ h.codChart (embed x) := by
    have hsm : ContMDiffOn (𝓘(ℝ, Ambient e)) (𝓘(ℝ, Ambient e)) ∞ h.codChart h.codChart.source :=
      contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
    have hcd : ContDiffAt ℝ ∞ h.codChart (embed x) :=
      contMDiffAt_iff_contDiffAt.mp (hsm.contMDiffAt (h.codChart.open_source.mem_nhds h.mem_codChart_source))
    exact hcd.differentiableAt (by simp)
  have hF_diff : DifferentiableAt ℝ (embed ∘ φ.symm) z :=
    (contDiffAt_comp_chart_symm hφ hemb.contMDiff hz).differentiableAt (by simp)
  have h1 := heq.fderiv_eq (𝕜 := ℝ)
  have hchain1 : fderiv ℝ (fun w => h.codChart (embed (φ.symm w))) z =
      (fderiv ℝ h.codChart (embed x)).comp (fderiv ℝ (embed ∘ φ.symm) z) :=
    fderiv_comp (𝕜 := ℝ) (g := h.codChart) (f := embed ∘ φ.symm) z hcod_diff hF_diff
  rw [hchain1] at h1
  let Llin : Coordinates d →L[ℝ] Ambient e :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Coordinates d) F)
  have h2 : (fun w => h.equiv (τ w, (0 : F))) = Llin ∘ τ := by ext w; rfl
  have hchain2 : fderiv ℝ (Llin ∘ τ) z = Llin.comp (fderiv ℝ τ z) := by
    rw [fderiv_comp z Llin.differentiableAt (hτ_smooth.differentiableAt (by simp)), Llin.fderiv]
  rw [h2, hchain2] at h1
  have hrhs_inj : Function.Injective (Llin.comp (fderiv ℝ τ z)) := by
    intro u v huv
    apply hτ_inj
    have huv' : h.equiv ((fderiv ℝ τ z) u, (0 : F)) = h.equiv ((fderiv ℝ τ z) v, (0 : F)) := huv
    have := h.equiv.injective huv'
    exact (Prod.mk.inj this).1
  rw [← h1] at hrhs_inj
  exact Function.Injective.of_comp hrhs_inj

-- 3.2: Gram matrix properties
lemma metricMatrix_dotProduct_mulVec {d e : ℕ} (F : Coordinates d → Ambient e) (z : Coordinates d)
    (v : Coordinates d) :
    dotProduct v ((metricMatrix F z).mulVec v) = ‖fderiv ℝ F z v‖ ^ 2 := by
  have hv : v = ∑ i : Fin d, v i • coordinateVector i := by
    ext j
    simp [coordinateVector, Finset.sum_apply, Pi.single_apply]
  have hL : fderiv ℝ F z v = ∑ i : Fin d, v i • fderiv ℝ F z (coordinateVector i) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [← real_inner_self_eq_norm_sq, hL, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
    metricMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma metricMatrix_posDef {d e : ℕ} {F : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ F z)) :
    (metricMatrix F z).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose, metricMatrix, real_inner_comm]
  · simp only [star_trivial]
    rw [metricMatrix_dotProduct_mulVec]
    have hne : fderiv ℝ F z v ≠ 0 := by
      intro h0
      exact hv (hinj (by rw [h0, map_zero]))
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)

lemma metricMatrix_det_pos {d e : ℕ} {F : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ F z)) :
    0 < (metricMatrix F z).det :=
  (metricMatrix_posDef hinj).det_pos

lemma volumeDensity_pos {d e : ℕ} {F : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ F z)) :
    0 < volumeDensity F z :=
  Real.sqrt_pos.mpr (metricMatrix_det_pos hinj)

lemma metricMatrix_entry_contDiffAt {d e : ℕ} {F : Coordinates d → Ambient e} {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun w => metricMatrix F w i j) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ F w (coordinateVector i)) z :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ F w (coordinateVector j)) z :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact h1.inner ℝ h2

lemma metricMatrix_det_contDiffAt {d e : ℕ} {F : Coordinates d → Ambient e} {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fun w => (metricMatrix F w).det) z := by
  have heq : (fun w => (metricMatrix F w).det) =
      fun w => ∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin d, metricMatrix F w (σ i) i) := by
    ext w
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffAt.sum fun σ _ => ContDiffAt.mul contDiffAt_const ?_
  exact contDiffAt_prod fun i _ => metricMatrix_entry_contDiffAt hF (σ i) i

lemma volumeDensity_contDiffAt {d e : ℕ} {F : Coordinates d → Ambient e} {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) (hinj : Function.Injective (fderiv ℝ F z)) :
    ContDiffAt ℝ ∞ (volumeDensity F) z :=
  (metricMatrix_det_contDiffAt hF).sqrt (ne_of_gt (metricMatrix_det_pos hinj))

lemma metricMatrix_inv_entry_contDiffAt {d e : ℕ} {F : Coordinates d → Ambient e} {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) (hinj : Function.Injective (fderiv ℝ F z)) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun w => ((metricMatrix F w)⁻¹) i j) z := by
  have hdet_cd := metricMatrix_det_contDiffAt hF
  have hdet_ne : (metricMatrix F z).det ≠ 0 := ne_of_gt (metricMatrix_det_pos hinj)
  have hadj : ContDiffAt ℝ ∞ (fun w => (metricMatrix F w).adjugate i j) z := by
    have heq : (fun w => (metricMatrix F w).adjugate i j) =
        fun w => ∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin d, if σ k = j then Pi.single i (1 : ℝ) k else metricMatrix F w (σ k) k) := by
      ext w
      simp [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiffAt.sum fun σ _ => ContDiffAt.mul contDiffAt_const ?_
    refine contDiffAt_prod fun k _ => ?_
    by_cases hk : σ k = j
    · simp only [hk, ↓reduceIte]; exact contDiffAt_const
    · simp only [hk, ↓reduceIte]; exact metricMatrix_entry_contDiffAt hF (σ k) k
  have hinv_eq : (fun w => ((metricMatrix F w)⁻¹) i j) =
      (fun w => ((metricMatrix F w).det)⁻¹ * (metricMatrix F w).adjugate i j) := by
    ext w
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_cd.inv hdet_ne).mul hadj

lemma laplaceBeltrami_contDiffAt {d e : ℕ} {F : Coordinates d → Ambient e}
    {f : Coordinates d → ℝ} {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) (hinj : Function.Injective (fderiv ℝ F z))
    (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (laplaceBeltrami F f) z := by
  unfold laplaceBeltrami
  refine ((volumeDensity_contDiffAt hF hinj).inv (ne_of_gt (volumeDensity_pos hinj))).mul ?_
  refine ContDiffAt.sum fun i _ => ?_
  have hflux : ContDiffAt ℝ ∞ (fun w => volumeDensity F w * ∑ j : Fin d,
      ((metricMatrix F w)⁻¹) i j * fderiv ℝ f w (coordinateVector j)) z := by
    refine (volumeDensity_contDiffAt hF hinj).mul (ContDiffAt.sum fun j _ => ?_)
    exact (metricMatrix_inv_entry_contDiffAt hF hinj i j).mul
      ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  exact (hflux.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

-- 3.3: 1D FTC + Fubini on Coordinates d = Fin d → ℝ
lemma integral_partial_deriv_eq_zero {d : ℕ} (h : Coordinates d → ℝ)
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (i : Fin d) :
    ∫ z : Coordinates d, fderiv ℝ h z (coordinateVector i) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    have heq : ∫ z : Fin (m + 1) → ℝ, fderiv ℝ h z (coordinateVector i) =
        ∫ p : ℝ × (Fin m → ℝ), fderiv ℝ h (i.insertNth p.1 p.2) (coordinateVector i) := by
      rw [← hmp.integral_comp']
      rfl
    rw [heq]
    have hcont_df : Continuous (fun z => fderiv ℝ h z (coordinateVector i)) :=
      (hh.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp_df : HasCompactSupport (fun z => fderiv ℝ h z (coordinateVector i)) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
      intro z hz
      by_contra hnot
      have hzero : h =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with w hw
        by_contra hne
        exact hw (subset_tsupport h hne)
      have hfd := fderiv_eq_zero_of_eventuallyEq_zero hzero
      exact hz (by simp [hfd])
    have hint_z : Integrable (fun z => fderiv ℝ h z (coordinateVector i)) :=
      hcont_df.integrable_of_hasCompactSupport hsupp_df
    have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        fderiv ℝ h (i.insertNth p.1 p.2) (coordinateVector i)) :=
      (hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ i).symm.measurableEmbedding).mpr hint_z
    rw [Measure.volume_eq_prod] at hint_p ⊢
    rw [MeasureTheory.integral_prod_symm _ hint_p]
    refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have hins_eq : (fun s : ℝ => i.insertNth s y) =
        fun s : ℝ => i.insertNth (0 : ℝ) y + s • coordinateVector i := by
      ext s j
      by_cases hj : j = i
      · subst hj
        simp [coordinateVector, Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [coordinateVector, Fin.insertNth_apply_succAbove]
    have hderiv_ins : ∀ t : ℝ, HasDerivAt (fun s : ℝ => i.insertNth s y) (coordinateVector i) t := by
      intro t
      rw [hins_eq]
      have h1 := ((hasDerivAt_id t).smul_const (coordinateVector i)).const_add (i.insertNth (0 : ℝ) y)
      simpa using h1
    have hderiv_comp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => h (i.insertNth s y))
        (fderiv ℝ h (i.insertNth t y) (coordinateVector i)) t := fun t =>
      (hh.differentiable (by simp) (i.insertNth t y)).hasFDerivAt.comp_hasDerivAt t (hderiv_ins t)
    have hins_cont : Continuous (fun s : ℝ => (i.insertNth s y : Coordinates (m + 1))) := by
      rw [hins_eq]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hslice_cont : Continuous (fun s : ℝ => h (i.insertNth s y)) :=
      hh.continuous.comp hins_cont
    have hslice_supp : HasCompactSupport (fun s : ℝ => h (i.insertNth s y)) := by
      obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : Coordinates (m + 1))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro s hs
      have hmem : i.insertNth s y ∈ tsupport h := subset_tsupport h hs
      have hball := hR hmem
      rw [mem_closedBall_zero_iff] at hball
      have hle : |s| ≤ R := by
        have := norm_le_pi_norm (i.insertNth s y : Coordinates (m + 1)) i
        simpa [Fin.insertNth_apply_same] using this.trans hball
      exact abs_le.mp hle
    have hslice_df_cont : Continuous (fun s : ℝ => fderiv ℝ h (i.insertNth s y) (coordinateVector i)) :=
      hcont_df.comp hins_cont
    have hslice_df_supp : HasCompactSupport (fun s : ℝ => fderiv ℝ h (i.insertNth s y) (coordinateVector i)) := by
      obtain ⟨R, hR⟩ := hsupp_df.isBounded.subset_closedBall (0 : Coordinates (m + 1))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro s hs
      have hmem : (i.insertNth s y : Coordinates (m + 1)) ∈
          tsupport (fun z => fderiv ℝ h z (coordinateVector i)) :=
        subset_tsupport (fun z => fderiv ℝ h z (coordinateVector i)) hs
      have hball := hR hmem
      rw [mem_closedBall_zero_iff] at hball
      have hle : |s| ≤ R := by
        have := norm_le_pi_norm (i.insertNth s y : Coordinates (m + 1)) i
        simpa [Fin.insertNth_apply_same] using this.trans hball
      exact abs_le.mp hle
    exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv_comp
      (hslice_df_cont.integrable_of_hasCompactSupport hslice_df_supp)
      (hslice_cont.integrable_of_hasCompactSupport hslice_supp)

-- 3.4: Local integration by parts for laplaceBeltrami on open U ⊆ Coordinates d
lemma local_ibp_laplaceBeltrami {d e : ℕ} {U : Set (Coordinates d)}
    {F : Coordinates d → Ambient e} {f η : Coordinates d → ℝ}
    (hF : ∀ z ∈ U, ContDiffAt ℝ ∞ F z)
    (hinj : ∀ z ∈ U, Function.Injective (fderiv ℝ F z))
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z)
    (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ U) :
    ∫ z : Coordinates d, η z * laplaceBeltrami F f z * volumeDensity F z =
    - ∫ z : Coordinates d,
        (∑ i : Fin d, ∑ j : Fin d,
          ((metricMatrix F z)⁻¹) i j * fderiv ℝ η z (coordinateVector i) * fderiv ℝ f z (coordinateVector j)) *
        volumeDensity F z := by
  let flux : Fin d → Coordinates d → ℝ := fun i w =>
    volumeDensity F w * ∑ j : Fin d, ((metricMatrix F w)⁻¹) i j * fderiv ℝ f w (coordinateVector j)
  let V : Fin d → Coordinates d → ℝ := fun i w => η w * flux i w
  have hflux_cd : ∀ i, ∀ z ∈ U, ContDiffAt ℝ ∞ (flux i) z := fun i z hz =>
    (volumeDensity_contDiffAt (hF z hz) (hinj z hz)).mul
      (ContDiffAt.sum fun j _ => (metricMatrix_inv_entry_contDiffAt (hF z hz) (hinj z hz) i j).mul
        (((hf z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const))
  have hη_zero_off : ∀ z ∉ U, η =ᶠ[nhds z] 0 := by
    intro z hz
    have hnot : z ∉ tsupport η := fun hm => hz (hη_sub hm)
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
    by_contra hne
    exact hw (subset_tsupport η hne)
  have hV_cd : ∀ i, ContDiff ℝ 1 (V i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact ((hη.contDiffAt.mul (hflux_cd i z hz)).of_le (by simp))
    · have h0 : V i =ᶠ[nhds z] 0 := by
        filter_upwards [hη_zero_off z hz] with w hw
        simp [V, hw]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hV_supp : ∀ i, HasCompactSupport (V i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz =>
      subset_tsupport η fun h0 => hz (by simp [V, h0])
  have hV_int_zero : ∀ i, ∫ z : Coordinates d, fderiv ℝ (V i) z (coordinateVector i) = 0 :=
    fun i => integral_partial_deriv_eq_zero (V i) (hV_cd i) (hV_supp i) i
  have hV_deriv_int : ∀ i, Integrable (fun z : Coordinates d => fderiv ℝ (V i) z (coordinateVector i)) := by
    intro i
    have hcont : Continuous (fun z => fderiv ℝ (V i) z (coordinateVector i)) :=
      ((hV_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun z => fderiv ℝ (V i) z (coordinateVector i)) := by
      refine HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz => ?_
      by_contra hnot
      have h0 : V i =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
        have hη0 : η w = 0 := by
          by_contra hne; exact hw (subset_tsupport η hne)
        simp [V, hη0]
      have hfd := fderiv_eq_zero_of_eventuallyEq_zero h0
      exact hz (by simp [hfd])
    exact hcont.integrable_of_hasCompactSupport hsupp
  let lhsFn : Coordinates d → ℝ := fun z => η z * laplaceBeltrami F f z * volumeDensity F z
  let rhsFn : Coordinates d → ℝ := fun z =>
    (∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix F z)⁻¹) i j * fderiv ℝ η z (coordinateVector i) * fderiv ℝ f z (coordinateVector j)) *
    volumeDensity F z
  have hpointwise : ∀ z : Coordinates d,
      lhsFn z + rhsFn z = ∑ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) := by
    intro z
    by_cases hz : z ∈ U
    · have hv_ne : volumeDensity F z ≠ 0 := ne_of_gt (volumeDensity_pos (hinj z hz))
      have hlhs : lhsFn z = ∑ i : Fin d, η z * fderiv ℝ (flux i) z (coordinateVector i) := by
        let S := ∑ i : Fin d, fderiv ℝ (flux i) z (coordinateVector i)
        have hlap : laplaceBeltrami F f z = (volumeDensity F z)⁻¹ * S := rfl
        calc lhsFn z = η z * ((volumeDensity F z)⁻¹ * S) * volumeDensity F z := by rw [← hlap]
          _ = η z * S * ((volumeDensity F z)⁻¹ * volumeDensity F z) := by ring
          _ = η z * S := by rw [inv_mul_cancel₀ hv_ne, mul_one]
          _ = ∑ i : Fin d, η z * fderiv ℝ (flux i) z (coordinateVector i) := Finset.mul_sum _ _ _
      have hprod : ∀ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) =
          η z * fderiv ℝ (flux i) z (coordinateVector i) +
          fderiv ℝ η z (coordinateVector i) * flux i z := by
        intro i
        have hd1 : DifferentiableAt ℝ η z := hη.differentiable (by simp) z
        have hd2 : DifferentiableAt ℝ (flux i) z := (hflux_cd i z hz).differentiableAt (by simp)
        have hfm := fderiv_mul hd1 hd2
        have hveq : V i = η * flux i := rfl
        rw [hveq, hfm]
        simp [smul_eq_mul, mul_comm]
      have hrhs : rhsFn z = ∑ i : Fin d, fderiv ℝ η z (coordinateVector i) * flux i z := by
        simp only [rhsFn, flux, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hlhs, hrhs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (hprod i).symm
    · have h0 := hη_zero_off z hz
      have hηz : η z = 0 := h0.eq_of_nhds
      have hfdη : fderiv ℝ η z = 0 := fderiv_eq_zero_of_eventuallyEq_zero h0
      have hV0 : ∀ i, fderiv ℝ (V i) z = 0 := by
        intro i
        have hVi : V i =ᶠ[nhds z] 0 := by
          filter_upwards [h0] with w hw; simp [V, hw]
        exact fderiv_eq_zero_of_eventuallyEq_zero hVi
      simp [lhsFn, rhsFn, hηz, hfdη, hV0]
  have hlhs_int : Integrable lhsFn := by
    have hcont : Continuous lhsFn := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · exact (hη.continuous.continuousAt.mul
          ((laplaceBeltrami_contDiffAt (hF z hz) (hinj z hz) (hf z hz)).continuousAt)).mul
          ((volumeDensity_contDiffAt (hF z hz) (hinj z hz)).continuousAt)
      · have h0 : lhsFn =ᶠ[nhds z] 0 := by
          filter_upwards [hη_zero_off z hz] with w hw; simp [lhsFn, hw]
        exact continuousAt_const.congr h0.symm
    have hsupp : HasCompactSupport lhsFn :=
      HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz =>
        subset_tsupport η fun h0 => hz (by simp [lhsFn, h0])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hrhs_int : Integrable rhsFn := by
    have hcont : Continuous rhsFn := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · have hcd_rhs : ContDiffAt ℝ ∞ rhsFn z := by
          refine (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_).mul
            (volumeDensity_contDiffAt (hF z hz) (hinj z hz))
          exact ((metricMatrix_inv_entry_contDiffAt (hF z hz) (hinj z hz) i j).mul
            ((hη.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).mul
            (((hf z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
        exact hcd_rhs.continuousAt
      · have hnot : z ∉ tsupport η := fun hm => hz (hη_sub hm)
        have h0 : rhsFn =ᶠ[nhds z] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
          have hηw : η =ᶠ[nhds w] 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hw] with u hu
            by_contra hne; exact hu (subset_tsupport η hne)
          have hfdw := fderiv_eq_zero_of_eventuallyEq_zero hηw
          simp [rhsFn, hfdw]
        exact continuousAt_const.congr h0.symm
    have hsupp : HasCompactSupport rhsFn := by
      refine HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz => ?_
      by_contra hnot
      have hηz : η =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with u hu
        by_contra hne; exact hu (subset_tsupport η hne)
      have hfdz := fderiv_eq_zero_of_eventuallyEq_zero hηz
      exact hz (by simp [rhsFn, hfdz])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hsum_zero : (∫ z, lhsFn z) + (∫ z, rhsFn z) = 0 := by
    rw [← MeasureTheory.integral_add hlhs_int hrhs_int]
    have heq : (fun z => lhsFn z + rhsFn z) = fun z => ∑ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) :=
      funext hpointwise
    rw [heq, MeasureTheory.integral_finsetSum _ fun i _ => hV_deriv_int i]
    simp [hV_int_zero]
  linarith

-- 3.5: Matrix change of variables for metricMatrix, volumeDensity, and Dirichlet gradient pairing
lemma metricMatrix_change_of_vars {d e : ℕ} {F₁ F₂ : Coordinates d → Ambient e}
    {τ : Coordinates d → Coordinates d} {z : Coordinates d}
    (hF₂ : DifferentiableAt ℝ F₂ (τ z)) (hτ : DifferentiableAt ℝ τ z)
    (heq : F₁ =ᶠ[nhds z] F₂ ∘ τ) :
    let J := LinearMap.toMatrix' (fderiv ℝ τ z).toLinearMap
    metricMatrix F₁ z = Jᵀ * metricMatrix F₂ (τ z) * J := by
  intro J
  have hfd : fderiv ℝ F₁ z = (fderiv ℝ F₂ (τ z)).comp (fderiv ℝ τ z) := by
    rw [heq.fderiv_eq, fderiv_comp z hF₂ hτ]
  have hJ : ∀ j : Fin d, fderiv ℝ τ z (coordinateVector j) =
      ∑ k : Fin d, J k j • coordinateVector k := by
    intro j
    ext l
    have hJl : J l j = fderiv ℝ τ z (coordinateVector j) l :=
      LinearMap.toMatrix'_apply (fderiv ℝ τ z).toLinearMap l j
    simp [hJl, coordinateVector, Finset.sum_apply, Pi.single_apply]
  ext i j
  simp only [metricMatrix, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJ i, hJ j,
    map_sum, map_sum, sum_inner]
  simp only [inner_sum, map_smul, real_inner_smul_left, real_inner_smul_right,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma volumeDensity_change_of_vars {d e : ℕ} {F₁ F₂ : Coordinates d → Ambient e}
    {τ : Coordinates d → Coordinates d} {z : Coordinates d}
    (hF₂ : DifferentiableAt ℝ F₂ (τ z)) (hτ : DifferentiableAt ℝ τ z)
    (heq : F₁ =ᶠ[nhds z] F₂ ∘ τ) :
    volumeDensity F₁ z = |(fderiv ℝ τ z).det| * volumeDensity F₂ (τ z) := by
  have hm := metricMatrix_change_of_vars hF₂ hτ heq
  dsimp only at hm
  let J := LinearMap.toMatrix' (fderiv ℝ τ z).toLinearMap
  have hdetJ : J.det = (fderiv ℝ τ z).det := by
    simp [J, ContinuousLinearMap.det, LinearMap.det_toMatrix']
  unfold volumeDensity
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetJ]
  have hsq : (fderiv ℝ τ z).det * (metricMatrix F₂ (τ z)).det * (fderiv ℝ τ z).det =
      (fderiv ℝ τ z).det ^ 2 * (metricMatrix F₂ (τ z)).det := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma bilinear_sum_eq_dotProduct_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, M i j * a i * b j = dotProduct a (M.mulVec b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma grad_inner_change_of_vars {d e : ℕ} {F₁ F₂ : Coordinates d → Ambient e}
    {u₁ u₂ v₁ v₂ : Coordinates d → ℝ} {τ : Coordinates d → Coordinates d} {z : Coordinates d}
    (hF₂ : DifferentiableAt ℝ F₂ (τ z)) (hu₂ : DifferentiableAt ℝ u₂ (τ z))
    (hv₂ : DifferentiableAt ℝ v₂ (τ z)) (hτ : DifferentiableAt ℝ τ z)
    (hinj₂ : Function.Injective (fderiv ℝ F₂ (τ z)))
    (hτ_inj : Function.Injective (fderiv ℝ τ z))
    (hFeq : F₁ =ᶠ[nhds z] F₂ ∘ τ) (hueq : u₁ =ᶠ[nhds z] u₂ ∘ τ) (hveq : v₁ =ᶠ[nhds z] v₂ ∘ τ) :
    ∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix F₁ z)⁻¹) i j * fderiv ℝ u₁ z (coordinateVector i) * fderiv ℝ v₁ z (coordinateVector j) =
    ∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix F₂ (τ z))⁻¹) i j * fderiv ℝ u₂ (τ z) (coordinateVector i) * fderiv ℝ v₂ (τ z) (coordinateVector j) := by
  let J := LinearMap.toMatrix' (fderiv ℝ τ z).toLinearMap
  let G₁ := metricMatrix F₁ z
  let G₂ := metricMatrix F₂ (τ z)
  have hG : G₁ = Jᵀ * G₂ * J := metricMatrix_change_of_vars hF₂ hτ hFeq
  have hG₂_unit : IsUnit G₂.det := (metricMatrix_det_pos hinj₂).ne'.isUnit
  have hJ_unit : IsUnit J.det := by
    have hlin_inj : Function.Injective (fderiv ℝ τ z).toLinearMap := hτ_inj
    have hsurj : Function.Surjective (fderiv ℝ τ z).toLinearMap :=
      LinearMap.injective_iff_surjective.mp hlin_inj
    let heqv := LinearEquiv.ofBijective (fderiv ℝ τ z).toLinearMap ⟨hlin_inj, hsurj⟩
    let K : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' heqv.symm.toLinearMap
    have hJK : J * K = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hcomp : (fderiv ℝ τ z).toLinearMap.comp heqv.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun w => heqv.apply_symm_apply w
      rw [hcomp, LinearMap.toMatrix'_id]
    have hdet1 : J.det * K.det = 1 := by rw [← Matrix.det_mul, hJK, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨K.det, hdet1⟩
  have hJT_unit : IsUnit Jᵀ.det := by rw [Matrix.det_transpose]; exact hJ_unit
  have hG₁_inv : G₁⁻¹ = J⁻¹ * G₂⁻¹ * (Jᵀ)⁻¹ := by
    have hmul : (Jᵀ * G₂ * J) * (J⁻¹ * G₂⁻¹ * (Jᵀ)⁻¹) = 1 := by
      calc (Jᵀ * G₂ * J) * (J⁻¹ * G₂⁻¹ * (Jᵀ)⁻¹)
          = Jᵀ * G₂ * (J * J⁻¹) * G₂⁻¹ * (Jᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Jᵀ * (G₂ * G₂⁻¹) * (Jᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hJ_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Jᵀ * (Jᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hG₂_unit, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv _ hJT_unit
    rw [hG]
    exact Matrix.inv_eq_right_inv hmul
  have hJi_eq : ∀ i : Fin d, fderiv ℝ τ z (coordinateVector i) =
      ∑ k : Fin d, J k i • coordinateVector k := by
    intro i
    ext l
    have hJl : J l i = fderiv ℝ τ z (coordinateVector i) l :=
      LinearMap.toMatrix'_apply (fderiv ℝ τ z).toLinearMap l i
    simp [hJl, coordinateVector, Finset.sum_apply, Pi.single_apply]
  have hdu : (fun i => fderiv ℝ u₁ z (coordinateVector i)) =
      Jᵀ.mulVec (fun k => fderiv ℝ u₂ (τ z) (coordinateVector k)) := by
    ext i
    rw [hueq.fderiv_eq, fderiv_comp z hu₂ hτ, ContinuousLinearMap.comp_apply, hJi_eq i, map_sum]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hdv : (fun j => fderiv ℝ v₁ z (coordinateVector j)) =
      Jᵀ.mulVec (fun k => fderiv ℝ v₂ (τ z) (coordinateVector k)) := by
    ext j
    rw [hveq.fderiv_eq, fderiv_comp z hv₂ hτ, ContinuousLinearMap.comp_apply, hJi_eq j, map_sum]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [bilinear_sum_eq_dotProduct_mulVec G₁⁻¹, bilinear_sum_eq_dotProduct_mulVec G₂⁻¹,
    hdu, hdv]
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hG₁_inv]
  have hsimp : J * (J⁻¹ * G₂⁻¹ * (Jᵀ)⁻¹) * Jᵀ = G₂⁻¹ := by
    calc J * (J⁻¹ * G₂⁻¹ * (Jᵀ)⁻¹) * Jᵀ
        = (J * J⁻¹) * G₂⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) := by simp only [Matrix.mul_assoc]
      _ = G₂⁻¹ := by rw [Matrix.mul_nonsing_inv _ hJ_unit, Matrix.nonsing_inv_mul _ hJT_unit, Matrix.one_mul, Matrix.mul_one]
  rw [hsimp]

-- 3.6: Weak-form coordinate invariance of laplaceBeltrami between any two maximalAtlas charts!
lemma laplaceBeltrami_chart_invariant {d e : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {φ₁ φ₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hφ₂ : φ₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ f)
    {x : M} (hx₁ : x ∈ φ₁.source) (hx₂ : x ∈ φ₂.source) :
    laplaceBeltrami (embed ∘ φ₁.symm) (f ∘ φ₁.symm) (φ₁ x) =
    laplaceBeltrami (embed ∘ φ₂.symm) (f ∘ φ₂.symm) (φ₂ x) := by
  classical
  let F₁ := embed ∘ φ₁.symm
  let F₂ := embed ∘ φ₂.symm
  let f₁ := f ∘ φ₁.symm
  let f₂ := f ∘ φ₂.symm
  let τ : OpenPartialHomeomorph (Coordinates d) (Coordinates d) := φ₁.symm.trans φ₂
  let z₀ := φ₁ x
  have hz₀ : z₀ ∈ τ.source := ⟨φ₁.map_source hx₁, by simpa [z₀, φ₁.left_inv hx₁] using hx₂⟩
  have hτz₀ : τ z₀ = φ₂ x := by simp [τ, z₀, φ₁.left_inv hx₁]
  have hF₁_cd : ∀ z ∈ τ.source, ContDiffAt ℝ ∞ F₁ z := fun z hz =>
    contDiffAt_comp_chart_symm hφ₁ hemb.contMDiff hz.1
  have hF₁_inj : ∀ z ∈ τ.source, Function.Injective (fderiv ℝ F₁ z) := fun z hz =>
    fderiv_embed_chart_injective hemb hφ₁ hz.1
  have hf₁_cd : ∀ z ∈ τ.source, ContDiffAt ℝ ∞ f₁ z := fun z hz =>
    contDiffAt_comp_chart_symm hφ₁ hf hz.1
  have hF₂_cd : ∀ w ∈ τ.target, ContDiffAt ℝ ∞ F₂ w := fun w hw =>
    contDiffAt_comp_chart_symm hφ₂ hemb.contMDiff hw.1
  have hF₂_inj : ∀ w ∈ τ.target, Function.Injective (fderiv ℝ F₂ w) := fun w hw =>
    fderiv_embed_chart_injective hemb hφ₂ hw.1
  have hf₂_cd : ∀ w ∈ τ.target, ContDiffAt ℝ ∞ f₂ w := fun w hw =>
    contDiffAt_comp_chart_symm hφ₂ hf hw.1
  have hτ_cd : ∀ z ∈ τ.source, ContDiffAt ℝ ∞ τ z := fun z hz =>
    chart_transition_contDiffAt hφ₁ hφ₂ hz
  have hτ_inj : ∀ z ∈ τ.source, Function.Injective (fderiv ℝ τ z) := fun z hz =>
    chart_transition_fderiv_injective hφ₁ hφ₂ hz
  have hτs_cd : ∀ w ∈ τ.target, ContDiffAt ℝ ∞ τ.symm w := fun w hw =>
    chart_transition_symm_contDiffAt hφ₁ hφ₂ hw
  let h : Coordinates d → ℝ := fun z =>
    (laplaceBeltrami F₁ f₁ z - laplaceBeltrami F₂ f₂ (τ z)) * volumeDensity F₁ z
  by_contra hne
  have hhz₀_ne : h z₀ ≠ 0 := by
    have hv_ne : volumeDensity F₁ z₀ ≠ 0 := ne_of_gt (volumeDensity_pos (hF₁_inj z₀ hz₀))
    intro h0
    rcases mul_eq_zero.mp h0 with hsub | hv0
    · exact hne (by rw [← hτz₀]; exact sub_eq_zero.mp hsub)
    · exact hv_ne hv0
  have hh_cont : ContinuousAt h z₀ := by
    have h1 := (laplaceBeltrami_contDiffAt (hF₁_cd z₀ hz₀) (hF₁_inj z₀ hz₀) (hf₁_cd z₀ hz₀)).continuousAt
    have h2 : ContinuousAt (fun z => laplaceBeltrami F₂ f₂ (τ z)) z₀ :=
      ((laplaceBeltrami_contDiffAt (hF₂_cd (τ z₀) (τ.map_source hz₀))
        (hF₂_inj (τ z₀) (τ.map_source hz₀)) (hf₂_cd (τ z₀) (τ.map_source hz₀))).continuousAt).comp
        ((hτ_cd z₀ hz₀).continuousAt)
    have h3 := (volumeDensity_contDiffAt (hF₁_cd z₀ hz₀) (hF₁_inj z₀ hz₀)).continuousAt
    exact (h1.sub h2).mul h3
  have hpos_z₀ : 0 < h z₀ * h z₀ := mul_self_pos.mpr hhz₀_ne
  have hnhds : ∀ᶠ z in nhds z₀, z ∈ τ.source ∧ 0 < h z₀ * h z :=
    Filter.Eventually.and (τ.open_source.mem_nhds hz₀)
      ((continuousAt_const.mul hh_cont).eventually (Ioi_mem_nhds hpos_z₀))
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  let b : ContDiffBump z₀ := ⟨R / 4, R / 2, by linarith, by linarith⟩
  let η₁ : Coordinates d → ℝ := b
  have hη₁_cd : ContDiff ℝ ∞ η₁ := b.contDiff
  have hη₁_supp : HasCompactSupport η₁ := b.hasCompactSupport
  have hball_sub : Metric.closedBall z₀ (R / 2) ⊆ Metric.ball z₀ R :=
    Metric.closedBall_subset_ball (by linarith)
  have hη₁_tsupp : tsupport η₁ ⊆ τ.source := by
    intro z hz
    rw [b.tsupport_eq] at hz
    exact (hR_sub z (hball_sub hz)).1
  let η₂ : Coordinates d → ℝ := fun w => if w ∈ τ.target then η₁ (τ.symm w) else 0
  have hK_comp : IsCompact (τ '' Metric.closedBall z₀ (R / 2)) :=
    (isCompact_closedBall z₀ (R / 2)).image_of_continuousOn
      (τ.continuousOn.mono (fun z hz => (hR_sub z (hball_sub hz)).1))
  have hK_sub : τ '' Metric.closedBall z₀ (R / 2) ⊆ τ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact τ.map_source (hR_sub z (hball_sub hz)).1
  have hη₂_supp_sub : Function.support η₂ ⊆ τ '' Metric.closedBall z₀ (R / 2) := by
    intro w hw
    by_cases hwt : w ∈ τ.target
    · have hne1 : η₁ (τ.symm w) ≠ 0 := by simpa [η₂, hwt] using hw
      have hmem : τ.symm w ∈ Metric.closedBall z₀ (R / 2) := by
        rw [← b.tsupport_eq]
        exact subset_tsupport η₁ hne1
      exact ⟨τ.symm w, hmem, τ.right_inv hwt⟩
    · simp [η₂, hwt] at hw
  have hη₂_tsupp_sub_K : tsupport η₂ ⊆ τ '' Metric.closedBall z₀ (R / 2) :=
    closure_minimal hη₂_supp_sub hK_comp.isClosed
  have hη₂_tsupp : tsupport η₂ ⊆ τ.target := hη₂_tsupp_sub_K.trans hK_sub
  have hη₂_supp : HasCompactSupport η₂ :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hη₂_supp_sub
  have hη₂_cd : ContDiff ℝ ∞ η₂ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hwt : w ∈ τ.target
    · have hev : η₂ =ᶠ[nhds w] η₁ ∘ τ.symm := by
        filter_upwards [τ.open_target.mem_nhds hwt] with u hu
        simp [η₂, hu]
      exact (hη₁_cd.contDiffAt.comp w (hτs_cd w hwt)).congr_of_eventuallyEq hev
    · have hnotK : w ∉ τ '' Metric.closedBall z₀ (R / 2) := fun hm => hwt (hK_sub hm)
      have hev : η₂ =ᶠ[nhds w] 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnotK] with u hu
        by_contra hne2
        exact hu (hη₂_supp_sub hne2)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hFeq : ∀ z ∈ τ.source, F₁ =ᶠ[nhds z] F₂ ∘ τ := by
    intro z hz
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    have hw2 : φ₁.symm w ∈ φ₂.source := hw.2
    simp only [F₁, F₂, τ, Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      φ₂.left_inv hw2]
  have hfeq : ∀ z ∈ τ.source, f₁ =ᶠ[nhds z] f₂ ∘ τ := by
    intro z hz
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    have hw2 : φ₁.symm w ∈ φ₂.source := hw.2
    simp only [f₁, f₂, τ, Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      φ₂.left_inv hw2]
  have hηeq : ∀ z ∈ τ.source, η₁ =ᶠ[nhds z] η₂ ∘ τ := by
    intro z hz
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    simp [η₂, τ.map_source hw, τ.left_inv hw]
  have hibp1 := local_ibp_laplaceBeltrami hF₁_cd hF₁_inj hf₁_cd hη₁_cd hη₁_supp hη₁_tsupp
  have hibp2 := local_ibp_laplaceBeltrami hF₂_cd hF₂_inj hf₂_cd hη₂_cd hη₂_supp hη₂_tsupp
  let Gfn₁ : Coordinates d → ℝ := fun z =>
    (∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix F₁ z)⁻¹) i j * fderiv ℝ η₁ z (coordinateVector i) * fderiv ℝ f₁ z (coordinateVector j)) *
    volumeDensity F₁ z
  let Gfn₂ : Coordinates d → ℝ := fun w =>
    (∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix F₂ w)⁻¹) i j * fderiv ℝ η₂ w (coordinateVector i) * fderiv ℝ f₂ w (coordinateVector j)) *
    volumeDensity F₂ w
  have hG_eq : ∫ z, Gfn₁ z = ∫ w, Gfn₂ w := by
    have h1 : ∫ z, Gfn₁ z = ∫ z in τ.source, Gfn₁ z := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
      have hη0 : η₁ =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport η₁).isOpen_compl.mem_nhds hnot] with u hu
        by_contra hne0; exact hu (subset_tsupport η₁ hne0)
      have hfd0 := fderiv_eq_zero_of_eventuallyEq_zero hη0
      simp [Gfn₁, hfd0]
    have h2 : ∫ w, Gfn₂ w = ∫ w in τ.target, Gfn₂ w := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have hnot : w ∉ tsupport η₂ := fun hm => hw (hη₂_tsupp hm)
      have hη0 : η₂ =ᶠ[nhds w] 0 := by
        filter_upwards [(isClosed_tsupport η₂).isOpen_compl.mem_nhds hnot] with u hu
        by_contra hne0; exact hu (subset_tsupport η₂ hne0)
      have hfd0 := fderiv_eq_zero_of_eventuallyEq_zero hη0
      simp [Gfn₂, hfd0]
    have hcov := MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul
      volume (f := τ) (f' := fderiv ℝ τ)
      (fun z hz => ((hτ_cd z hz).differentiableAt (by simp)).hasFDerivAt) Gfn₂
    rw [h1, h2, hcov]
    refine MeasureTheory.setIntegral_congr_fun τ.open_source.measurableSet fun z hz => ?_
    have hgrad := grad_inner_change_of_vars
      ((hF₂_cd (τ z) (τ.map_source hz)).differentiableAt (by simp))
      ((hη₂_cd.contDiffAt).differentiableAt (by simp))
      ((hf₂_cd (τ z) (τ.map_source hz)).differentiableAt (by simp))
      ((hτ_cd z hz).differentiableAt (by simp))
      (hF₂_inj (τ z) (τ.map_source hz))
      (hτ_inj z hz)
      (hFeq z hz) (hηeq z hz) (hfeq z hz)
    have hvol := volumeDensity_change_of_vars
      ((hF₂_cd (τ z) (τ.map_source hz)).differentiableAt (by simp))
      ((hτ_cd z hz).differentiableAt (by simp))
      (hFeq z hz)
    simp only [Gfn₁, Gfn₂, smul_eq_mul]
    rw [hgrad, hvol]
    ring
  have hL2_eq : ∫ w, η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w =
      ∫ z, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z := by
    have h2 : ∫ w, η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w =
        ∫ w in τ.target, η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have hnot : w ∉ tsupport η₂ := fun hm => hw (hη₂_tsupp hm)
      have hη0 : η₂ w = 0 := by by_contra hne0; exact hnot (subset_tsupport η₂ hne0)
      simp [hη0]
    have h1 : ∫ z, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z =
        ∫ z in τ.source, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
      have hη0 : η₁ z = 0 := by by_contra hne0; exact hnot (subset_tsupport η₁ hne0)
      simp [hη0]
    have hcov := MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul
      volume (f := τ) (f' := fderiv ℝ τ)
      (fun z hz => ((hτ_cd z hz).differentiableAt (by simp)).hasFDerivAt)
      (fun w => η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w)
    rw [h2, h1, hcov]
    refine MeasureTheory.setIntegral_congr_fun τ.open_source.measurableSet fun z hz => ?_
    have hvol := volumeDensity_change_of_vars
      ((hF₂_cd (τ z) (τ.map_source hz)).differentiableAt (by simp))
      ((hτ_cd z hz).differentiableAt (by simp))
      (hFeq z hz)
    have hηz : η₂ (τ z) = η₁ z := by simp [η₂, τ.map_source hz, τ.left_inv hz]
    simp only [smul_eq_mul, hηz, hvol]
    ring
  have hint_eq : ∫ z, η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z =
      ∫ z, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z := by
    calc ∫ z, η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z
        = - ∫ z, Gfn₁ z := hibp1
      _ = - ∫ w, Gfn₂ w := by rw [hG_eq]
      _ = ∫ w, η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w := hibp2.symm
      _ = ∫ z, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z := hL2_eq
  have hcont1 : Continuous (fun z => η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ τ.source
    · exact (hη₁_cd.continuous.continuousAt.mul
        (laplaceBeltrami_contDiffAt (hF₁_cd z hz) (hF₁_inj z hz) (hf₁_cd z hz)).continuousAt).mul
        (volumeDensity_contDiffAt (hF₁_cd z hz) (hF₁_inj z hz)).continuousAt
    · have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
      have h0 : (fun w => η₁ w * laplaceBeltrami F₁ f₁ w * volumeDensity F₁ w) =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport η₁).isOpen_compl.mem_nhds hnot] with u hu
        have hu0 : η₁ u = 0 := by by_contra hne0; exact hu (subset_tsupport η₁ hne0)
        simp [hu0]
      exact continuousAt_const.congr h0.symm
  have hcont2 : Continuous (fun z => η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ τ.source
    · exact (hη₁_cd.continuous.continuousAt.mul
        (((laplaceBeltrami_contDiffAt (hF₂_cd (τ z) (τ.map_source hz))
          (hF₂_inj (τ z) (τ.map_source hz)) (hf₂_cd (τ z) (τ.map_source hz))).continuousAt).comp
          (hτ_cd z hz).continuousAt)).mul
        (volumeDensity_contDiffAt (hF₁_cd z hz) (hF₁_inj z hz)).continuousAt
    · have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
      have h0 : (fun w => η₁ w * laplaceBeltrami F₂ f₂ (τ w) * volumeDensity F₁ w) =ᶠ[nhds z] 0 := by
        filter_upwards [(isClosed_tsupport η₁).isOpen_compl.mem_nhds hnot] with u hu
        have hu0 : η₁ u = 0 := by by_contra hne0; exact hu (subset_tsupport η₁ hne0)
        simp [hu0]
      exact continuousAt_const.congr h0.symm
  have hint1 : Integrable (fun z => η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z) :=
    hcont1.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hη₁_supp fun z hz =>
        subset_tsupport η₁ fun h0 => hz (by simp [h0]))
  have hint2 : Integrable (fun z => η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z) :=
    hcont2.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hη₁_supp fun z hz =>
        subset_tsupport η₁ fun h0 => hz (by simp [h0]))
  have hint_diff : ∫ z, h z₀ * (η₁ z * h z) = 0 := by
    rw [MeasureTheory.integral_const_mul]
    have hsub : (fun z => η₁ z * h z) =
        fun z => η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z -
                 η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z := by
      ext z; simp only [h]; ring
    rw [hsub, MeasureTheory.integral_sub hint1 hint2, hint_eq, sub_self, mul_zero]
  have hnonneg : ∀ z, 0 ≤ h z₀ * (η₁ z * h z) := by
    intro z
    by_cases hz : z ∈ Metric.closedBall z₀ (R / 2)
    · have hpos := (hR_sub z (hball_sub hz)).2
      have hb0 : 0 ≤ η₁ z := b.nonneg
      have : h z₀ * (η₁ z * h z) = η₁ z * (h z₀ * h z) := by ring
      rw [this]
      exact mul_nonneg hb0 (le_of_lt hpos)
    · have hb0 : η₁ z = 0 := by
        by_contra hne0
        have : z ∈ tsupport η₁ := subset_tsupport η₁ hne0
        rw [b.tsupport_eq] at this
        exact hz this
      simp [hb0]
  have hcont_pos : Continuous (fun z => h z₀ * (η₁ z * h z)) := by
    have heq_fn : (fun z => h z₀ * (η₁ z * h z)) =
        fun z => h z₀ * (η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z -
                         η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z) := by
      ext z; simp only [h]; ring
    rw [heq_fn]
    exact continuous_const.mul (hcont1.sub hcont2)
  have hint_pos : Integrable (fun z => h z₀ * (η₁ z * h z)) := by
    have hsub : (fun z => h z₀ * (η₁ z * h z)) =
        fun z => h z₀ * (η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z -
                         η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z) := by
      ext z; simp only [h]; ring
    rw [hsub]
    exact (hint1.sub hint2).const_mul (h z₀)
  have hae_zero : (fun z => h z₀ * (η₁ z * h z)) =ᵐ[volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg hnonneg hint_pos).mp hint_diff
  have heq_zero : (fun z => h z₀ * (η₁ z * h z)) = 0 :=
    (Continuous.ae_eq_iff_eq volume hcont_pos continuous_const).mp hae_zero
  have hat_z₀ : h z₀ * (η₁ z₀ * h z₀) = 0 := congr_fun heq_zero z₀
  have hb_z₀ : η₁ z₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by linarith : (0 : ℝ) ≤ R / 4))
  rw [hb_z₀, one_mul] at hat_z₀
  exact (ne_of_gt hpos_z₀) hat_z₀

-- 3.7: Integral of a continuous function supported in chartAt α via IsInducedVolume
lemma integral_eq_chart_integral_of_tsupport_subset {d e : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {μ : Measure M} (hvol : IsInducedVolume (d := d) embed μ)
    (α : M)
    {g : M → ℝ} (hg : Continuous g)
    (hsupp : tsupport g ⊆ (chartAt (Coordinates d) α).source) :
    ∫ x, g x ∂μ =
    ∫ z : Coordinates d,
      Set.indicator (chartAt (Coordinates d) α).target
        (g ∘ (chartAt (Coordinates d) α).symm) z *
      volumeDensity (embed ∘ (chartAt (Coordinates d) α).symm) z := by
  let φ := chartAt (Coordinates d) α
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas α
  have hK_comp : IsCompact (φ '' tsupport g) :=
    (isClosed_tsupport g).isCompact.image_of_continuousOn (φ.continuousOn.mono hsupp)
  have hK_sub : φ '' tsupport g ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩; exact φ.map_source (hsupp hx)
  have hind_cont : Continuous (Set.indicator φ.target (g ∘ φ.symm)) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hzt : z ∈ φ.target
    · have hev : Set.indicator φ.target (g ∘ φ.symm) =ᶠ[nhds z] (g ∘ φ.symm) := by
        filter_upwards [φ.open_target.mem_nhds hzt] with w hw
        exact Set.indicator_of_mem hw _
      exact (hg.continuousAt.comp (φ.continuousAt_symm hzt)).congr hev.symm
    · have hnotK : z ∉ φ '' tsupport g := fun hm => hzt (hK_sub hm)
      have hev : Set.indicator φ.target (g ∘ φ.symm) =ᶠ[nhds z] 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnotK] with w hw
        by_cases hwt : w ∈ φ.target
        · rw [Set.indicator_of_mem hwt, Function.comp_apply]
          by_contra hne0
          exact hw ⟨φ.symm w, subset_tsupport g hne0, φ.right_inv hwt⟩
        · exact Set.indicator_of_notMem hwt _
      exact continuousAt_const.congr hev.symm
  have hφ_aem : AEMeasurable φ (μ.restrict φ.source) :=
    φ.continuousOn.aemeasurable φ.open_source.measurableSet
  have hstep1 :
      ∫ z, Set.indicator φ.target (g ∘ φ.symm) z ∂(Measure.map φ (μ.restrict φ.source)) =
      ∫ x, g x ∂μ := by
    rw [MeasureTheory.integral_map hφ_aem hind_cont.aestronglyMeasurable]
    have hcongr :
        ∫ x in φ.source, Set.indicator φ.target (g ∘ φ.symm) (φ x) ∂μ =
        ∫ x in φ.source, g x ∂μ := by
      refine MeasureTheory.setIntegral_congr_fun φ.open_source.measurableSet fun x hx => ?_
      rw [Set.indicator_of_mem (φ.map_source hx), Function.comp_apply, φ.left_inv hx]
    rw [hcongr]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra hne0
    exact hx (hsupp (subset_tsupport g hne0))
  have hvol_α : Measure.map φ (μ.restrict φ.source) =
      (volume.withDensity
        (fun z => ENNReal.ofReal (volumeDensity (embed ∘ φ.symm) z))).restrict φ.target :=
    hvol α
  rw [hvol_α, MeasureTheory.restrict_withDensity φ.open_target.measurableSet] at hstep1
  have hdens_cont : ContinuousOn
      (fun z => ENNReal.ofReal (volumeDensity (embed ∘ φ.symm) z)) φ.target := by
    intro z hz
    have hcd := volumeDensity_contDiffAt
      (contDiffAt_comp_chart_symm hφ hemb.contMDiff hz)
      (fderiv_embed_chart_injective hemb hφ hz)
    exact (ENNReal.continuous_ofReal.continuousAt.comp hcd.continuousAt).continuousWithinAt
  have hdens_aem : AEMeasurable
      (fun z => ENNReal.ofReal (volumeDensity (embed ∘ φ.symm) z))
      (volume.restrict φ.target) :=
    hdens_cont.aemeasurable φ.open_target.measurableSet
  have hdens_lt : ∀ᵐ z ∂(volume.restrict φ.target),
      ENNReal.ofReal (volumeDensity (embed ∘ φ.symm) z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdens_aem hdens_lt] at hstep1
  rw [← hstep1]
  have hset_int :
      ∫ z in φ.target,
        (ENNReal.ofReal (volumeDensity (embed ∘ φ.symm) z)).toReal •
          Set.indicator φ.target (g ∘ φ.symm) z =
      ∫ z in φ.target,
        Set.indicator φ.target (g ∘ φ.symm) z * volumeDensity (embed ∘ φ.symm) z := by
    refine MeasureTheory.setIntegral_congr_fun φ.open_target.measurableSet fun z _ => ?_
    have hv_nonneg : 0 ≤ volumeDensity (embed ∘ φ.symm) z := Real.sqrt_nonneg _
    rw [ENNReal.toReal_ofReal hv_nonneg, smul_eq_mul, mul_comm]
  rw [hset_int]
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  simp [Set.indicator_of_notMem hz]

-- 3.8: Global Riemannian gradient inner product & Laplacian continuity + Green's First Identity!
lemma global_laplaceBeltrami_continuous {d e : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ f) :
    Continuous (fun x : M =>
      laplaceBeltrami (embed ∘ (chartAt (Coordinates d) x).symm)
        (f ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let φ := chartAt (Coordinates d) x₀
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x₀
  have hev : (fun x : M =>
      laplaceBeltrami (embed ∘ (chartAt (Coordinates d) x).symm)
        (f ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x)) =ᶠ[nhds x₀]
      (fun x : M => laplaceBeltrami (embed ∘ φ.symm) (f ∘ φ.symm) (φ x)) := by
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source _ x₀)] with x hx
    exact laplaceBeltrami_chart_invariant hemb (IsManifold.chart_mem_maximalAtlas x) hφ hf
      (mem_chart_source _ x) hx
  have hcont_loc : ContinuousAt (fun x : M => laplaceBeltrami (embed ∘ φ.symm) (f ∘ φ.symm) (φ x)) x₀ := by
    have hz₀ : φ x₀ ∈ φ.target := φ.map_source (mem_chart_source _ x₀)
    have hcd := laplaceBeltrami_contDiffAt
      (contDiffAt_comp_chart_symm hφ hemb.contMDiff hz₀)
      (fderiv_embed_chart_injective hemb hφ hz₀)
      (contDiffAt_comp_chart_symm hφ hf hz₀)
    exact hcd.continuousAt.comp (φ.continuousAt (mem_chart_source _ x₀))
  exact hcont_loc.congr hev.symm

lemma grad_inner_chart_invariant {d e : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {φ₁ φ₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hφ₂ : φ₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {u v : M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ u)
    (hv : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ v)
    {x : M} (hx₁ : x ∈ φ₁.source) (hx₂ : x ∈ φ₂.source) :
    ∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix (embed ∘ φ₁.symm) (φ₁ x))⁻¹) i j *
        fderiv ℝ (u ∘ φ₁.symm) (φ₁ x) (coordinateVector i) *
        fderiv ℝ (v ∘ φ₁.symm) (φ₁ x) (coordinateVector j) =
    ∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix (embed ∘ φ₂.symm) (φ₂ x))⁻¹) i j *
        fderiv ℝ (u ∘ φ₂.symm) (φ₂ x) (coordinateVector i) *
        fderiv ℝ (v ∘ φ₂.symm) (φ₂ x) (coordinateVector j) := by
  let τ := φ₁.symm.trans φ₂
  have hz : φ₁ x ∈ τ.source := ⟨φ₁.map_source hx₁, by simpa [φ₁.left_inv hx₁] using hx₂⟩
  have hτz : τ (φ₁ x) = φ₂ x := by simp [τ, φ₁.left_inv hx₁]
  have hFeq : (embed ∘ φ₁.symm) =ᶠ[nhds (φ₁ x)] (embed ∘ φ₂.symm) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    have hw2 : φ₁.symm w ∈ φ₂.source := hw.2
    simp only [τ, Function.comp_apply, OpenPartialHomeomorph.trans_apply, φ₂.left_inv hw2]
  have hueq : (u ∘ φ₁.symm) =ᶠ[nhds (φ₁ x)] (u ∘ φ₂.symm) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    have hw2 : φ₁.symm w ∈ φ₂.source := hw.2
    simp only [τ, Function.comp_apply, OpenPartialHomeomorph.trans_apply, φ₂.left_inv hw2]
  have hveq : (v ∘ φ₁.symm) =ᶠ[nhds (φ₁ x)] (v ∘ φ₂.symm) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    have hw2 : φ₁.symm w ∈ φ₂.source := hw.2
    simp only [τ, Function.comp_apply, OpenPartialHomeomorph.trans_apply, φ₂.left_inv hw2]
  have hres := grad_inner_change_of_vars
    ((contDiffAt_comp_chart_symm hφ₂ hemb.contMDiff (τ.map_source hz).1).differentiableAt (by simp))
    ((contDiffAt_comp_chart_symm hφ₂ hu (τ.map_source hz).1).differentiableAt (by simp))
    ((contDiffAt_comp_chart_symm hφ₂ hv (τ.map_source hz).1).differentiableAt (by simp))
    ((chart_transition_contDiffAt hφ₁ hφ₂ hz).differentiableAt (by simp))
    (fderiv_embed_chart_injective hemb hφ₂ (τ.map_source hz).1)
    (chart_transition_fderiv_injective hφ₁ hφ₂ hz)
    hFeq hueq hveq
  simpa [hτz] using hres

lemma global_grad_inner_continuous {d e : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {u v : M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ u)
    (hv : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ v) :
    Continuous (fun x : M =>
      ∑ i : Fin d, ∑ j : Fin d,
        ((metricMatrix (embed ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x))⁻¹) i j *
          fderiv ℝ (u ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) (coordinateVector i) *
          fderiv ℝ (v ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) (coordinateVector j)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let φ := chartAt (Coordinates d) x₀
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x₀
  have hev : (fun x : M =>
      ∑ i : Fin d, ∑ j : Fin d,
        ((metricMatrix (embed ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x))⁻¹) i j *
          fderiv ℝ (u ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) (coordinateVector i) *
          fderiv ℝ (v ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) (coordinateVector j)) =ᶠ[nhds x₀]
      (fun x : M =>
        ∑ i : Fin d, ∑ j : Fin d,
          ((metricMatrix (embed ∘ φ.symm) (φ x))⁻¹) i j *
            fderiv ℝ (u ∘ φ.symm) (φ x) (coordinateVector i) *
            fderiv ℝ (v ∘ φ.symm) (φ x) (coordinateVector j)) := by
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source _ x₀)] with x hx
    exact grad_inner_chart_invariant hemb (IsManifold.chart_mem_maximalAtlas x) hφ hu hv
      (mem_chart_source _ x) hx
  have hz₀ : φ x₀ ∈ φ.target := φ.map_source (mem_chart_source _ x₀)
  have hcd : ContDiffAt ℝ ∞ (fun z =>
      ∑ i : Fin d, ∑ j : Fin d,
        ((metricMatrix (embed ∘ φ.symm) z)⁻¹) i j *
          fderiv ℝ (u ∘ φ.symm) z (coordinateVector i) *
          fderiv ℝ (v ∘ φ.symm) z (coordinateVector j)) (φ x₀) := by
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    exact ((metricMatrix_inv_entry_contDiffAt (contDiffAt_comp_chart_symm hφ hemb.contMDiff hz₀)
      (fderiv_embed_chart_injective hemb hφ hz₀) i j).mul
      (((contDiffAt_comp_chart_symm hφ hu hz₀).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).mul
      (((contDiffAt_comp_chart_symm hφ hv hz₀).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  exact (hcd.continuousAt.comp (φ.continuousAt (mem_chart_source _ x₀))).congr hev.symm

-- 3.9: GREEN'S FIRST IDENTITY on any compact smoothly embedded manifold!
lemma greens_first_identity {d e : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {μ : Measure M} [IsFiniteMeasure μ] (hvol : IsInducedVolume (d := d) embed μ)
    {u v : M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ u)
    (hv : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ v) :
    ∫ x, u x *
        laplaceBeltrami (embed ∘ (chartAt (Coordinates d) x).symm)
          (v ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) ∂μ =
    - ∫ x,
        (∑ i : Fin d, ∑ j : Fin d,
          ((metricMatrix (embed ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x))⁻¹) i j *
            fderiv ℝ (u ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) (coordinateVector i) *
            fderiv ℝ (v ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) (coordinateVector j)) ∂μ := by
  classical
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source
    (I := 𝓘(ℝ, Coordinates d)) (M := M)
  have hfin : {α : M | (Function.support (ρ α) ∩ Set.univ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  let S : Finset M := hfin.toFinset
  have hρ_zero_off : ∀ α ∉ S, ∀ x : M, ρ α x = 0 := by
    intro α hα x
    by_contra hne
    have hmem : α ∈ {α : M | (Function.support (ρ α) ∩ Set.univ).Nonempty} :=
      ⟨x, hne, Set.mem_univ x⟩
    exact hα (hfin.mem_toFinset.mpr hmem)
  have hρ_sum_one : ∀ x : M, ∑ α ∈ S, ρ α x = 1 := by
    intro x
    have hsub : ρ.finsupport x ⊆ S := by
      intro α hα
      rw [ρ.mem_finsupport] at hα
      exact hfin.mem_toFinset.mpr ⟨x, hα, Set.mem_univ x⟩
    exact ρ.sum_finsupport' x (Set.mem_univ x) hsub
  let Δv : M → ℝ := fun x =>
    laplaceBeltrami (embed ∘ (chartAt (Coordinates d) x).symm)
      (v ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x)
  let gradPair : (M → ℝ) → (M → ℝ) → M → ℝ := fun a b x =>
    ∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix (embed ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x))⁻¹) i j *
        fderiv ℝ (a ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) (coordinateVector i) *
        fderiv ℝ (b ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) (coordinateVector j)
  have hΔv_cont : Continuous Δv := global_laplaceBeltrami_continuous hemb hv
  have hguv_cont : Continuous (gradPair u v) := global_grad_inner_continuous hemb hu hv
  have hlhs_decomp : ∫ x, u x * Δv x ∂μ = ∑ α ∈ S, ∫ x, (ρ α x * u x) * Δv x ∂μ := by
    rw [← MeasureTheory.integral_finsetSum]
    · congr 1
      ext x
      rw [← Finset.sum_mul, ← Finset.sum_mul, hρ_sum_one x, one_mul]
    · intro α _
      exact ((((ρ α).contMDiff.continuous.mul hu.continuous).mul hΔv_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hpiece : ∀ α ∈ S,
      ∫ x, (ρ α x * u x) * Δv x ∂μ =
      - ∫ x, ρ α x * gradPair u v x ∂μ - ∫ x, u x * gradPair (ρ α) v x ∂μ := by
    intro α _
    let φ := chartAt (Coordinates d) α
    have hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas α
    have htsupp_ρ : tsupport (ρ α) ⊆ φ.source := hρ_sub α
    have htsupp_prod : tsupport (fun x => (ρ α x * u x) * Δv x) ⊆ φ.source :=
      (closure_minimal (fun x hx => subset_tsupport (ρ α) fun h0 =>
        Function.mem_support.mp hx (by simp [h0]))
        (isClosed_tsupport (ρ α))).trans htsupp_ρ
    have hchart1 := integral_eq_chart_integral_of_tsupport_subset hemb hvol α
      (g := fun x => (ρ α x * u x) * Δv x)
      (((ρ α).contMDiff.continuous.mul hu.continuous).mul hΔv_cont) htsupp_prod
    let η : Coordinates d → ℝ := fun z =>
      if z ∈ φ.target then ρ α (φ.symm z) * u (φ.symm z) else 0
    have hK_comp : IsCompact (φ '' tsupport (ρ α)) :=
      (isClosed_tsupport (ρ α)).isCompact.image_of_continuousOn (φ.continuousOn.mono htsupp_ρ)
    have hK_sub : φ '' tsupport (ρ α) ⊆ φ.target := by
      rintro _ ⟨x, hx, rfl⟩; exact φ.map_source (htsupp_ρ hx)
    have hη_supp_sub : Function.support η ⊆ φ '' tsupport (ρ α) := by
      intro z hz
      by_cases hzt : z ∈ φ.target
      · have hne0 : ρ α (φ.symm z) ≠ 0 := fun h0 => hz (by simp [η, hzt, h0])
        exact ⟨φ.symm z, subset_tsupport (ρ α) hne0, φ.right_inv hzt⟩
      · simp [η, hzt] at hz
    have hη_tsupp : tsupport η ⊆ φ.target :=
      (closure_minimal hη_supp_sub hK_comp.isClosed).trans hK_sub
    have hη_supp : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact hK_comp hη_supp_sub
    have hη_cd : ContDiff ℝ ∞ η := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzt : z ∈ φ.target
      · have hev : η =ᶠ[nhds z] ((ρ α) ∘ φ.symm) * (u ∘ φ.symm) := by
          filter_upwards [φ.open_target.mem_nhds hzt] with w hw
          simp [η, hw]
        exact ((contDiffAt_comp_chart_symm hφ (ρ α).contMDiff hzt).mul
          (contDiffAt_comp_chart_symm hφ hu hzt)).congr_of_eventuallyEq hev
      · have hnotK : z ∉ φ '' tsupport (ρ α) := fun hm => hzt (hK_sub hm)
        have hev : η =ᶠ[nhds z] 0 := by
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnotK] with w hw
          by_contra hne0
          exact hw (hη_supp_sub hne0)
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hlhs_match :
        (fun z : Coordinates d =>
          Set.indicator φ.target ((fun x => (ρ α x * u x) * Δv x) ∘ φ.symm) z *
            volumeDensity (embed ∘ φ.symm) z) =
        (fun z : Coordinates d =>
          η z * laplaceBeltrami (embed ∘ φ.symm) (v ∘ φ.symm) z * volumeDensity (embed ∘ φ.symm) z) := by
      ext z
      by_cases hzt : z ∈ φ.target
      · have hinv : Δv (φ.symm z) = laplaceBeltrami (embed ∘ φ.symm) (v ∘ φ.symm) z := by
          have := laplaceBeltrami_chart_invariant hemb
            (IsManifold.chart_mem_maximalAtlas (φ.symm z)) hφ hv
            (mem_chart_source _ (φ.symm z)) (φ.map_target hzt)
          simpa [Δv, φ.right_inv hzt] using this
        simp [η, hzt, hinv]
      · simp [η, hzt]
    rw [hchart1, hlhs_match]
    have hibp := local_ibp_laplaceBeltrami
      (U := φ.target)
      (fun z hz => contDiffAt_comp_chart_symm hφ hemb.contMDiff hz)
      (fun z hz => fderiv_embed_chart_injective hemb hφ hz)
      (fun z hz => contDiffAt_comp_chart_symm hφ hv hz)
      hη_cd hη_supp hη_tsupp
    rw [hibp]
    have htsupp_1 : tsupport (fun x => ρ α x * gradPair u v x) ⊆ φ.source :=
      (closure_minimal (fun x hx => subset_tsupport (ρ α) fun h0 =>
        Function.mem_support.mp hx (by simp [h0]))
        (isClosed_tsupport (ρ α))).trans htsupp_ρ
    have htsupp_2 : tsupport (fun x => u x * gradPair (ρ α) v x) ⊆ φ.source := by
      refine (closure_minimal ?_ (isClosed_tsupport (ρ α))).trans htsupp_ρ
      intro x hx
      by_contra hnot
      have h0 : (ρ α : M → ℝ) =ᶠ[nhds x] 0 := by
        filter_upwards [(isClosed_tsupport (ρ α)).isOpen_compl.mem_nhds hnot] with w hw
        by_contra hne0; exact hw (subset_tsupport (ρ α) hne0)
      let ψx := chartAt (Coordinates d) x
      have h0loc : ((ρ α : M → ℝ) ∘ ψx.symm) =ᶠ[nhds (ψx x)] 0 := by
        have hcont : ContinuousAt ψx.symm (ψx x) :=
          ψx.continuousAt_symm (ψx.map_source (mem_chart_source _ x))
        have hval : ψx.symm (ψx x) = x := ψx.left_inv (mem_chart_source _ x)
        rw [← hval] at h0
        exact hcont.eventually h0
      have hfd0 := fderiv_eq_zero_of_eventuallyEq_zero h0loc
      dsimp [ψx] at hfd0
      exact Function.mem_support.mp hx (by simp [gradPair, hfd0])
    have hchart_r1 := integral_eq_chart_integral_of_tsupport_subset hemb hvol α
      (g := fun x => ρ α x * gradPair u v x)
      ((ρ α).contMDiff.continuous.mul hguv_cont) htsupp_1
    have hchart_r2 := integral_eq_chart_integral_of_tsupport_subset hemb hvol α
      (g := fun x => u x * gradPair (ρ α) v x)
      (hu.continuous.mul (global_grad_inner_continuous hemb (ρ α).contMDiff hv)) htsupp_2
    rw [hchart_r1, hchart_r2]
    let R1 : Coordinates d → ℝ := fun z =>
      Set.indicator φ.target ((fun x => ρ α x * gradPair u v x) ∘ φ.symm) z *
        volumeDensity (embed ∘ φ.symm) z
    let R2 : Coordinates d → ℝ := fun z =>
      Set.indicator φ.target ((fun x => u x * gradPair (ρ α) v x) ∘ φ.symm) z *
        volumeDensity (embed ∘ φ.symm) z
    have hR1_int : Integrable R1 := by
      have hcont : Continuous R1 := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hzt : z ∈ φ.target
        · have hev : R1 =ᶠ[nhds z] fun w =>
              (ρ α (φ.symm w) * gradPair u v (φ.symm w)) * volumeDensity (embed ∘ φ.symm) w := by
            filter_upwards [φ.open_target.mem_nhds hzt] with w hw; simp [R1, hw]
          have hc := (((((ρ α).contMDiff.continuous.mul hguv_cont)).continuousAt.comp
            (φ.continuousAt_symm hzt)).mul
            (volumeDensity_contDiffAt (contDiffAt_comp_chart_symm hφ hemb.contMDiff hzt)
              (fderiv_embed_chart_injective hemb hφ hzt)).continuousAt)
          exact hc.congr hev.symm
        · have hnotK : z ∉ φ '' tsupport (ρ α) := fun hm => hzt (hK_sub hm)
          have hev : R1 =ᶠ[nhds z] 0 := by
            filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnotK] with w hw
            by_cases hwt : w ∈ φ.target
            · have h0 : ρ α (φ.symm w) = 0 := by
                by_contra hne0
                exact hw ⟨φ.symm w, subset_tsupport (ρ α) hne0, φ.right_inv hwt⟩
              simp [R1, hwt, h0]
            · simp [R1, hwt]
          exact continuousAt_const.congr hev.symm
      have hsupp : HasCompactSupport R1 := by
        refine HasCompactSupport.of_support_subset_isCompact hK_comp fun z hz => ?_
        by_cases hzt : z ∈ φ.target
        · have hne0 : ρ α (φ.symm z) ≠ 0 := fun h0 => hz (by simp [R1, hzt, h0])
          exact ⟨φ.symm z, subset_tsupport (ρ α) hne0, φ.right_inv hzt⟩
        · simp [R1, hzt] at hz
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hR2_int : Integrable R2 := by
      have hcont : Continuous R2 := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hzt : z ∈ φ.target
        · have hev : R2 =ᶠ[nhds z] fun w =>
              (u (φ.symm w) * gradPair (ρ α) v (φ.symm w)) * volumeDensity (embed ∘ φ.symm) w := by
            filter_upwards [φ.open_target.mem_nhds hzt] with w hw; simp [R2, hw]
          have hc := (((hu.continuous.mul (global_grad_inner_continuous hemb (ρ α).contMDiff hv)).continuousAt.comp
            (φ.continuousAt_symm hzt)).mul
            (volumeDensity_contDiffAt (contDiffAt_comp_chart_symm hφ hemb.contMDiff hzt)
              (fderiv_embed_chart_injective hemb hφ hzt)).continuousAt)
          exact hc.congr hev.symm
        · have hnotK : z ∉ φ '' tsupport (ρ α) := fun hm => hzt (hK_sub hm)
          have hev : R2 =ᶠ[nhds z] 0 := by
            filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnotK] with w hw
            by_cases hwt : w ∈ φ.target
            · have hnot_ρ : φ.symm w ∉ tsupport (ρ α) := fun hm =>
                hw ⟨φ.symm w, hm, φ.right_inv hwt⟩
              have h0 : (ρ α : M → ℝ) =ᶠ[nhds (φ.symm w)] 0 := by
                filter_upwards [(isClosed_tsupport (ρ α)).isOpen_compl.mem_nhds hnot_ρ] with y hy
                by_contra hne0; exact hy (subset_tsupport (ρ α) hne0)
              let ψw := chartAt (Coordinates d) (φ.symm w)
              have h0loc : ((ρ α : M → ℝ) ∘ ψw.symm) =ᶠ[nhds (ψw (φ.symm w))] 0 := by
                have hc := ψw.continuousAt_symm (ψw.map_source (mem_chart_source _ (φ.symm w)))
                have hval : ψw.symm (ψw (φ.symm w)) = φ.symm w := ψw.left_inv (mem_chart_source _ (φ.symm w))
                rw [← hval] at h0
                exact hc.eventually h0
              have hfd0 := fderiv_eq_zero_of_eventuallyEq_zero h0loc
              dsimp [ψw] at hfd0
              simp [R2, hwt, gradPair, hfd0]
            · simp [R2, hwt]
          exact continuousAt_const.congr hev.symm
      have hsupp : HasCompactSupport R2 := by
        refine HasCompactSupport.of_support_subset_isCompact hK_comp fun z hz => ?_
        by_contra hnotK
        by_cases hzt : z ∈ φ.target
        · have hnot_ρ : φ.symm z ∉ tsupport (ρ α) := fun hm =>
            hnotK ⟨φ.symm z, hm, φ.right_inv hzt⟩
          have h0 : (ρ α : M → ℝ) =ᶠ[nhds (φ.symm z)] 0 := by
            filter_upwards [(isClosed_tsupport (ρ α)).isOpen_compl.mem_nhds hnot_ρ] with y hy
            by_contra hne0; exact hy (subset_tsupport (ρ α) hne0)
          let ψz := chartAt (Coordinates d) (φ.symm z)
          have h0loc : ((ρ α : M → ℝ) ∘ ψz.symm) =ᶠ[nhds (ψz (φ.symm z))] 0 := by
            have hc := ψz.continuousAt_symm (ψz.map_source (mem_chart_source _ (φ.symm z)))
            have hval : ψz.symm (ψz (φ.symm z)) = φ.symm z := ψz.left_inv (mem_chart_source _ (φ.symm z))
            rw [← hval] at h0
            exact hc.eventually h0
          have hfd0 := fderiv_eq_zero_of_eventuallyEq_zero h0loc
          dsimp [ψz] at hfd0
          exact Function.mem_support.mp hz (by simp [R2, hzt, gradPair, hfd0])
        · exact Function.mem_support.mp hz (by simp [R2, hzt])
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hsum_fn :
        (fun z : Coordinates d =>
          (∑ i : Fin d, ∑ j : Fin d,
            ((metricMatrix (embed ∘ φ.symm) z)⁻¹) i j *
              fderiv ℝ η z (coordinateVector i) *
              fderiv ℝ (v ∘ φ.symm) z (coordinateVector j)) *
          volumeDensity (embed ∘ φ.symm) z) =
        fun z => R1 z + R2 z := by
      ext z
      by_cases hzt : z ∈ φ.target
      · have hev : η =ᶠ[nhds z] ((ρ α : M → ℝ) ∘ φ.symm) * (u ∘ φ.symm) := by
          filter_upwards [φ.open_target.mem_nhds hzt] with w hw; simp [η, hw]
        have hd1 : DifferentiableAt ℝ ((ρ α : M → ℝ) ∘ φ.symm) z :=
          (contDiffAt_comp_chart_symm hφ (ρ α).contMDiff hzt).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (u ∘ φ.symm) z :=
          (contDiffAt_comp_chart_symm hφ hu hzt).differentiableAt (by simp)
        have hfdη : ∀ i, fderiv ℝ η z (coordinateVector i) =
            ρ α (φ.symm z) * fderiv ℝ (u ∘ φ.symm) z (coordinateVector i) +
            u (φ.symm z) * fderiv ℝ ((ρ α : M → ℝ) ∘ φ.symm) z (coordinateVector i) := by
          intro i
          rw [hev.fderiv_eq, fderiv_mul hd1 hd2]
          simp [smul_eq_mul, add_comm]
        have hinv1 : gradPair u v (φ.symm z) =
            ∑ i : Fin d, ∑ j : Fin d,
              ((metricMatrix (embed ∘ φ.symm) z)⁻¹) i j *
                fderiv ℝ (u ∘ φ.symm) z (coordinateVector i) *
                fderiv ℝ (v ∘ φ.symm) z (coordinateVector j) := by
          have := grad_inner_chart_invariant hemb
            (IsManifold.chart_mem_maximalAtlas (φ.symm z)) hφ hu hv
            (mem_chart_source _ (φ.symm z)) (φ.map_target hzt)
          simpa [gradPair, φ.right_inv hzt] using this
        have hinv2 : gradPair (ρ α) v (φ.symm z) =
            ∑ i : Fin d, ∑ j : Fin d,
              ((metricMatrix (embed ∘ φ.symm) z)⁻¹) i j *
                fderiv ℝ ((ρ α : M → ℝ) ∘ φ.symm) z (coordinateVector i) *
                fderiv ℝ (v ∘ φ.symm) z (coordinateVector j) := by
          have := grad_inner_chart_invariant hemb
            (IsManifold.chart_mem_maximalAtlas (φ.symm z)) hφ (ρ α).contMDiff hv
            (mem_chart_source _ (φ.symm z)) (φ.map_target hzt)
          simpa [gradPair, φ.right_inv hzt] using this
        simp only [R1, R2, Set.indicator_of_mem hzt, Function.comp_apply, hinv1, hinv2, hfdη]
        simp only [← add_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · have hnot : z ∉ tsupport η := fun hm => hzt (hη_tsupp hm)
        have hη0 : η =ᶠ[nhds z] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
          by_contra hne0; exact hw (subset_tsupport η hne0)
        have hfd0 := fderiv_eq_zero_of_eventuallyEq_zero hη0
        simp [R1, R2, Set.indicator_of_notMem hzt, hfd0]
    rw [hsum_fn, MeasureTheory.integral_add hR1_int hR2_int]
    ring
  rw [hlhs_decomp]
  have hsum1 : ∑ α ∈ S, ∫ x, (ρ α x * u x) * Δv x ∂μ =
      (∑ α ∈ S, - ∫ x, ρ α x * gradPair u v x ∂μ) -
      (∑ α ∈ S, ∫ x, u x * gradPair (ρ α) v x ∂μ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hpiece
  rw [hsum1]
  have hterm1 : ∑ α ∈ S, - ∫ x, ρ α x * gradPair u v x ∂μ = - ∫ x, gradPair u v x ∂μ := by
    rw [Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum]
    · congr 1; congr 1; ext x
      rw [← Finset.sum_mul, hρ_sum_one x, one_mul]
    · intro α _
      exact ((ρ α).contMDiff.continuous.mul hguv_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hterm2 : ∑ α ∈ S, ∫ x, u x * gradPair (ρ α) v x ∂μ = 0 := by
    rw [← MeasureTheory.integral_finsetSum]
    · have hzero : (fun x : M => ∑ α ∈ S, u x * gradPair (ρ α) v x) = 0 := by
        ext x
        let ψx := chartAt (Coordinates d) x
        have hψx : ψx ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
          IsManifold.chart_mem_maximalAtlas x
        have hsum_fd : ∑ α ∈ S, fderiv ℝ ((ρ α : M → ℝ) ∘ ψx.symm) (ψx x) = 0 := by
          rw [← fderiv_fun_sum fun α _ =>
            (contDiffAt_comp_chart_symm hψx (ρ α).contMDiff
              (ψx.map_source (mem_chart_source _ x))).differentiableAt (by simp)]
          have hconst : (fun w => ∑ α ∈ S, ((ρ α : M → ℝ) ∘ ψx.symm) w) = fun _ => (1 : ℝ) := by
            ext w; exact hρ_sum_one (ψx.symm w)
          rw [hconst, fderiv_const_apply]
        have hsum_eval : ∀ i : Fin d,
            ∑ α ∈ S, fderiv ℝ ((ρ α : M → ℝ) ∘ ψx.symm) (ψx x) (coordinateVector i) = 0 := by
          intro i
          have hmap := map_sum (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i))
            (fun α => fderiv ℝ ((ρ α : M → ℝ) ∘ ψx.symm) (ψx x)) S
          have hval : (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i))
              (∑ α ∈ S, fderiv ℝ ((ρ α : M → ℝ) ∘ ψx.symm) (ψx x)) = 0 := by
            rw [hsum_fd, map_zero]
          simpa using hmap.symm.trans hval
        simp only [Pi.zero_apply, ← Finset.mul_sum, gradPair]
        have hinner0 : ∑ α ∈ S, ∑ i : Fin d, ∑ j : Fin d,
            ((metricMatrix (embed ∘ ψx.symm) (ψx x))⁻¹) i j *
              fderiv ℝ ((ρ α : M → ℝ) ∘ ψx.symm) (ψx x) (coordinateVector i) *
              fderiv ℝ (v ∘ ψx.symm) (ψx x) (coordinateVector j) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hfac : ∑ α ∈ S,
              ((metricMatrix (embed ∘ ψx.symm) (ψx x))⁻¹) i j *
                fderiv ℝ ((ρ α : M → ℝ) ∘ ψx.symm) (ψx x) (coordinateVector i) *
                fderiv ℝ (v ∘ ψx.symm) (ψx x) (coordinateVector j) =
              ((metricMatrix (embed ∘ ψx.symm) (ψx x))⁻¹) i j *
                fderiv ℝ (v ∘ ψx.symm) (ψx x) (coordinateVector j) *
                ∑ α ∈ S, fderiv ℝ ((ρ α : M → ℝ) ∘ ψx.symm) (ψx x) (coordinateVector i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
          rw [hfac, hsum_eval i, mul_zero]
        rw [hinner0, mul_zero]
      simp [hzero]
    · intro α _
      exact (hu.continuous.mul (global_grad_inner_continuous hemb (ρ α).contMDiff hv)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hterm1, hterm2, sub_zero]

-- 3.10: Divergence Theorem: ∫_M Δ_M f dμ = 0
lemma integral_laplaceBeltrami_eq_zero {d e : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {μ : Measure M} [IsFiniteMeasure μ] (hvol : IsInducedVolume (d := d) embed μ)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ f) :
    ∫ x, laplaceBeltrami (embed ∘ (chartAt (Coordinates d) x).symm)
        (f ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x) ∂μ = 0 := by
  have hg := greens_first_identity hemb hvol (contMDiff_const (c := (1 : ℝ))) hf
  simp only [one_mul] at hg
  rw [hg]
  have hzero : (fun x : M =>
      ∑ i : Fin d, ∑ j : Fin d,
        ((metricMatrix (embed ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x))⁻¹) i j *
          fderiv ℝ ((fun _ : M => (1 : ℝ)) ∘ (chartAt (Coordinates d) x).symm)
            ((chartAt (Coordinates d) x) x) (coordinateVector i) *
          fderiv ℝ (f ∘ (chartAt (Coordinates d) x).symm)
            ((chartAt (Coordinates d) x) x) (coordinateVector j)) = 0 := by
    ext x
    have hfd : fderiv ℝ ((fun _ : M => (1 : ℝ)) ∘ (chartAt (Coordinates d) x).symm)
        ((chartAt (Coordinates d) x) x) = 0 := by
      show fderiv ℝ (fun _ : Coordinates d => (1 : ℝ)) ((chartAt (Coordinates d) x) x) = 0
      exact fderiv_const_apply 1
    simp [hfd]
  simp [hzero]

-- 3.11: Mean-Zero Theorem for positive-energy Laplace–Beltrami eigenfunctions!
lemma eigenfunction_integral_eq_zero {d e : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {μ : Measure M} [IsFiniteMeasure μ] (hvol : IsInducedVolume (d := d) embed μ)
    {ψ : M → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (heig : IsLaplaceEigenfunction (d := d) embed ψ lam) :
    ∫ x, ψ x ∂μ = 0 := by
  have hdiv := integral_laplaceBeltrami_eq_zero hemb hvol heig.1
  have hfun : (fun x : M =>
      laplaceBeltrami (embed ∘ (chartAt (Coordinates d) x).symm)
        (ψ ∘ (chartAt (Coordinates d) x).symm) ((chartAt (Coordinates d) x) x)) =
      fun x => -lam * ψ x := funext fun x => by simpa [neg_mul] using heig.2 x
  rw [hfun, MeasureTheory.integral_const_mul] at hdiv
  rcases mul_eq_zero.mp hdiv with h1 | h2
  · linarith
  · exact h2

-- ============================================================================
-- Main reduction: H1 -> H2 -> Quantum Unique Ergodicity
-- ============================================================================

theorem main : H1 → H2 → type_of% @OMA.S_wp_quantum_unique_ergodicity_conjecture.main := by
  intro hH1 hH2 d e hd M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hμ_pos hμ_lt
    f energy heig henergy hnorm a ha
  have hμ_fin : IsFiniteMeasure μ := ⟨hμ_lt⟩
  let ν : Measure M := (μ Set.univ)⁻¹ • μ
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ_pos.ne' hμ_lt.ne
  -- Every quantum limit probability measure agrees with ν on the continuous observable a
  have hlimit_eq : ∀ (m : Measure M), IsProbabilityMeasure m →
      ∀ (φ : ℕ → ℕ), StrictMono φ →
        (∀ b : M → ℝ, Continuous b →
          Tendsto (fun k => ∫ x, b x * (f (φ k) x) ^ 2 ∂ν) atTop (nhds (∫ x, b x ∂m))) →
        ∫ x, a x ∂m = ∫ x, a x ∂ν := by
    intro m hm φ hφ_mono hφ_lim
    by_contra hne
    set ε : ℝ := |∫ x, a x ∂m - ∫ x, a x ∂ν|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    -- Approximate continuous observable a uniformly by a smooth function g (Pillar 1)
    obtain ⟨g, hg_sm, hag⟩ := smooth_approx_continuous hemb ha (by positivity : 0 < ε / 6)
    -- Approximate smooth function g uniformly by a finite eigenfunction expansion (H1)
    obtain ⟨N, c₀, c, ψ, lam, hlam_pos, hψ_eig, hgp⟩ :=
      hH1 d e M embed hemb g hg_sm (ε / 6) (by positivity)
    let p : M → ℝ := fun x => c₀ + ∑ j : Fin N, c j * ψ j x
    have hp_cont : Continuous p :=
      continuous_const.add (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hψ_eig j).1.continuous)
    have hap : ∀ x : M, |a x - p x| ≤ ε / 3 := by
      intro x
      have h1 := hag x
      have h2 := hgp x
      have htri : |a x - p x| ≤ |a x - g x| + |g x - p x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (a x - g x) (g x - p x)
      linarith
    -- Integral of p against the quantum limit m equals c₀ (by H2)
    have hint_p_m : ∫ x, p x ∂m = c₀ := by
      have hsum_int : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun x => c j * ψ j x) m := fun j _ =>
        (continuous_const.mul (hψ_eig j).1.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsum_all : Integrable (fun x => ∑ j : Fin N, c j * ψ j x) m :=
        integrable_finsetSum _ hsum_int
      have hconst_int : Integrable (fun _ : M => c₀) m := integrable_const c₀
      change ∫ x, (c₀ + ∑ j : Fin N, c j * ψ j x) ∂m = c₀
      rw [MeasureTheory.integral_add hconst_int hsum_all, MeasureTheory.integral_const,
        MeasureTheory.integral_finsetSum _ hsum_int]
      have hprob_real : m.real Set.univ = 1 := by
        simp [Measure.real, measure_univ]
      rw [hprob_real, one_smul]
      have hzero_sum : ∑ j : Fin N, ∫ x, c j * ψ j x ∂m = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [MeasureTheory.integral_const_mul]
        have hψ0 : ∫ x, ψ j x ∂m = 0 :=
          hH2 d e hd M embed hemb hneg μ hvol hμ_pos hμ_lt f energy heig henergy hnorm
            m hm φ hφ_mono hφ_lim (ψ j) (lam j) (hlam_pos j) (hψ_eig j)
        rw [hψ0, mul_zero]
      rw [hzero_sum, add_zero]
    -- Integral of p against normalized volume ν equals c₀ (by Pillar 3: Mean-Zero Theorem)
    have hint_p_ν : ∫ x, p x ∂ν = c₀ := by
      have hsum_int : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun x => c j * ψ j x) ν := fun j _ =>
        (continuous_const.mul (hψ_eig j).1.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsum_all : Integrable (fun x => ∑ j : Fin N, c j * ψ j x) ν :=
        integrable_finsetSum _ hsum_int
      have hconst_int : Integrable (fun _ : M => c₀) ν := integrable_const c₀
      change ∫ x, (c₀ + ∑ j : Fin N, c j * ψ j x) ∂ν = c₀
      rw [MeasureTheory.integral_add hconst_int hsum_all, MeasureTheory.integral_const,
        MeasureTheory.integral_finsetSum _ hsum_int]
      have hprob_real : ν.real Set.univ = 1 := by
        simp [Measure.real, measure_univ]
      rw [hprob_real, one_smul]
      have hzero_sum : ∑ j : Fin N, ∫ x, c j * ψ j x ∂ν = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [MeasureTheory.integral_const_mul]
        have hψμ : ∫ x, ψ j x ∂μ = 0 :=
          eigenfunction_integral_eq_zero hemb hvol (hlam_pos j) (hψ_eig j)
        have hψν : ∫ x, ψ j x ∂ν = 0 := by
          simp only [ν, MeasureTheory.integral_smul_measure, hψμ, smul_zero]
        rw [hψν, mul_zero]
      rw [hzero_sum, add_zero]
    -- Bound |∫ a dm - c₀| ≤ ε / 3 and |∫ a dν - c₀| ≤ ε / 3
    have hbm : |∫ x, a x ∂m - c₀| ≤ ε / 3 := by
      rw [← hint_p_m, ← MeasureTheory.integral_sub
        (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have h1 : |∫ x, (a x - p x) ∂m| ≤ ∫ x, |a x - p x| ∂m := by
        simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (fun x => a x - p x)
      have h2 : ∫ x, |a x - p x| ∂m ≤ ∫ _ : M, (ε / 3) ∂m :=
        MeasureTheory.integral_mono
          ((ha.sub hp_cont).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const (ε / 3)) hap
      have h3 : ∫ _ : M, (ε / 3) ∂m = ε / 3 := by
        rw [MeasureTheory.integral_const]
        simp [Measure.real, measure_univ]
      linarith
    have hbν : |∫ x, a x ∂ν - c₀| ≤ ε / 3 := by
      rw [← hint_p_ν, ← MeasureTheory.integral_sub
        (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have h1 : |∫ x, (a x - p x) ∂ν| ≤ ∫ x, |a x - p x| ∂ν := by
        simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (fun x => a x - p x)
      have h2 : ∫ x, |a x - p x| ∂ν ≤ ∫ _ : M, (ε / 3) ∂ν :=
        MeasureTheory.integral_mono
          ((ha.sub hp_cont).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const (ε / 3)) hap
      have h3 : ∫ _ : M, (ε / 3) ∂ν = ε / 3 := by
        rw [MeasureTheory.integral_const]
        simp [Measure.real, measure_univ]
      linarith
    have htri : |∫ x, a x ∂m - ∫ x, a x ∂ν| ≤ |∫ x, a x ∂m - c₀| + |c₀ - ∫ x, a x ∂ν| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (∫ x, a x ∂m - c₀) (c₀ - ∫ x, a x ∂ν)
    rw [abs_sub_comm c₀ (∫ x, a x ∂ν)] at htri
    linarith
  -- Deduce full convergence from uniqueness of quantum limits via Prokhorov compactness (Pillar 2)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ε ≤ dist (∫ x, a x * (f n x) ^ 2 ∂ν) (∫ x, a x ∂ν) := hbad
  let τ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    (fun _ prev => Classical.choose (hstep (prev + 1)))
  have hτ_mono : StrictMono τ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hge := (Classical.choose_spec (hstep (τ k + 1))).1
    exact Nat.lt_of_succ_le hge
  have hτ_far : ∀ k : ℕ, ε ≤ dist (∫ x, a x * (f (τ k) x) ^ 2 ∂ν) (∫ x, a x ∂ν) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ k => exact (Classical.choose_spec (hstep (τ k + 1))).2
  obtain ⟨m, hm, σ, hσ_mono, hσ_lim⟩ :=
    prokhorov_subsequence (f := fun k => f (τ k))
      (fun k => (heig (τ k)).1.continuous)
      (fun k => hnorm (τ k))
  have hm_eq : ∫ x, a x ∂m = ∫ x, a x ∂ν :=
    hlimit_eq m hm (τ ∘ σ) (hτ_mono.comp hσ_mono) hσ_lim
  have hlim_a : Tendsto (fun k => ∫ x, a x * (f (τ (σ k)) x) ^ 2 ∂ν)
      atTop (nhds (∫ x, a x ∂ν)) := by
    rw [← hm_eq]
    exact hσ_lim a ha
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim_a) ε hε
  have hlt := hK K le_rfl
  have hge := hτ_far (σ K)
  linarith

end

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R3
