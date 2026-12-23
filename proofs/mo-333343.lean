import OMAStatements.S_mo_333343
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Compactness.SigmaCompact

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology Matrix

noncomputable section

namespace MO333343

universe u

abbrev E := OMA.S_mo_333343.E
abbrev Q := OMA.S_mo_333343.Q
abbrev surfaceModel := OMA.S_mo_333343.surfaceModel
abbrev lineModel := OMA.S_mo_333343.lineModel
abbrev productModel := OMA.S_mo_333343.productModel

/-! ### Section 1: Bilinear forms, product metrics, conformal metrics, and pullback metrics -/

/-- Any continuous positive-definite bilinear form on a finite-dimensional real normed space
has von Neumann bounded unit sublevel set. -/
lemma isVonNBounded_of_posDef {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : V | B v v < 1} := by
  rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall 0]
  by_cases hsub : Subsingleton V
  · refine ⟨1, fun v _ => ?_⟩
    rw [Metric.mem_closedBall, Subsingleton.elim v 0, dist_self]
    exact zero_le_one
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hS_ne : (Metric.sphere (0 : V) 1).Nonempty :=
      ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
    have hS_comp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    have hB_cont : Continuous (fun v : V => B v v) :=
      B.continuous₂.comp (continuous_id.prodMk continuous_id)
    obtain ⟨u, hu_mem, hu_min⟩ := hS_comp.exists_isMinOn hS_ne hB_cont.continuousOn
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hu_mem
      exact zero_ne_one hu_mem
    have hm_pos : 0 < B u u := hpos u hu_ne
    refine ⟨Real.sqrt (B u u)⁻¹, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; exact Real.sqrt_nonneg _
    · have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hvn_pos)]
      have hmin : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hu_min hunit
      have hscale : B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * B v v := by
        simp [map_smul, smul_eq_mul]; ring
      rw [hscale] at hmin
      have hB_lt : B v v < 1 := hv
      have hsq : ‖v‖ ^ 2 ≤ (B u u)⁻¹ := by
        have h1 : B u u * ‖v‖ ^ 2 ≤ B v v := by
          have h2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
          have hcancel : ‖v‖⁻¹ ^ 2 * B v v * ‖v‖ ^ 2 = B v v := by
            field_simp [ne_of_gt hvn_pos]
          linarith
        have h2 : B u u * ‖v‖ ^ 2 ≤ 1 := le_trans h1 (le_of_lt hB_lt)
        have h3 : ‖v‖ ^ 2 ≤ 1 / B u u := (le_div_iff₀' hm_pos).mpr h2
        rwa [one_div] at h3
      calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        _ ≤ Real.sqrt (B u u)⁻¹ := Real.sqrt_le_sqrt hsq

/-- Pullback of a continuous bilinear form along a continuous linear map. -/
def pullbackBilin {V F : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : V →L[ℝ] F) : V →L[ℝ] V →L[ℝ] ℝ :=
  (L.precomp ℝ).comp (B.comp L)

@[simp]
lemma pullbackBilin_apply {V F : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : V →L[ℝ] F) (a b : V) :
    pullbackBilin B L a b = B (L a) (L b) := rfl

lemma contDiff_pullbackBilin {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContDiff ℝ ∞ (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (V →L[ℝ] F) => pullbackBilin p.1 p.2) := by
  have heq : (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (V →L[ℝ] F) => pullbackBilin p.1 p.2) =
      (fun p => ((ContinuousLinearMap.compL ℝ V F ℝ).flip p.2).comp (p.1.comp p.2)) := by
    funext p; apply ContinuousLinearMap.ext; intro a; apply ContinuousLinearMap.ext; intro b; rfl
  rw [heq]
  have hflip : ContDiff ℝ ∞ ⇑((ContinuousLinearMap.compL ℝ V F ℝ).flip) :=
    ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ ∞ (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (V →L[ℝ] F) => p.1.comp p.2) :=
    contDiff_fst.clm_comp contDiff_snd
  exact (hflip.comp contDiff_snd).clm_comp h1

/-- Positive-definite bilinear forms on any finite-dimensional tangent space are von Neumann
bounded on `{v | B v v < 1}`. -/
lemma isVonNBounded_tangent_of_posDef {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [FiniteDimensional ℝ EN] {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (x : N) (B : TangentSpace IN x →L[ℝ] TangentSpace IN x →L[ℝ] ℝ)
    (hpos : ∀ v : TangentSpace IN x, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace IN x | B v v < 1} := by
  let e : TangentSpace IN x ≃L[ℝ] EN :=
    (trivializationAt EN (TangentSpace IN) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt EN (TangentSpace IN) x)
  let B' : EN →L[ℝ] EN →L[ℝ] ℝ := pullbackBilin B (e.symm : EN →L[ℝ] TangentSpace IN x)
  have hpos' : ∀ u : EN, u ≠ 0 → 0 < B' u u := fun u hu => by
    rw [pullbackBilin_apply]
    refine hpos (e.symm u) ?_
    intro h0
    apply hu
    have := congr_arg e h0
    simpa using this
  have hbd : Bornology.IsVonNBounded ℝ {u : EN | B' u u < 1} :=
    isVonNBounded_of_posDef B' hpos'
  have himg : (e.symm : EN →L[ℝ] TangentSpace IN x) '' {u : EN | B' u u < 1} =
      {v : TangentSpace IN x | B v v < 1} := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hv
      refine ⟨e v, ?_, by simp⟩
      change B (e.symm (e v)) (e.symm (e v)) < 1
      simpa using hv
  rw [← himg]
  exact hbd.image (e.symm : EN →L[ℝ] TangentSpace IN x)

/-- Explicit formula for the trivialization of a bilinear form on `TangentSpace` at `x₀`,
expressed purely via `Trivialization.symmL` without unfolding `TangentSpace`. -/
lemma tangent_bilin_triv_apply {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (x₀ x : N) (hx : x ∈ (chartAt HN x₀).source)
    (B : TangentSpace IN x →L[ℝ] TangentSpace IN x →L[ℝ] ℝ) (u v : EN) :
    (trivializationAt (EN →L[ℝ] EN →L[ℝ] ℝ)
      (fun y => TangentSpace IN y →L[ℝ] TangentSpace IN y →L[ℝ] ℝ) x₀ ⟨x, B⟩).2 u v =
      B ((trivializationAt EN (TangentSpace IN) x₀).symmL ℝ x u)
        ((trivializationAt EN (TangentSpace IN) x₀).symmL ℝ x v) := by
  have hx_hom : x ∈ (trivializationAt (EN →L[ℝ] ℝ)
      (fun y => TangentSpace IN y →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, mem_univ x⟩
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [(trivializationAt (EN →L[ℝ] ℝ) (fun y => TangentSpace IN y →L[ℝ] ℝ)
    x₀).continuousLinearMapAt_apply_of_mem (R := ℝ) hx_hom, hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [(trivializationAt ℝ (fun _ : N => ℝ) x₀).continuousLinearMapAt_apply_of_mem (R := ℝ) (mem_univ x)]
  rfl

/-- Explicit smoothness criterion for sections of the bilinear form bundle on `TangentSpace`. -/
lemma contMDiffAt_bilin_section {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (B : ∀ x : N, TangentSpace IN x →L[ℝ] TangentSpace IN x →L[ℝ] ℝ) (x₀ : N) :
    ContMDiffAt IN (IN.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) ∞
      (fun x : N => TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ) x (B x)) x₀ ↔
    ContMDiffAt IN 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ) ∞
      (fun x : N => (trivializationAt (EN →L[ℝ] EN →L[ℝ] ℝ)
        (fun y => TangentSpace IN y →L[ℝ] TangentSpace IN y →L[ℝ] ℝ) x₀ ⟨x, B x⟩).2) x₀ :=
  contMDiffAt_section (IB := IN) (F := EN →L[ℝ] EN →L[ℝ] ℝ)
    (E := fun y => TangentSpace IN y →L[ℝ] TangentSpace IN y →L[ℝ] ℝ) x₀

/-- Conformal rescaling `ψ • g` of a `SurfaceMetric` by a smooth strictly positive function `ψ`. -/
def conformalSurfaceMetric {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (g : OMA.S_mo_333343.SurfaceMetric (M := M)) (ψ : M → ℝ)
    (hψ_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ ψ) (hψ_pos : ∀ x, 0 < ψ x) :
    OMA.S_mo_333343.SurfaceMetric (M := M) where
  inner x := ψ x • g.inner x
  symm x a b := by simp [g.symm]
  pos x v hv := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (hψ_pos x) (g.pos x v hv)
  isVonNBounded x := isVonNBounded_tangent_of_posDef x (ψ x • g.inner x) (fun v hv => by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (hψ_pos x) (g.pos x v hv))
  contMDiff := by
    intro x₀
    rw [contMDiffAt_bilin_section]
    have hg_triv := (contMDiffAt_bilin_section g.inner x₀).mp (g.contMDiff x₀)
    have hsm : ContMDiffAt surfaceModel 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun x : M => ψ x • (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
          x₀ ⟨x, g.inner x⟩).2) x₀ :=
      (hψ_sm x₀).smul hg_triv
    refine hsm.congr_of_eventuallyEq ?_
    have hsrc : (chartAt (EuclideanHalfSpace 2) x₀).source ∈ 𝓝 x₀ :=
      (chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds (mem_chart_source _ _)
    filter_upwards [hsrc] with x hx
    apply ContinuousLinearMap.ext; intro u
    apply ContinuousLinearMap.ext; intro v
    rw [tangent_bilin_triv_apply x₀ x hx (ψ x • g.inner x) u v]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [tangent_bilin_triv_apply x₀ x hx (g.inner x) u v]

/-- Canonical identification `TangentSpace lineModel t →L[ℝ] ℝ`. -/
def lineForm (t : ℝ) : TangentSpace lineModel t →L[ℝ] ℝ :=
  (trivializationAt ℝ (TangentSpace lineModel) t).continuousLinearMapAt ℝ t

lemma lineForm_apply (t : ℝ) (v : ℝ) : lineForm t v = v := by
  change ((trivializationAt ℝ (TangentSpace lineModel) t).continuousLinearMapAt ℝ t) v = v
  rw [TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- Canonical bilinear form `dt^2` on `TangentSpace lineModel t`. -/
def lineBilin (t : ℝ) : TangentSpace lineModel t →L[ℝ] TangentSpace lineModel t →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (lineForm t) (lineForm t)

@[simp]
lemma lineBilin_apply (t : ℝ) (a b : TangentSpace lineModel t) :
    lineBilin t a b = lineForm t a * lineForm t b := by
  simp [lineBilin, smul_eq_mul]

/-- Product bilinear form on `TangentSpace productModel p`, defined via `mfderiv Prod.fst` and
`mfderiv Prod.snd` for full transparency cleanliness. -/
def productBilin {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M] (g : OMA.S_mo_333343.SurfaceMetric (M := M)) (p : M × ℝ) :
    TangentSpace productModel p →L[ℝ] TangentSpace productModel p →L[ℝ] ℝ :=
  pullbackBilin (g.inner p.1) (mfderiv productModel surfaceModel Prod.fst p) +
    pullbackBilin (lineBilin p.2) (mfderiv productModel lineModel Prod.snd p)

@[simp]
lemma productBilin_apply_tangent {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (g : OMA.S_mo_333343.SurfaceMetric (M := M)) (p : M × ℝ)
    (a b : TangentSpace productModel p) :
    productBilin g p a b =
      g.inner p.1 (mfderiv productModel surfaceModel Prod.fst p a)
        (mfderiv productModel surfaceModel Prod.fst p b) +
      lineForm p.2 (mfderiv productModel lineModel Prod.snd p a) *
        lineForm p.2 (mfderiv productModel lineModel Prod.snd p b) := by
  simp only [productBilin, FunLike.coe_add, Pi.add_apply,
    pullbackBilin_apply, lineBilin_apply]

lemma productBilin_apply_Q {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (g : OMA.S_mo_333343.SurfaceMetric (M := M)) (p : M × ℝ) (a b : Q) :
    productBilin g p a b = g.inner p.1 a.1 b.1 + a.2 * b.2 := by
  have h := productBilin_apply_tangent g p a b
  have h1 : ∀ c : Q, mfderiv productModel surfaceModel Prod.fst p c = c.1 := fun c => by
    rw [mfderiv_fst]; rfl
  have h2 : ∀ c : Q, lineForm p.2 (mfderiv productModel lineModel Prod.snd p c) = c.2 := fun c => by
    rw [mfderiv_snd]; exact lineForm_apply p.2 c.2
  simpa only [h1, h2] using h

set_option maxHeartbeats 400000 in
/-- Pullback of a bilinear form on a manifold `N` along a smooth map `f : M → N` is smooth in
the base point. -/
lemma contMDiffAt_pullbackBilin_section
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (B : ∀ y : N, TangentSpace IN y →L[ℝ] TangentSpace IN y →L[ℝ] ℝ)
    (hB : ContMDiff IN (IN.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ) y (B y)))
    (f : M → N) (hf : ContMDiff IM IN ∞ f) (x₀ : M) :
    ContMDiffAt IM 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ) ∞
      (fun x : M => (trivializationAt (EM →L[ℝ] EM →L[ℝ] ℝ)
        (fun y => TangentSpace IM y →L[ℝ] TangentSpace IM y →L[ℝ] ℝ)
        x₀ ⟨x, pullbackBilin (B (f x)) (mfderiv IM IN f x)⟩).2) x₀ := by
  have hB_triv : ContMDiffAt IN 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ) ∞
      (fun y : N => (trivializationAt (EN →L[ℝ] EN →L[ℝ] ℝ)
        (fun z => TangentSpace IN z →L[ℝ] TangentSpace IN z →L[ℝ] ℝ)
        (f x₀) ⟨y, B y⟩).2) (f x₀) :=
    (contMDiffAt_bilin_section B (f x₀)).mp (hB (f x₀))
  have hB_comp : ContMDiffAt IM 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ) ∞
      (fun x : M => (trivializationAt (EN →L[ℝ] EN →L[ℝ] ℝ)
        (fun z => TangentSpace IN z →L[ℝ] TangentSpace IN z →L[ℝ] ℝ)
        (f x₀) ⟨f x, B (f x)⟩).2) x₀ :=
    hB_triv.comp x₀ (hf x₀)
  have hD_sm : ContMDiffAt IM 𝓘(ℝ, EM →L[ℝ] EN) ∞
      (inTangentCoordinates IM IN id f (mfderiv IM IN f) x₀) x₀ :=
    (hf x₀).mfderiv_const (m := ∞) (by simp)
  have hpb : ContMDiffAt IM 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ) ∞
      (fun x : M =>
        pullbackBilin
          (trivializationAt (EN →L[ℝ] EN →L[ℝ] ℝ)
            (fun z => TangentSpace IN z →L[ℝ] TangentSpace IN z →L[ℝ] ℝ)
            (f x₀) ⟨f x, B (f x)⟩).2
          (inTangentCoordinates IM IN id f (mfderiv IM IN f) x₀ x)) x₀ :=
    (contDiff_pullbackBilin.contDiffAt.contMDiffAt).comp x₀ (hB_comp.prodMk_space hD_sm)
  refine hpb.congr_of_eventuallyEq ?_
  have hsrc1 : (chartAt HM x₀).source ∈ 𝓝 x₀ :=
    (chartAt HM x₀).open_source.mem_nhds (mem_chart_source _ _)
  have hsrc2 : f ⁻¹' (chartAt HN (f x₀)).source ∈ 𝓝 x₀ :=
    (hf.continuous.continuousAt).preimage_mem_nhds
      ((chartAt HN (f x₀)).open_source.mem_nhds (mem_chart_source _ _))
  filter_upwards [hsrc1, hsrc2] with x hx1 hx2
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  rw [tangent_bilin_triv_apply x₀ x hx1 _ u v, pullbackBilin_apply, pullbackBilin_apply,
    tangent_bilin_triv_apply (f x₀) (f x) hx2 (B (f x))]
  have hcancel : ∀ w : EM,
      (trivializationAt EN (TangentSpace IN) (f x₀)).symmL ℝ (f x)
        (inTangentCoordinates IM IN id f (mfderiv IM IN f) x₀ x w) =
      mfderiv IM IN f x ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ x w) := by
    intro w
    dsimp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
    simp only [ContinuousLinearMap.comp_apply]
    exact (trivializationAt EN (TangentSpace IN) (f x₀)).symmL_continuousLinearMapAt hx2 _
  rw [hcancel u, hcancel v]

lemma productBilin_pos {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M] (g : OMA.S_mo_333343.SurfaceMetric (M := M)) (p : M × ℝ)
    (v : TangentSpace productModel p) (hv : v ≠ 0) :
    0 < productBilin g p v v := by
  rw [productBilin_apply_tangent]
  by_cases h1 : mfderiv productModel surfaceModel Prod.fst p v = 0
  · have h2 : lineForm p.2 (mfderiv productModel lineModel Prod.snd p v) ≠ 0 := by
      intro h2
      apply hv
      have h1' : (v : Q).1 = 0 := by
        have := h1
        rw [mfderiv_fst] at this
        exact this
      have h2' : (v : Q).2 = 0 := by
        have := h2
        rw [mfderiv_snd] at this
        change lineForm p.2 (v : Q).2 = 0 at this
        rwa [lineForm_apply] at this
      exact Prod.ext h1' h2'
    rw [h1, map_zero]
    simp only [zero_add]
    exact mul_self_pos.mpr h2
  · linarith [g.pos p.1 _ h1,
      mul_self_nonneg (lineForm p.2 (mfderiv productModel lineModel Prod.snd p v))]

/-- The exact product Riemannian metric `g + dt^2` on `M × ℝ`. -/
def productMetric {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M] (g : OMA.S_mo_333343.SurfaceMetric (M := M)) :
    OMA.S_mo_333343.ProductMetric (M := M) where
  inner := productBilin g
  symm p a b := by
    rw [productBilin_apply_tangent, productBilin_apply_tangent, g.symm, mul_comm]
  pos := productBilin_pos g
  isVonNBounded p := isVonNBounded_tangent_of_posDef p (productBilin g p) (productBilin_pos g p)
  contMDiff := by
    intro p₀
    rw [contMDiffAt_bilin_section]
    have h1 := contMDiffAt_pullbackBilin_section (IM := productModel) (IN := surfaceModel)
      g.inner g.contMDiff Prod.fst contMDiff_fst p₀
    have hB2 : ContMDiff lineModel (lineModel.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) ∞
        (fun t : ℝ => TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) t (lineBilin t)) := by
      intro t₀
      rw [contMDiffAt_bilin_section]
      refine (contMDiffAt_const (c := ContinuousLinearMap.smulRight
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ))).congr_of_eventuallyEq ?_
      filter_upwards with t
      apply ContinuousLinearMap.ext; intro u
      apply ContinuousLinearMap.ext; intro v
      rw [tangent_bilin_triv_apply t₀ t (mem_univ t) (lineBilin t) u v, lineBilin_apply]
      have hlin : ∀ w : ℝ, lineForm t
          ((trivializationAt ℝ (TangentSpace lineModel) t₀).symmL ℝ t w) = w := fun w => by
        dsimp only [lineForm]
        rw [TangentBundle.symmL_model_space, TangentBundle.continuousLinearMapAt_model_space]
        rfl
      rw [hlin u, hlin v]
      simp [smul_eq_mul]
    have h2 := contMDiffAt_pullbackBilin_section (IM := productModel) (IN := lineModel)
      lineBilin hB2 Prod.snd contMDiff_snd p₀
    refine (h1.add h2).congr_of_eventuallyEq ?_
    have hsrc : (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) p₀).source ∈ 𝓝 p₀ :=
      (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) p₀).open_source.mem_nhds (mem_chart_source _ _)
    filter_upwards [hsrc] with p hp
    apply ContinuousLinearMap.ext; intro u
    apply ContinuousLinearMap.ext; intro v
    rw [tangent_bilin_triv_apply p₀ p hp (productBilin g p) u v]
    simp only [Pi.add_apply, FunLike.coe_add]
    rw [tangent_bilin_triv_apply p₀ p hp _ u v, tangent_bilin_triv_apply p₀ p hp _ u v]
    simp only [productBilin, FunLike.coe_add, Pi.add_apply, pullbackBilin_apply]

/-- Pullback of a product metric `G` on `M × ℝ` along a smooth immersion `Ψ : M × ℝ → M × ℝ`. -/
def pullbackProductMetric {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M] (G : OMA.S_mo_333343.ProductMetric (M := M))
    (Ψ : M × ℝ → M × ℝ) (hΨ_sm : ContMDiff productModel productModel ∞ Ψ)
    (hΨ_inj : ∀ p : M × ℝ, Function.Injective (mfderiv productModel productModel Ψ p)) :
    OMA.S_mo_333343.ProductMetric (M := M) where
  inner p := pullbackBilin (G.inner (Ψ p)) (mfderiv productModel productModel Ψ p)
  symm p a b := by
    rw [pullbackBilin_apply, pullbackBilin_apply, G.symm]
  pos p v hv := by
    rw [pullbackBilin_apply]
    refine G.pos (Ψ p) _ ?_
    intro h0
    apply hv
    apply hΨ_inj p
    rw [h0, map_zero]
  isVonNBounded p := isVonNBounded_tangent_of_posDef p
    (pullbackBilin (G.inner (Ψ p)) (mfderiv productModel productModel Ψ p)) (fun v hv => by
    rw [pullbackBilin_apply]
    refine G.pos (Ψ p) _ ?_
    intro h0
    apply hv
    apply hΨ_inj p
    rw [h0, map_zero])
  contMDiff := fun p₀ => (contMDiffAt_bilin_section _ p₀).mpr
    (contMDiffAt_pullbackBilin_section G.inner G.contMDiff Ψ hΨ_sm p₀)

/-! ### Section 1b: Boundary angles and total geodesy of slices -/

/-- Derivative of a real-valued function on `M` as a genuine `ℝ`-valued continuous linear map. -/
def dr {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M] (r : M → ℝ) (x : M) :
    TangentSpace surfaceModel x →L[ℝ] ℝ :=
  (lineForm (r x)).comp (mfderiv surfaceModel 𝓘(ℝ, ℝ) r x)

lemma fderiv_real_apply {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) (v : ℝ) :
    fderiv ℝ f t v = deriv f t * v := by
  rw [hf.hasDerivAt.hasFDerivAt.fderiv]
  simp [smul_eq_mul, mul_comm]

lemma range_productModel_eq :
    Set.range productModel = Set.range surfaceModel ×ˢ (Set.univ : Set ℝ) := by
  ext ⟨u, t⟩
  exact ⟨fun ⟨⟨y, _⟩, h⟩ => ⟨⟨y, congr_arg Prod.fst h⟩, trivial⟩,
    fun ⟨⟨y, h⟩, _⟩ => ⟨(y, t), Prod.ext h rfl⟩⟩

/-- Decomposition of a vector in `E = EuclideanSpace ℝ (Fin 2)` along the standard basis. -/
lemma E_eq_basis_sum (v : E) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- For any `SurfaceMetric g`, the exact product metric `productMetric g` meets the boundary
orthogonally (`θ = π / 2`). -/
lemma hasConstantBoundaryAngle_product {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (g : OMA.S_mo_333343.SurfaceMetric (M := M)) :
    OMA.S_mo_333343.HasConstantBoundaryAngle (productMetric g) (Real.pi / 2) := by
  intro x _ t
  let p : M × ℝ := (x, t)
  have hchartD : mfderiv surfaceModel (modelWithCornersSelf ℝ E)
      (extChartAt surfaceModel x) x = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := surfaceModel)
  let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let e0T : TangentSpace surfaceModel x := e0
  let e1T : TangentSpace surfaceModel x := e1
  have he1_ne : e1T ≠ 0 := by
    intro h0
    have h0' : e1 = 0 := h0
    have := congr_fun (congr_arg WithLp.ofLp h0') 1
    simp [e1] at this
  have h11_pos : 0 < g.inner x e1T e1T := g.pos x e1T he1_ne
  let k : ℝ := g.inner x e0T e1T / g.inner x e1T e1T
  let w : E := -(e0 - k • e1)
  let wT : TangentSpace surfaceModel x := -(e0T - k • e1T)
  have hw_eq : (wT : E) = w := rfl
  have hw0 : w 0 = -1 := by simp [w, e0, e1]
  have hw_ne : wT ≠ 0 := by
    intro h0
    have h0' : w = 0 := h0
    have : w 0 = 0 := by rw [h0']; rfl
    linarith
  have hww_pos : 0 < g.inner x wT wT := g.pos x wT hw_ne
  let c : ℝ := Real.sqrt (g.inner x wT wT)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hww_pos
  have hc_sq : c ^ 2 = g.inner x wT wT := Real.sq_sqrt (le_of_lt hww_pos)
  let b1 : E := c⁻¹ • w
  let b1T : TangentSpace surfaceModel x := c⁻¹ • wT
  have hb1_eq : (b1T : E) = b1 := rfl
  let N : TangentSpace productModel p := ((0 : E), (1 : ℝ))
  let B : TangentSpace productModel p := (b1, (0 : ℝ))
  refine ⟨N, B, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change productBilin g p ((0 : E), (1 : ℝ)) ((0 : E), (1 : ℝ)) = 1
    rw [productBilin_apply_Q]
    change g.inner x (0 : TangentSpace surfaceModel x) (0 : TangentSpace surfaceModel x) + 1 * 1 = 1
    rw [map_zero]; simp
  · intro a ha
    change productBilin g p ((0 : E), (1 : ℝ)) a = 0
    rw [productBilin_apply_Q, ha]
    let a1 : TangentSpace surfaceModel x := a.1
    change g.inner x (0 : TangentSpace surfaceModel x) a1 + 1 * 0 = 0
    rw [map_zero, zero_apply]; ring
  · rw [hchartD]
    change b1 0 < 0
    have hb10 : b1 0 = c⁻¹ * (-1) := by simp [b1, hw0]
    rw [hb10]
    have : 0 < c⁻¹ := inv_pos.mpr hc_pos
    linarith
  · change productBilin g p (b1, (0 : ℝ)) (b1, (0 : ℝ)) = 1
    rw [productBilin_apply_Q]
    have hscale : g.inner x b1T b1T = (c⁻¹) ^ 2 * g.inner x wT wT := by
      change g.inner x (c⁻¹ • wT) (c⁻¹ • wT) = _
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    change g.inner x b1T b1T + 0 * 0 = 1
    rw [hscale, ← hc_sq]
    field_simp [ne_of_gt hc_pos]
    ring
  · intro a ha
    rw [hchartD] at ha
    have ha0 : a.1 0 = 0 := ha
    change productBilin g p (b1, (0 : ℝ)) a = 0
    rw [productBilin_apply_Q]
    have ha1 : (a.1 : TangentSpace surfaceModel x) = a.1 1 • e1T := by
      change a.1 = a.1 1 • e1
      have hsum := E_eq_basis_sum a.1
      rw [ha0, zero_smul, zero_add] at hsum
      exact hsum
    have hwe1 : g.inner x wT e1T = 0 := by
      change g.inner x (-(e0T - k • e1T)) e1T = 0
      simp only [map_neg, map_sub, map_smul, neg_apply, sub_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, k]
      field_simp [ne_of_gt h11_pos]
      ring
    have hb1a : g.inner x b1T (a.1 : TangentSpace surfaceModel x) = 0 := by
      rw [ha1]
      change g.inner x (c⁻¹ • wT) (a.1 1 • e1T) = 0
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hwe1]
      ring
    change g.inner x b1T (a.1 : TangentSpace surfaceModel x) + 0 * a.2 = 0
    rw [hb1a]; ring
  · change productBilin g p ((0 : E), (1 : ℝ)) (b1, (0 : ℝ)) = Real.cos (Real.pi / 2)
    rw [productBilin_apply_Q, Real.cos_pi_div_two]
    change g.inner x (0 : TangentSpace surfaceModel x) b1T + 1 * 0 = 0
    rw [map_zero, zero_apply]; ring

/-- Constant boundary angle for a pullback metric `Ψ^* (h + dσ^2)` where `Ψ(x, t) = (F(x, q t), σ t)`
preserves `r` up to shift near `∂M` and `h` has unit normal `ν` for `r`. -/
lemma hasConstantBoundaryAngle_pullback {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (h : OMA.S_mo_333343.SurfaceMetric (M := M))
    (F : M × ℝ → M) (q σ : ℝ → ℝ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hΨ_sm : ContMDiff productModel productModel ∞ (fun p : M × ℝ => (F (p.1, q p.2), σ p.2)))
    (hΨ_inj : ∀ p : M × ℝ, Function.Injective
      (mfderiv productModel productModel (fun p : M × ℝ => (F (p.1, q p.2), σ p.2)) p))
    (hσ_sm : ContDiff ℝ ∞ σ) (hσ_pos : ∀ t, 0 < deriv σ t)
    (hq_sm : ContDiff ℝ ∞ q)
    (hslope : ∀ t, Real.sin θ * deriv q t = Real.cos θ * deriv σ t)
    (r : M → ℝ) (hr_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r)
    (hr_bdry : ∀ x ∈ surfaceModel.boundary M,
      ∃ c_x : ℝ, 0 < c_x ∧
        ∀ u : E, dr r x u = c_x * u 0)
    (hF_r : ∀ x ∈ surfaceModel.boundary M, ∀ t : ℝ,
      ∀ᶠ p in 𝓝 (x, t), r (F (p.1, q p.2)) = r p.1 + q p.2)
    (hν : ∀ x ∈ surfaceModel.boundary M, ∀ t : ℝ,
      ∃ ν : TangentSpace surfaceModel (F (x, q t)),
        h.inner (F (x, q t)) ν ν = 1 ∧
        ∀ u : TangentSpace surfaceModel (F (x, q t)),
          h.inner (F (x, q t)) ν u = -(dr r (F (x, q t)) u)) :
    OMA.S_mo_333343.HasConstantBoundaryAngle
      (pullbackProductMetric (productMetric h) (fun p : M × ℝ => (F (p.1, q p.2), σ p.2))
        hΨ_sm hΨ_inj) θ := by
  intro x hx t
  let Ψ : M × ℝ → M × ℝ := fun p => (F (p.1, q p.2), σ p.2)
  let p : M × ℝ := (x, t)
  have hchartD : mfderiv surfaceModel (modelWithCornersSelf ℝ E)
      (extChartAt surfaceModel x) x = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := surfaceModel)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hσ'_pos : 0 < deriv σ t := hσ_pos t
  let DΨ : TangentSpace productModel p →L[ℝ] TangentSpace productModel (Ψ p) :=
    mfderiv productModel productModel Ψ p
  have hDΨ_inj : Function.Injective DΨ := hΨ_inj p
  let e1 : TangentSpace productModel p ≃L[ℝ] Q :=
    (trivializationAt Q (TangentSpace productModel) p).continuousLinearEquivAt ℝ p
      (mem_baseSet_trivializationAt Q (TangentSpace productModel) p)
  let e2 : TangentSpace productModel (Ψ p) ≃L[ℝ] Q :=
    (trivializationAt Q (TangentSpace productModel) (Ψ p)).continuousLinearEquivAt ℝ (Ψ p)
      (mem_baseSet_trivializationAt Q (TangentSpace productModel) (Ψ p))
  have hDΨ_surj : Function.Surjective DΨ := by
    let L : Q →ₗ[ℝ] Q := (e2.toLinearEquiv.toLinearMap.comp DΨ.toLinearMap).comp
      e1.symm.toLinearEquiv.toLinearMap
    have hL_inj : Function.Injective L :=
      e2.injective.comp (hDΨ_inj.comp e1.symm.injective)
    have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
    intro w
    obtain ⟨u, hu⟩ := hL_surj (e2 w)
    refine ⟨e1.symm u, ?_⟩
    apply e2.injective
    exact hu
  have hDΨ_snd : ∀ a : Q,
      lineForm (Ψ p).2 (mfderiv productModel lineModel Prod.snd (Ψ p) (DΨ a)) =
        deriv σ t * a.2 := by
    intro a
    have hcomp : mfderiv productModel lineModel (Prod.snd ∘ Ψ) p =
        (mfderiv productModel lineModel Prod.snd (Ψ p)).comp DΨ :=
      mfderiv_comp p (mdifferentiable_snd (Ψ p))
        (hΨ_sm.mdifferentiable (by simp) p)
    have hcomp2 : mfderiv productModel lineModel (Prod.snd ∘ Ψ) p =
        (mfderiv lineModel lineModel σ p.2).comp (mfderiv productModel lineModel Prod.snd p) :=
      mfderiv_comp p ((hσ_sm.contMDiff).mdifferentiable (by simp) p.2)
        (mdifferentiable_snd p)
    have h1 : mfderiv productModel lineModel Prod.snd (Ψ p) (DΨ a) =
        mfderiv lineModel lineModel σ t (mfderiv productModel lineModel Prod.snd p a) :=
      congr_arg (fun L => L a) (hcomp.symm.trans hcomp2)
    rw [h1]
    have h2 : mfderiv productModel lineModel Prod.snd p a = a.2 := by
      rw [mfderiv_snd]; rfl
    have h3 : mfderiv lineModel lineModel σ t a.2 = deriv σ t * a.2 := by
      have hfd : mfderiv lineModel lineModel σ t = fderiv ℝ σ t := mfderiv_eq_fderiv
      change (mfderiv lineModel lineModel σ t) a.2 = _
      rw [hfd]
      exact fderiv_real_apply (hσ_sm.differentiable (by simp) t) a.2
    rw [h2, h3]
    exact lineForm_apply (Ψ p).2 _
  obtain ⟨c_x, hc_x_pos, hc_x⟩ := hr_bdry x hx
  have hDΨ_r : ∀ a : Q,
      dr r (Ψ p).1 (mfderiv productModel surfaceModel Prod.fst (Ψ p) (DΨ a)) =
        c_x * a.1 0 + deriv q t * a.2 := by
    intro a
    let aT : TangentSpace productModel p := a
    have hcomp1 : mfderiv productModel 𝓘(ℝ, ℝ) (r ∘ Prod.fst ∘ Ψ) p =
        (mfderiv surfaceModel 𝓘(ℝ, ℝ) r (Ψ p).1).comp
          ((mfderiv productModel surfaceModel Prod.fst (Ψ p)).comp DΨ) := by
      have hA := mfderiv_comp p (hr_sm.mdifferentiable (by simp) (Ψ p).1)
        ((contMDiff_fst.comp hΨ_sm).mdifferentiable (by simp) p)
      have hB := mfderiv_comp p (mdifferentiable_fst (Ψ p))
        (hΨ_sm.mdifferentiable (by simp) p)
      exact hA.trans (by rw [hB]; rfl)
    have hmd_lhs : MDifferentiableAt productModel 𝓘(ℝ, ℝ) (r ∘ Prod.fst ∘ Ψ) p :=
      (hr_sm.mdifferentiable (by simp) (Ψ p).1).comp p
        ((mdifferentiable_fst (Ψ p)).comp p (hΨ_sm.mdifferentiable (by simp) p))
    let c := extChartAt productModel p
    let cs := extChartAt surfaceModel x
    let S : Set Q := Set.range productModel
    let SE : Set E := Set.range surfaceModel
    have hlhs_fd : (mfderiv productModel 𝓘(ℝ, ℝ) (r ∘ Prod.fst ∘ Ψ) p aT : ℝ) =
        fderivWithin ℝ ((r ∘ Prod.fst ∘ Ψ) ∘ c.symm) S (c p) a := by
      have hdef : mfderiv productModel 𝓘(ℝ, ℝ) (r ∘ Prod.fst ∘ Ψ) p =
          fderivWithin ℝ ((r ∘ Prod.fst ∘ Ψ) ∘ c.symm) S (c p) := by
        simp only [mfderiv, hmd_lhs, ↓reduceIte]; rfl
      exact congr_arg (fun L => L a) hdef
    have hc_symm_cont : ContinuousWithinAt c.symm S (c p) :=
      ((continuousOn_extChartAt_symm p).continuousWithinAt (mem_extChartAt_target p)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin p)
    have hev_chart : ((r ∘ Prod.fst ∘ Ψ) ∘ c.symm) =ᶠ[𝓝[S] (c p)]
        (fun w : Q => r (cs.symm w.1) + q w.2) := by
      have hnhd : c.symm ⁻¹' {z : M × ℝ | r (F (z.1, q z.2)) = r z.1 + q z.2} ∈ 𝓝[S] (c p) := by
        refine hc_symm_cont.preimage_mem_nhdsWithin ?_
        rw [c.left_inv (mem_extChartAt_source p)]
        exact hF_r x hx t
      filter_upwards [hnhd] with w hw
      exact hw
    have hr_cs_fd : HasFDerivWithinAt (fun u : E => r (cs.symm u))
        (fderivWithin ℝ (r ∘ cs.symm) SE (cs x)) SE (cs x) := by
      have h1 : ContDiffWithinAt ℝ ∞ (r ∘ cs.symm) SE (cs x) := (contMDiffAt_iff.mp (hr_sm x)).2
      exact (h1.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hfst_fd : HasFDerivWithinAt (Prod.fst : Q → E) (ContinuousLinearMap.fst ℝ E ℝ) S (c p) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ) (p := c p)).hasFDerivWithinAt
    have h1_fd : HasFDerivWithinAt (fun w : Q => r (cs.symm w.1))
        ((fderivWithin ℝ (r ∘ cs.symm) SE (cs x)).comp (ContinuousLinearMap.fst ℝ E ℝ)) S (c p) := by
      refine hr_cs_fd.comp (c p) hfst_fd ?_
      intro w hw
      change w ∈ Set.range productModel at hw
      rw [range_productModel_eq] at hw
      exact hw.1
    have h2_fd : HasFDerivWithinAt (fun w : Q => q w.2)
        ((fderiv ℝ q t).comp (ContinuousLinearMap.snd ℝ E ℝ)) S (c p) :=
      ((hq_sm.differentiable (by simp) t).hasFDerivAt.comp (c p)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ) (p := c p))).hasFDerivWithinAt
    have hsum_fd := h1_fd.fun_add h2_fd
    have hcp_mem : c p ∈ S := (extChartAt_target_subset_range p) (mem_extChartAt_target p)
    have hfd_val : fderivWithin ℝ ((r ∘ Prod.fst ∘ Ψ) ∘ c.symm) S (c p) a =
        fderivWithin ℝ (r ∘ cs.symm) SE (cs x) a.1 + deriv q t * a.2 := by
      rw [hev_chart.fderivWithin_eq (hev_chart.self_of_nhdsWithin hcp_mem),
        hsum_fd.fderivWithin (productModel.uniqueDiffOn (c p) hcp_mem)]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      congr 1
      exact fderiv_real_apply (hq_sm.differentiable (by simp) t) a.2
    have hrcx : fderivWithin ℝ (r ∘ cs.symm) SE (cs x) a.1 = c_x * a.1 0 := by
      have hmd_r : MDifferentiableAt surfaceModel 𝓘(ℝ, ℝ) r x := hr_sm.mdifferentiable (by simp) x
      have hdef : mfderiv surfaceModel 𝓘(ℝ, ℝ) r x = fderivWithin ℝ (r ∘ cs.symm) SE (cs x) := by
        simp only [mfderiv, hmd_r, ↓reduceIte]; rfl
      have hdef_a : mfderiv surfaceModel 𝓘(ℝ, ℝ) r x a.1 =
          fderivWithin ℝ (r ∘ cs.symm) SE (cs x) a.1 := congr_arg (fun L => L a.1) hdef
      have hcx : lineForm (r x) (mfderiv surfaceModel 𝓘(ℝ, ℝ) r x a.1) = c_x * a.1 0 :=
        hc_x a.1
      rw [hdef_a, lineForm_apply] at hcx
      exact hcx
    have hval : mfderiv surfaceModel 𝓘(ℝ, ℝ) r (Ψ p).1
        (mfderiv productModel surfaceModel Prod.fst (Ψ p) (DΨ a)) =
        mfderiv productModel 𝓘(ℝ, ℝ) (r ∘ Prod.fst ∘ Ψ) p aT :=
      congr_arg (fun L => L aT) hcomp1.symm
    dsimp only [dr, ContinuousLinearMap.comp_apply]
    rw [hval, hlhs_fd, hfd_val, hrcx]
    exact lineForm_apply _ _
  obtain ⟨ν, hν_norm, hν_inner⟩ := hν x hx t
  let targetN : TangentSpace productModel (Ψ p) := ((0 : E), (1 : ℝ))
  let targetB : TangentSpace productModel (Ψ p) := (Real.sin θ • (ν : E), Real.cos θ)
  obtain ⟨N, hN⟩ := hDΨ_surj targetN
  obtain ⟨B, hB⟩ := hDΨ_surj targetB
  have htargetN_fst : mfderiv productModel surfaceModel Prod.fst (Ψ p) targetN = 0 := by
    rw [mfderiv_fst]; rfl
  have htargetN_snd : lineForm (Ψ p).2 (mfderiv productModel lineModel Prod.snd (Ψ p) targetN) = 1 := by
    rw [mfderiv_snd]; exact lineForm_apply _ 1
  have htargetB_fst : mfderiv productModel surfaceModel Prod.fst (Ψ p) targetB =
      Real.sin θ • ν := by
    rw [mfderiv_fst]; rfl
  have htargetB_snd : lineForm (Ψ p).2 (mfderiv productModel lineModel Prod.snd (Ψ p) targetB) =
      Real.cos θ := by
    rw [mfderiv_snd]; exact lineForm_apply _ (Real.cos θ)
  refine ⟨N, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hDΨ_snd N
    rw [hN, htargetN_snd] at h1
    nlinarith
  · change productBilin h (Ψ p) (DΨ N) (DΨ N) = 1
    rw [hN, productBilin_apply_tangent, htargetN_fst, htargetN_snd]
    simp
  · intro a ha
    change productBilin h (Ψ p) (DΨ N) (DΨ a) = 0
    rw [hN, productBilin_apply_tangent, htargetN_fst, htargetN_snd, hDΨ_snd a, ha]
    simp
  · dsimp only
    rw [hchartD]
    have h1 := hDΨ_r B
    have h2 := hDΨ_snd B
    rw [hB, htargetB_snd] at h2
    rw [hB, htargetB_fst] at h1
    have hdrν : dr r (Ψ p).1 ν = -1 := by
      have hν1 := hν_inner ν
      rw [hν_norm] at hν1
      linarith
    have h1' : -Real.sin θ = c_x * B.1 0 + deriv q t * B.2 := by
      rw [map_smul, smul_eq_mul, hdrν] at h1
      linarith
    have hB2 : B.2 = Real.cos θ / deriv σ t := by
      field_simp [ne_of_gt hσ'_pos]; linarith
    have hq_val : deriv q t * B.2 = Real.cos θ ^ 2 / Real.sin θ := by
      rw [hB2]
      have hs := hslope t
      have hne1 : deriv σ t ≠ 0 := ne_of_gt hσ'_pos
      have hne2 : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
      field_simp [hne1, hne2]
      calc deriv q t * Real.cos θ * Real.sin θ
          = Real.cos θ * (Real.sin θ * deriv q t) := by ring
        _ = Real.cos θ * (Real.cos θ * deriv σ t) := by rw [hs]
        _ = Real.cos θ ^ 2 * deriv σ t := by ring
    have hcxB : c_x * B.1 0 = -(1 / Real.sin θ) := by
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hne2 : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
      rw [hq_val] at h1'
      field_simp [hne2] at h1' ⊢
      linarith
    have hneg : c_x * B.1 0 < 0 := by
      rw [hcxB]
      have : 0 < 1 / Real.sin θ := div_pos zero_lt_one hsin_pos
      linarith
    exact (mul_neg_iff.mp hneg).elim (fun h => h.2) (fun h => by linarith [h.1])
  · change productBilin h (Ψ p) (DΨ B) (DΨ B) = 1
    rw [hB, productBilin_apply_tangent, htargetB_fst, htargetB_snd]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hν_norm]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · intro a ha
    rw [hchartD] at ha
    have ha0 : a.1 0 = 0 := ha
    change productBilin h (Ψ p) (DΨ B) (DΨ a) = 0
    rw [hB, productBilin_apply_tangent, htargetB_fst, htargetB_snd, hDΨ_snd a]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hν_inner, hDΨ_r a, ha0]
    have hs := hslope t
    calc Real.sin θ * -(c_x * 0 + deriv q t * a.2) + Real.cos θ * (deriv σ t * a.2)
        = a.2 * (Real.cos θ * deriv σ t - Real.sin θ * deriv q t) := by ring
      _ = 0 := by rw [hs]; ring
  · change productBilin h (Ψ p) (DΨ N) (DΨ B) = Real.cos θ
    rw [hN, hB, productBilin_apply_tangent, htargetN_fst, htargetN_snd, htargetB_snd]
    simp

/-! ### Section 1c: Christoffel computation and total geodesy of slices -/

lemma mem_closure_interior_range_productModel {z : Q} (hz : z ∈ Set.range productModel) :
    z ∈ closure (interior (Set.range productModel)) := by
  rw [range_productModel_eq] at hz ⊢
  rw [interior_prod_eq, interior_univ, Metric.mem_closure_iff]
  intro ε hε
  have hz0 : 0 ≤ z.1 0 := by
    have h := hz.1
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  let y : Q := (z.1 + (ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), z.2)
  refine ⟨y, ⟨?_, trivial⟩, ?_⟩
  · rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0 < (z.1 + (ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      ite_true, mul_one]
    linarith
  · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    rw [dist_eq_norm]
    have hsub : z.1 - y.1 = -((ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      simp [y]
    rw [hsub, norm_neg, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), norm_one, mul_one]
    linarith

lemma basisVector_castSucc (i : Fin 2) :
    OMA.S_mo_333343.basisVector i.castSucc = (EuclideanSpace.single i (1 : ℝ), 0) := by
  fin_cases i <;> rfl

lemma basisVector_two :
    OMA.S_mo_333343.basisVector 2 = (0, 1) := rfl

/-- Key 3×3 block matrix identity: if `G = Jᵀ * H * J` where `J` is block upper triangular
(last row `[0, 0, J 2 2]` with `J 2 2 ≠ 0`) and `H` is block diagonal positive definite
(last row `[0, 0, 1]`), then `(G⁻¹ * Jᵀ) 2 s = 0` for `s ∈ {0, 1}`. -/
lemma inv_mul_transpose_block_zero (J H G : Matrix (Fin 3) (Fin 3) ℝ)
    (hG : G = Jᵀ * H * J)
    (hJ20 : J 2 0 = 0) (hJ21 : J 2 1 = 0) (hJ22 : J 2 2 ≠ 0)
    (hH20 : H 2 0 = 0) (hH21 : H 2 1 = 0) (hH22 : H 2 2 = 1)
    (hH_pos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ r : Fin 3, ∑ s : Fin 3, H r s * v r * v s)
    (hJ_inj : ∀ v : Fin 3 → ℝ, J.mulVec v = 0 → v = 0) :
    ∀ s : Fin 2, ∑ b : Fin 3, G⁻¹ 2 b * J s.castSucc b = 0 := by
  have hH_inj : Function.Injective (Matrix.mulVecLin H) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hpos := hH_pos v hv0
    have hsum0 : ∑ r : Fin 3, ∑ s : Fin 3, H r s * v r * v s = 0 := by
      have h1 : ∀ r : Fin 3, ∑ s : Fin 3, H r s * v s = 0 := fun r => by
        have := congr_fun hv r
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
      calc ∑ r : Fin 3, ∑ s : Fin 3, H r s * v r * v s
          = ∑ r : Fin 3, v r * (∑ s : Fin 3, H r s * v s) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = 0 := by simp [h1]
    linarith
  have hunit_of_inj : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Function.Injective (Matrix.mulVecLin A) →
      IsUnit A.det := by
    intro A hA_inj
    have hbij : Function.Bijective (Matrix.mulVecLin A) :=
      ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
    let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofBijective (Matrix.mulVecLin A) hbij
    let K : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hAK : A * K = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      exact e.apply_symm_apply _
    have hdet : A.det * K.det = 1 := by
      rw [← Matrix.det_mul, hAK, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hH_unit : IsUnit H.det := hunit_of_inj H hH_inj
  have hJ_unit : IsUnit J.det := hunit_of_inj J (by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact hJ_inj)
  have hG_unit : IsUnit G.det := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hJ_unit.mul hH_unit).mul hJ_unit
  have hGG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_unit
  have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_unit
  have hHH : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hkey : G⁻¹ * Jᵀ = J⁻¹ * H⁻¹ := by
    calc G⁻¹ * Jᵀ = G⁻¹ * Jᵀ * 1 := by rw [Matrix.mul_one]
      _ = G⁻¹ * Jᵀ * (H * H⁻¹) := by rw [hHH]
      _ = G⁻¹ * Jᵀ * ((H * (J * J⁻¹)) * H⁻¹) := by rw [hJJ, Matrix.mul_one]
      _ = (G⁻¹ * (Jᵀ * H * J)) * (J⁻¹ * H⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (G⁻¹ * G) * (J⁻¹ * H⁻¹) := by rw [hG]
      _ = J⁻¹ * H⁻¹ := by rw [hGG, Matrix.one_mul]
  have hJinv2 : ∀ r : Fin 2, J⁻¹ 2 r.castSucc = 0 := by
    intro r
    have h := congr_fun (congr_fun hJJ 2) r.castSucc
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, hJ20, hJ21,
      zero_mul, zero_add] at h
    have hne : (2 : Fin 3) ≠ r.castSucc := by fin_cases r <;> decide
    rw [if_neg hne] at h
    exact (mul_eq_zero.mp h).resolve_left hJ22
  have hHinv2 : ∀ s : Fin 2, H⁻¹ 2 s.castSucc = 0 := by
    intro s
    have h := congr_fun (congr_fun hHH 2) s.castSucc
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, hH20, hH21, hH22,
      zero_mul, zero_add, one_mul] at h
    have hne : (2 : Fin 3) ≠ s.castSucc := by fin_cases s <;> decide
    rwa [if_neg hne] at h
  intro s
  have h := congr_fun (congr_fun hkey 2) s.castSucc
  have hLHS : (G⁻¹ * Jᵀ) 2 s.castSucc = ∑ b : Fin 3, G⁻¹ 2 b * J s.castSucc b := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hRHS : (J⁻¹ * H⁻¹) 2 s.castSucc = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    have h0 := hJinv2 0
    have h1 := hJinv2 1
    have h2 := hHinv2 s
    change J⁻¹ 2 (0 : Fin 2).castSucc * H⁻¹ 0 s.castSucc +
      J⁻¹ 2 (1 : Fin 2).castSucc * H⁻¹ 1 s.castSucc +
      J⁻¹ 2 2 * H⁻¹ 2 s.castSucc = 0
    rw [h0, h1, h2]; ring
  rw [← hLHS, h, hRHS]

/-- Pure Euclidean Christoffel vanishing lemma for pullback of a block product metric
`H(Y(z)) + σ'(z.2)^2 dz_2^2` on the half-space `Set.range productModel`. -/
lemma christoffel_pullback_block_eq_zero
    {z₀ : Q} (hz₀ : z₀ ∈ Set.range productModel)
    {Y : Q → E} (hY : ContDiffWithinAt ℝ ∞ Y (Set.range productModel) z₀)
    {σ : ℝ → ℝ} (hσ' : deriv σ z₀.2 ≠ 0)
    {H : E → Matrix (Fin 2) (Fin 2) ℝ}
    (hH_sm : ∀ p q : Fin 2, ContDiffWithinAt ℝ ∞ (fun u => H u p q) (Set.range surfaceModel) (Y z₀))
    (hH_symm : (H (Y z₀)).IsSymm)
    (hY_maps : ∀ᶠ z in 𝓝[Set.range productModel] z₀, Y z ∈ Set.range surfaceModel)
    (hY_inj : Function.Injective (fun v : E => fderivWithin ℝ Y (Set.range productModel) z₀ (v, 0)))
    (hH_pos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ p : Fin 2, ∑ q : Fin 2, H (Y z₀) p q * v p * v q)
    {G : Q → Matrix (Fin 3) (Fin 3) ℝ}
    (hG_eq : ∀ᶠ z in 𝓝[Set.range productModel] z₀, ∀ α β : Fin 3,
      G z α β =
        (∑ p : Fin 2, ∑ q : Fin 2,
          H (Y z) p q *
            (fderivWithin ℝ Y (Set.range productModel) z (OMA.S_mo_333343.basisVector α) p) *
            (fderivWithin ℝ Y (Set.range productModel) z (OMA.S_mo_333343.basisVector β) q)) +
        (if α = 2 then deriv σ z.2 else 0) * (if β = 2 then deriv σ z.2 else 0)) :
    ∀ i j : Fin 2, OMA.S_mo_333343.christoffel G z₀ 2 i.castSucc j.castSucc = 0 := by
  let S : Set Q := Set.range productModel
  let SE : Set E := Set.range surfaceModel
  have hS_uniq : UniqueDiffOn ℝ S := productModel.uniqueDiffOn
  have hSE_uniq : UniqueDiffOn ℝ SE := surfaceModel.uniqueDiffOn
  have hz₀_uniq : UniqueDiffWithinAt ℝ S z₀ := hS_uniq z₀ hz₀
  have hYz₀_mem : Y z₀ ∈ SE := hY_maps.self_of_nhdsWithin hz₀
  have hYz₀_uniq : UniqueDiffWithinAt ℝ SE (Y z₀) := hSE_uniq (Y z₀) hYz₀_mem
  have hz₀_cl : z₀ ∈ closure (interior S) := mem_closure_interior_range_productModel hz₀
  let J : Q → Matrix (Fin 3) (Fin 3) ℝ := fun z r α =>
    if r = 0 then fderivWithin ℝ Y S z (OMA.S_mo_333343.basisVector α) 0
    else if r = 1 then fderivWithin ℝ Y S z (OMA.S_mo_333343.basisVector α) 1
    else if α = 2 then deriv σ z.2 else 0
  let Hbar : Matrix (Fin 3) (Fin 3) ℝ := fun r s =>
    if r = 0 ∧ s = 0 then H (Y z₀) 0 0
    else if r = 0 ∧ s = 1 then H (Y z₀) 0 1
    else if r = 1 ∧ s = 0 then H (Y z₀) 1 0
    else if r = 1 ∧ s = 1 then H (Y z₀) 1 1
    else if r = 2 ∧ s = 2 then 1
    else 0
  have hJ_cast : ∀ z (p : Fin 2) (α : Fin 3),
      J z p.castSucc α = fderivWithin ℝ Y S z (OMA.S_mo_333343.basisVector α) p := by
    intro z p α; fin_cases p <;> simp [J]
  have hG0 : G z₀ = (J z₀)ᵀ * Hbar * (J z₀) := by
    have h0 := hG_eq.self_of_nhdsWithin hz₀
    ext α β
    rw [h0 α β]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases α <;> fin_cases β <;> simp [Hbar, J, S] <;> ring
  have hHbar_pos : ∀ v : Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ r : Fin 3, ∑ s : Fin 3, Hbar r s * v r * v s := by
    intro v hv
    let v2 : Fin 2 → ℝ := fun p => v p.castSucc
    have hsplit : ∑ r : Fin 3, ∑ s : Fin 3, Hbar r s * v r * v s =
        (∑ p : Fin 2, ∑ q : Fin 2, H (Y z₀) p q * v2 p * v2 q) + v 2 * v 2 := by
      simp [Fin.sum_univ_three, Fin.sum_univ_two, Hbar, v2]
    rw [hsplit]
    by_cases hv2 : v2 = 0
    · have hv2_ne : v 2 ≠ 0 := by
        intro h2
        apply hv
        ext k
        fin_cases k
        · exact congr_fun hv2 0
        · exact congr_fun hv2 1
        · exact h2
      have h0 : ∑ p : Fin 2, ∑ q : Fin 2, H (Y z₀) p q * v2 p * v2 q = 0 := by
        simp [hv2]
      rw [h0, zero_add]
      exact mul_self_pos.mpr hv2_ne
    · linarith [hH_pos v2 hv2, mul_self_nonneg (v 2)]
  have hJ0_inj : ∀ v : Fin 3 → ℝ, (J z₀).mulVec v = 0 → v = 0 := by
    intro v hv
    have hv2_eq : (J z₀).mulVec v 2 = deriv σ z₀.2 * v 2 := by
      simp [Matrix.mulVec, dotProduct, J]
    have hv2 : v 2 = 0 := by
      have h := congr_fun hv 2
      rw [hv2_eq] at h
      exact (mul_eq_zero.mp h).resolve_left hσ'
    let w : E := v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hw_zero : fderivWithin ℝ Y S z₀ (w, 0) = 0 := by
      have hsum : (w, (0 : ℝ)) = v 0 • OMA.S_mo_333343.basisVector 0 +
          v 1 • OMA.S_mo_333343.basisVector 1 := by
        ext <;> simp [w, OMA.S_mo_333343.basisVector]
      rw [hsum, map_add, map_smul, map_smul]
      ext p
      have hp := congr_fun hv p.castSucc
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hJ_cast, hv2, mul_zero,
        add_zero, Pi.zero_apply] at hp
      simpa [mul_comm] using hp
    have hw0 : w = 0 := by
      apply hY_inj
      change fderivWithin ℝ Y S z₀ (w, 0) = fderivWithin ℝ Y S z₀ (0, 0)
      rw [hw_zero]
      exact (map_zero (fderivWithin ℝ Y S z₀)).symm
    ext k
    fin_cases k
    · have := congr_fun (congr_arg WithLp.ofLp hw0) 0; simpa [w] using this
    · have := congr_fun (congr_arg WithLp.ofLp hw0) 1; simpa [w] using this
    · exact hv2
  have horth : ∀ s : Fin 2, ∑ b : Fin 3, (G z₀)⁻¹ 2 b * J z₀ s.castSucc b = 0 :=
    inv_mul_transpose_block_zero (J z₀) Hbar (G z₀) hG0
      (by simp [J]) (by simp [J]) (by simp [J, hσ'])
      (by simp [Hbar]) (by simp [Hbar]) (by simp [Hbar]) hHbar_pos hJ0_inj
  let evalE : Fin 2 → (E →L[ℝ] ℝ) := fun p =>
    (EuclideanSpace.proj p : E →L[ℝ] ℝ)
  have hYp_sm : ∀ p : Fin 2, ContDiffWithinAt ℝ ∞ (fun z => Y z p) S z₀ := fun p =>
    (evalE p).contDiff.contDiffAt.comp_contDiffWithinAt z₀ hY
  have hY_diff : DifferentiableWithinAt ℝ Y S z₀ := hY.differentiableWithinAt (by simp)
  have hJ_comp : ∀ p : Fin 2, ∀ α : Fin 3,
      (fun z => J z p.castSucc α) =ᶠ[𝓝[S] z₀]
      (fun z => fderivWithin ℝ (fun y => Y y p) S z (OMA.S_mo_333343.basisVector α)) := by
    intro p α
    obtain ⟨U, hU_open, hz₀U, hYU⟩ := hY.contDiffOn' (m := 2) (by norm_cast) (by simp)
    rw [insert_eq_of_mem hz₀] at hYU
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U), self_mem_nhdsWithin] with z hzU hzS
    rw [hJ_cast]
    have hz_diff : DifferentiableWithinAt ℝ Y S z := by
      have h1 := (hYU z ⟨hzS, hzU⟩).differentiableWithinAt (by norm_num)
      exact h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hzU)))
    have hcomp := ((evalE p).hasFDerivAt.comp_hasFDerivWithinAt z hz_diff.hasFDerivWithinAt).fderivWithin
      (hS_uniq z hzS)
    exact (congr_arg (fun L => L (OMA.S_mo_333343.basisVector α)) hcomp).symm
  have hJ_diff : ∀ p : Fin 2, ∀ α : Fin 3,
      DifferentiableWithinAt ℝ (fun z => J z p.castSucc α) S z₀ := by
    intro p α
    have h1 : ContDiffWithinAt ℝ ∞
        (fun z => fderivWithin ℝ (fun y => Y y p) S z (OMA.S_mo_333343.basisVector α)) S z₀ := by
      have hfd := (hYp_sm p).fderivWithin_right hS_uniq (m := ∞) (by simp) hz₀
      exact (ContinuousLinearMap.apply ℝ ℝ (OMA.S_mo_333343.basisVector α)).contDiff.contDiffAt.comp_contDiffWithinAt
        z₀ hfd
    exact (h1.differentiableWithinAt (by simp)).congr_of_eventuallyEq (hJ_comp p α)
      ((hJ_comp p α).self_of_nhdsWithin hz₀)
  have hJ_symm : ∀ p : Fin 2, ∀ α γ : Fin 3,
      OMA.S_mo_333343.coordDeriv γ (fun z => J z p.castSucc α) z₀ =
      OMA.S_mo_333343.coordDeriv α (fun z => J z p.castSucc γ) z₀ := by
    intro p α γ
    have hsym := (hYp_sm p).isSymmSndFDerivWithinAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hS_uniq hz₀_cl hz₀
    have heq_deriv : ∀ β δ : Fin 3,
        OMA.S_mo_333343.coordDeriv δ (fun z => J z p.castSucc β) z₀ =
        fderivWithin ℝ (fderivWithin ℝ (fun y => Y y p) S) S z₀
          (OMA.S_mo_333343.basisVector δ) (OMA.S_mo_333343.basisVector β) := by
      intro β δ
      dsimp only [OMA.S_mo_333343.coordDeriv]
      rw [(hJ_comp p β).fderivWithin_eq ((hJ_comp p β).self_of_nhdsWithin hz₀)]
      have hfd_diff : DifferentiableWithinAt ℝ (fderivWithin ℝ (fun y => Y y p) S) S z₀ :=
        ((hYp_sm p).fderivWithin_right hS_uniq (m := ∞) (by simp) hz₀).differentiableWithinAt (by simp)
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (OMA.S_mo_333343.basisVector β)).hasFDerivAt.comp_hasFDerivWithinAt
        z₀ hfd_diff.hasFDerivWithinAt).fderivWithin hz₀_uniq
      exact congr_arg (fun L => L (OMA.S_mo_333343.basisVector δ)) hcomp
    rw [heq_deriv α γ, heq_deriv γ α]
    exact hsym (OMA.S_mo_333343.basisVector γ) (OMA.S_mo_333343.basisVector α)
  -- Restrict to `T := S ∩ Y ⁻¹' SE` (same `𝓝[·] z₀` germ as `S`) so `MapsTo Y T SE` holds!
  let T : Set Q := S ∩ Y ⁻¹' SE
  have hT_nhd : T ∈ 𝓝[S] z₀ := inter_mem self_mem_nhdsWithin hY_maps
  have hHY_fd : ∀ p q : Fin 2,
      HasFDerivWithinAt (fun z => H (Y z) p q)
        ((fderivWithin ℝ (fun u => H u p q) SE (Y z₀)).comp (fderivWithin ℝ Y S z₀)) S z₀ := by
    intro p q
    have hHpq_diff : DifferentiableWithinAt ℝ (fun u => H u p q) SE (Y z₀) :=
      (hH_sm p q).differentiableWithinAt (by simp)
    have hY_T : HasFDerivWithinAt Y (fderivWithin ℝ Y S z₀) T z₀ :=
      hY_diff.hasFDerivWithinAt.mono inter_subset_left
    have hcomp_T : HasFDerivWithinAt (fun z => H (Y z) p q)
        ((fderivWithin ℝ (fun u => H u p q) SE (Y z₀)).comp (fderivWithin ℝ Y S z₀)) T z₀ :=
      hHpq_diff.hasFDerivWithinAt.comp z₀ hY_T (fun z hz => hz.2)
    exact hcomp_T.mono_of_mem_nhdsWithin hT_nhd
  have hHY_diff : ∀ p q : Fin 2, DifferentiableWithinAt ℝ (fun z => H (Y z) p q) S z₀ :=
    fun p q => (hHY_fd p q).differentiableWithinAt
  have hHY_chain : ∀ p q : Fin 2, ∀ γ : Fin 3,
      OMA.S_mo_333343.coordDeriv γ (fun z => H (Y z) p q) z₀ =
      ∑ t : Fin 2, fderivWithin ℝ (fun u => H u p q) SE (Y z₀) (EuclideanSpace.single t 1) *
        J z₀ t.castSucc γ := by
    intro p q γ
    dsimp only [OMA.S_mo_333343.coordDeriv]
    rw [(hHY_fd p q).fderivWithin hz₀_uniq, ContinuousLinearMap.comp_apply]
    rw [E_eq_basis_sum (fderivWithin ℝ Y S z₀ (OMA.S_mo_333343.basisVector γ)),
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [Fin.sum_univ_two, hJ_cast]
    ring
  have hG_deriv : ∀ (α : Fin 2) (β γ : Fin 3),
      OMA.S_mo_333343.coordDeriv γ (fun y => G y α.castSucc β) z₀ =
      ∑ p : Fin 2, ∑ q : Fin 2,
        (OMA.S_mo_333343.coordDeriv γ (fun y => H (Y y) p q) z₀ * J z₀ p.castSucc α.castSucc * J z₀ q.castSucc β +
         H (Y z₀) p q * OMA.S_mo_333343.coordDeriv γ (fun y => J y p.castSucc α.castSucc) z₀ * J z₀ q.castSucc β +
         H (Y z₀) p q * J z₀ p.castSucc α.castSucc * OMA.S_mo_333343.coordDeriv γ (fun y => J y q.castSucc β) z₀) := by
    intro α β γ
    have hev : (fun y => G y α.castSucc β) =ᶠ[𝓝[S] z₀]
        (fun y => ∑ p : Fin 2, ∑ q : Fin 2,
          H (Y y) p q * J y p.castSucc α.castSucc * J y q.castSucc β) := by
      filter_upwards [hG_eq] with y hy
      rw [hy α.castSucc β]
      have hne : α.castSucc ≠ (2 : Fin 3) := by fin_cases α <;> decide
      simp only [if_neg hne, zero_mul, add_zero, hJ_cast]
      rfl
    dsimp only [OMA.S_mo_333343.coordDeriv]
    rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hz₀)]
    have hterm_fd : ∀ p q : Fin 2, HasFDerivWithinAt
        (fun y => H (Y y) p q * J y p.castSucc α.castSucc * J y q.castSucc β)
        (((H (Y z₀) p q * J z₀ p.castSucc α.castSucc) •
            fderivWithin ℝ (fun y => J y q.castSucc β) S z₀) +
         (J z₀ q.castSucc β •
            ((H (Y z₀) p q • fderivWithin ℝ (fun y => J y p.castSucc α.castSucc) S z₀) +
             (J z₀ p.castSucc α.castSucc • fderivWithin ℝ (fun y => H (Y y) p q) S z₀)))) S z₀ :=
      fun p q =>
        ((hHY_diff p q).hasFDerivWithinAt.fun_mul (hJ_diff p α.castSucc).hasFDerivWithinAt).fun_mul
          (hJ_diff q β).hasFDerivWithinAt
    have hsum_fd :=
      ((hterm_fd 0 0).fun_add (hterm_fd 0 1)).fun_add ((hterm_fd 1 0).fun_add (hterm_fd 1 1))
    simp only [Fin.sum_univ_two]
    rw [hsum_fd.fderivWithin hz₀_uniq]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  intro i j
  dsimp only [OMA.S_mo_333343.christoffel]
  let D_H : Fin 2 → Fin 2 → Fin 2 → ℝ := fun t p q =>
    fderivWithin ℝ (fun u => H u p q) SE (Y z₀) (EuclideanSpace.single t 1)
  let C : Fin 2 → ℝ := fun s =>
    (∑ p : Fin 2,
      (OMA.S_mo_333343.coordDeriv i.castSucc (fun y => H (Y y) p s) z₀ * J z₀ p.castSucc j.castSucc +
       OMA.S_mo_333343.coordDeriv j.castSucc (fun y => H (Y y) p s) z₀ * J z₀ p.castSucc i.castSucc +
       2 * H (Y z₀) p s * OMA.S_mo_333343.coordDeriv i.castSucc (fun y => J y p.castSucc j.castSucc) z₀)) -
    (∑ p : Fin 2, ∑ q : Fin 2, D_H s p q * J z₀ p.castSucc i.castSucc * J z₀ q.castSucc j.castSucc)
  have hnum : ∀ b : Fin 3,
      OMA.S_mo_333343.coordDeriv i.castSucc (fun y => G y j.castSucc b) z₀ +
      OMA.S_mo_333343.coordDeriv j.castSucc (fun y => G y i.castSucc b) z₀ -
      OMA.S_mo_333343.coordDeriv b (fun y => G y i.castSucc j.castSucc) z₀ =
      ∑ s : Fin 2, C s * J z₀ s.castSucc b := by
    intro b
    rw [hG_deriv j b i.castSucc, hG_deriv i b j.castSucc, hG_deriv i j.castSucc b]
    have hH01 : H (Y z₀) 1 0 = H (Y z₀) 0 1 := congr_fun (congr_fun hH_symm 0) 1
    have hs00 := hJ_symm 0 i.castSucc j.castSucc
    have hs10 := hJ_symm 1 i.castSucc j.castSucc
    have hs0ib := hJ_symm 0 i.castSucc b
    have hs1ib := hJ_symm 1 i.castSucc b
    have hs0jb := hJ_symm 0 j.castSucc b
    have hs1jb := hJ_symm 1 j.castSucc b
    have hc00 := hHY_chain 0 0 b
    have hc01 := hHY_chain 0 1 b
    have hc10 := hHY_chain 1 0 b
    have hc11 := hHY_chain 1 1 b
    simp only [Fin.sum_univ_two, C, D_H] at hc00 hc01 hc10 hc11 ⊢
    rw [hc00, hc01, hc10, hc11, hH01, hs00, hs10, hs0ib, hs1ib, hs0jb, hs1jb]
    ring
  calc (1 / 2 : ℝ) * ∑ b : Fin 3, (G z₀)⁻¹ 2 b *
        (OMA.S_mo_333343.coordDeriv i.castSucc (fun y => G y j.castSucc b) z₀ +
         OMA.S_mo_333343.coordDeriv j.castSucc (fun y => G y i.castSucc b) z₀ -
         OMA.S_mo_333343.coordDeriv b (fun y => G y i.castSucc j.castSucc) z₀)
      = (1 / 2 : ℝ) * ∑ b : Fin 3, (G z₀)⁻¹ 2 b * (∑ s : Fin 2, C s * J z₀ s.castSucc b) := by
        congr 1; refine Finset.sum_congr rfl fun b _ => by rw [hnum b]
    _ = (1 / 2 : ℝ) * ∑ s : Fin 2, C s * (∑ b : Fin 3, (G z₀)⁻¹ 2 b * J z₀ s.castSucc b) := by
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun b _ => by ring
    _ = 0 := by
        simp [horth]

/-- Total geodesy of slices for any pullback metric `Ψ^* (h + dσ^2)` with
`Ψ(x, t) = (F(x, q t), σ t)` where `σ' ≠ 0` and `x ↦ F(x, q t)` is an immersion. -/
lemma hasTotallyGeodesicSlices_pullback {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (h : OMA.S_mo_333343.SurfaceMetric (M := M))
    (F : M × ℝ → M) (q σ : ℝ → ℝ)
    (hF_sm : ContMDiff productModel surfaceModel ∞ F)
    (hq_sm : ContDiff ℝ ∞ q) (hσ_sm : ContDiff ℝ ∞ σ) (hσ' : ∀ t, deriv σ t ≠ 0)
    (hΨ_sm : ContMDiff productModel productModel ∞ (fun p : M × ℝ => (F (p.1, q p.2), σ p.2)))
    (hΨ_inj : ∀ p : M × ℝ, Function.Injective
      (mfderiv productModel productModel (fun p : M × ℝ => (F (p.1, q p.2), σ p.2)) p)) :
    OMA.S_mo_333343.HasTotallyGeodesicSlices
      (pullbackProductMetric (productMetric h) (fun p : M × ℝ => (F (p.1, q p.2), σ p.2))
        hΨ_sm hΨ_inj) := by
  intro p₀ i j
  let Ψ : M × ℝ → M × ℝ := fun p => (F (p.1, q p.2), σ p.2)
  let Φ : M × ℝ → M := fun p => F (p.1, q p.2)
  have hΦ_sm : ContMDiff productModel surfaceModel ∞ Φ :=
    hF_sm.comp ((contMDiff_fst (I := surfaceModel) (J := lineModel)).prodMk
      ((hq_sm.contMDiff).comp (contMDiff_snd (I := surfaceModel) (J := lineModel))))
  let c : PartialEquiv (M × ℝ) Q := extChartAt productModel p₀
  let cs : PartialEquiv M E := extChartAt surfaceModel (Φ p₀)
  let z₀ : Q := c p₀
  let S : Set Q := Set.range productModel
  let SE : Set E := Set.range surfaceModel
  let Y : Q → E := fun z => cs (Φ (c.symm z))
  let H : E → Matrix (Fin 2) (Fin 2) ℝ := fun u p q =>
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
      (Φ p₀) ⟨cs.symm u, h.inner (cs.symm u)⟩).2
      (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))
  have hz₀ : z₀ ∈ S := (extChartAt_target_subset_range p₀) (mem_extChartAt_target p₀)
  have hY_sm : ContDiffWithinAt ℝ ∞ Y S z₀ := (contMDiffAt_iff.mp (hΦ_sm p₀)).2
  have hYz₀ : Y z₀ = cs (Φ p₀) := by
    dsimp only [Y, z₀]
    rw [c.left_inv (mem_extChartAt_source p₀)]
  have hcs_Yz₀ : cs.symm (Y z₀) = Φ p₀ := by
    rw [hYz₀, cs.left_inv (mem_extChartAt_source (Φ p₀))]
  have hH_sm : ∀ p q : Fin 2, ContDiffWithinAt ℝ ∞ (fun u => H u p q) SE (Y z₀) := by
    intro p q
    rw [hYz₀]
    have htriv : ContMDiffAt surfaceModel 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun x : M => (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
          (Φ p₀) ⟨x, h.inner x⟩).2) (Φ p₀) :=
      (contMDiffAt_bilin_section h.inner (Φ p₀)).mp (h.contMDiff (Φ p₀))
    have htriv_c : ContDiffWithinAt ℝ ∞
        (fun u : E => (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
          (Φ p₀) ⟨cs.symm u, h.inner (cs.symm u)⟩).2) SE (cs (Φ p₀)) :=
      (contMDiffAt_iff.mp htriv).2
    have hev1 : ContDiff ℝ ∞ ⇑(ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single p (1 : ℝ))) :=
      ContinuousLinearMap.contDiff _
    have hev2 : ContDiff ℝ ∞ ⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))) :=
      ContinuousLinearMap.contDiff _
    exact (hev2.comp hev1).contDiffAt.comp_contDiffWithinAt (cs (Φ p₀)) htriv_c
  have hH_symm : (H (Y z₀)).IsSymm := by
    ext p q
    change (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
        (Φ p₀) ⟨cs.symm (Y z₀), h.inner (cs.symm (Y z₀))⟩).2
        (EuclideanSpace.single q (1 : ℝ)) (EuclideanSpace.single p (1 : ℝ)) =
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
        (Φ p₀) ⟨cs.symm (Y z₀), h.inner (cs.symm (Y z₀))⟩).2
        (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))
    rw [hcs_Yz₀]
    have hmem : Φ p₀ ∈ (chartAt (EuclideanHalfSpace 2) (Φ p₀)).source := mem_chart_source _ _
    rw [tangent_bilin_triv_apply (Φ p₀) (Φ p₀) hmem (h.inner (Φ p₀)),
      tangent_bilin_triv_apply (Φ p₀) (Φ p₀) hmem (h.inner (Φ p₀)), h.symm]
  have hH_pos : ∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < ∑ p : Fin 2, ∑ q : Fin 2, H (Y z₀) p q * v p * v q := by
    intro v hv
    let w : E := v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv
      ext k
      fin_cases k
      · have := congr_fun (congr_arg WithLp.ofLp hw0) 0; simpa [w] using this
      · have := congr_fun (congr_arg WithLp.ofLp hw0) 1; simpa [w] using this
    let symL := (trivializationAt E (TangentSpace surfaceModel) (Φ p₀)).symmL ℝ (Φ p₀)
    have hmem : Φ p₀ ∈ (chartAt (EuclideanHalfSpace 2) (Φ p₀)).source := mem_chart_source _ _
    have hmem_base : Φ p₀ ∈ (trivializationAt E (TangentSpace surfaceModel) (Φ p₀)).baseSet := hmem
    have hsym_ne : symL w ≠ 0 := by
      intro h0
      apply hw_ne
      have h1 := (trivializationAt E (TangentSpace surfaceModel) (Φ p₀)).continuousLinearMapAt_symmL
        (R := ℝ) hmem_base w
      rw [h0, map_zero] at h1
      exact h1.symm
    have hpos := h.pos (Φ p₀) (symL w) hsym_ne
    have heq : ∑ p : Fin 2, ∑ q : Fin 2, H (Y z₀) p q * v p * v q =
        h.inner (Φ p₀) (symL w) (symL w) := by
      have hH_eval : ∀ p q : Fin 2, H (Y z₀) p q =
          h.inner (Φ p₀) (symL (EuclideanSpace.single p 1)) (symL (EuclideanSpace.single q 1)) := by
        intro p q
        dsimp only [H]
        rw [hcs_Yz₀, tangent_bilin_triv_apply (Φ p₀) (Φ p₀) hmem (h.inner (Φ p₀))]
      simp only [Fin.sum_univ_two, hH_eval]
      change _ = h.inner (Φ p₀) (symL (v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1))
        (symL (v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1))
      simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hpos
  have hnhd_src : {z : Q | z ∈ c.target ∧ Φ (c.symm z) ∈ cs.source} ∈ 𝓝[S] z₀ := by
    have h1 : c.target ∈ 𝓝[S] z₀ := extChartAt_target_mem_nhdsWithin p₀
    have hc_symm_cont : ContinuousWithinAt c.symm S z₀ :=
      ((continuousOn_extChartAt_symm p₀).continuousWithinAt (mem_extChartAt_target p₀)).mono_of_mem_nhdsWithin h1
    have hΦ_cont : ContinuousWithinAt (Φ ∘ c.symm) S z₀ :=
      (hΦ_sm.continuous.continuousAt).comp_continuousWithinAt hc_symm_cont
    have hcs_nhd : cs.source ∈ 𝓝 (Φ (c.symm z₀)) := by
      rw [c.left_inv (mem_extChartAt_source p₀)]
      exact (isOpen_extChartAt_source (Φ p₀)).mem_nhds (mem_extChartAt_source (Φ p₀))
    exact inter_mem h1 (hΦ_cont.preimage_mem_nhdsWithin hcs_nhd)
  have hY_maps : ∀ᶠ z in 𝓝[S] z₀, Y z ∈ SE := by
    filter_upwards [hnhd_src] with z hz
    exact (extChartAt_target_subset_range (Φ p₀)) (cs.map_source hz.2)
  -- Helper computing `M`-part of `DΨ (mfderivWithin c.symm S z v)` for every `z ∈ hnhd_src`
  have hM_part_all : ∀ z ∈ S, z ∈ c.target → Φ (c.symm z) ∈ cs.source → ∀ v : Q,
      mfderiv productModel surfaceModel Prod.fst (Ψ (c.symm z))
        (mfderiv productModel productModel Ψ (c.symm z)
          (mfderivWithin 𝓘(ℝ, Q) productModel c.symm S z v)) =
      (trivializationAt E (TangentSpace surfaceModel) (Φ p₀)).symmL ℝ (Φ (c.symm z))
        (fderivWithin ℝ Y S z v) := by
    intro z hzS hzc hΦcs v
    have hc_symm_md : MDifferentiableWithinAt 𝓘(ℝ, Q) productModel c.symm S z :=
      mdifferentiableWithinAt_extChartAt_symm hzc
    have hmem_chart : Φ (c.symm z) ∈ (chartAt (EuclideanHalfSpace 2) (Φ p₀)).source := by
      simpa [cs] using hΦcs
    have hmem_base : Φ (c.symm z) ∈ (trivializationAt E (TangentSpace surfaceModel) (Φ p₀)).baseSet :=
      hmem_chart
    have huniqM : UniqueMDiffWithinAt 𝓘(ℝ, Q) S z :=
      (productModel.uniqueDiffOn z hzS).uniqueMDiffWithinAt
    have h1 := mfderiv_comp (c.symm z) (mdifferentiable_fst (Ψ (c.symm z)))
      (hΨ_sm.mdifferentiable (by simp) (c.symm z))
    have h2 := mfderiv_comp_mfderivWithin z (hΦ_sm.mdifferentiable (by simp) (c.symm z))
      hc_symm_md huniqM
    have hEq1 : Prod.fst ∘ Ψ = Φ := rfl
    rw [hEq1] at h1
    have hLHS : mfderiv productModel surfaceModel Prod.fst (Ψ (c.symm z))
        (mfderiv productModel productModel Ψ (c.symm z)
          (mfderivWithin 𝓘(ℝ, Q) productModel c.symm S z v)) =
        mfderivWithin 𝓘(ℝ, Q) surfaceModel (Φ ∘ c.symm) S z v := by
      have ha := congr_arg (fun L => L (mfderivWithin 𝓘(ℝ, Q) productModel c.symm S z v)) h1.symm
      exact ha.trans (congr_arg (fun L => L v) h2.symm)
    rw [hLHS]
    have hcs_comp := mfderiv_comp_mfderivWithin z (mdifferentiableAt_extChartAt hmem_chart)
      ((hΦ_sm.mdifferentiable (by simp) (c.symm z)).comp_mdifferentiableWithinAt z hc_symm_md)
      huniqM
    have hY_eq : cs ∘ (Φ ∘ c.symm) = Y := rfl
    rw [hY_eq] at hcs_comp
    have hfd_Y : mfderivWithin 𝓘(ℝ, Q) 𝓘(ℝ, E) Y S z = fderivWithin ℝ Y S z :=
      mfderivWithin_eq_fderivWithin
    let vT : TangentSpace 𝓘(ℝ, Q) z := v
    have hstep1 : fderivWithin ℝ Y S z v =
        mfderiv surfaceModel 𝓘(ℝ, E) cs (Φ (c.symm z))
          (mfderivWithin 𝓘(ℝ, Q) surfaceModel (Φ ∘ c.symm) S z vT) := by
      change (fderivWithin ℝ Y S z) vT = _
      rw [← hfd_Y, hcs_comp]
      rfl
    rw [hstep1, ← TangentBundle.continuousLinearMapAt_trivializationAt hmem_chart]
    exact ((trivializationAt E (TangentSpace surfaceModel) (Φ p₀)).symmL_continuousLinearMapAt
      (R := ℝ) hmem_base (mfderivWithin 𝓘(ℝ, Q) surfaceModel (Φ ∘ c.symm) S z vT)).symm
  have hY_inj : Function.Injective (fun v : E => fderivWithin ℝ Y S z₀ (v, 0)) := by
    intro v₁ v₂ hv
    dsimp only at hv
    have hsub : fderivWithin ℝ Y S z₀ (v₁ - v₂, 0) = 0 := by
      have hpair : (v₁ - v₂, (0 : ℝ)) = (v₁, (0 : ℝ)) - (v₂, (0 : ℝ)) := by ext <;> simp
      rw [hpair, map_sub, hv, sub_self]
    let w : TangentSpace productModel p₀ := (v₁ - v₂, (0 : ℝ))
    have hcsΦ_md : MDifferentiableAt productModel 𝓘(ℝ, E) (cs ∘ Φ) p₀ :=
      (mdifferentiableAt_extChartAt (mem_chart_source _ _)).comp p₀
        (hΦ_sm.mdifferentiable (by simp) p₀)
    have hΦ_zero : mfderiv productModel surfaceModel Φ p₀ w = 0 := by
      have hcomp := mfderiv_comp p₀ (mdifferentiableAt_extChartAt (mem_chart_source _ _))
        (hΦ_sm.mdifferentiable (by simp) p₀)
      have hcs_id : mfderiv surfaceModel 𝓘(ℝ, E) cs (Φ p₀) = ContinuousLinearMap.id ℝ E :=
        mfderiv_extChartAt_self (I := surfaceModel)
      have hcsΦ_eq : mfderiv productModel 𝓘(ℝ, E) (cs ∘ Φ) p₀ = fderivWithin ℝ Y S z₀ := by
        simp only [mfderiv, hcsΦ_md, ↓reduceIte]
        rfl
      have hval := congr_arg (fun L => L w) (hcomp.symm.trans hcsΦ_eq)
      change (mfderiv surfaceModel 𝓘(ℝ, E) cs (Φ p₀)) (mfderiv productModel surfaceModel Φ p₀ w) =
        fderivWithin ℝ Y S z₀ (v₁ - v₂, 0) at hval
      rw [hcs_id, hsub] at hval
      exact hval
    have hfst_zero : mfderiv productModel surfaceModel Prod.fst (Ψ p₀)
        (mfderiv productModel productModel Ψ p₀ w) = 0 := by
      have hcomp := mfderiv_comp p₀ (mdifferentiable_fst (Ψ p₀))
        (hΨ_sm.mdifferentiable (by simp) p₀)
      have hEq : Prod.fst ∘ Ψ = Φ := rfl
      rw [hEq] at hcomp
      exact (congr_arg (fun L => L w) hcomp.symm).trans hΦ_zero
    have hsnd_zero : mfderiv productModel lineModel Prod.snd (Ψ p₀)
        (mfderiv productModel productModel Ψ p₀ w) = 0 := by
      have hcomp1 := mfderiv_comp p₀ (mdifferentiable_snd (Ψ p₀))
        (hΨ_sm.mdifferentiable (by simp) p₀)
      have hcomp2 := mfderiv_comp p₀ ((hσ_sm.contMDiff).mdifferentiable (by simp) p₀.2)
        (mdifferentiable_snd (I := surfaceModel) (I' := lineModel) p₀)
      have hEq : Prod.snd ∘ Ψ = σ ∘ Prod.snd := rfl
      rw [hEq] at hcomp1
      have h1 : mfderiv productModel lineModel Prod.snd (Ψ p₀)
          (mfderiv productModel productModel Ψ p₀ w) =
          mfderiv lineModel lineModel σ p₀.2 (mfderiv productModel lineModel Prod.snd p₀ w) :=
        congr_arg (fun L => L w) (hcomp1.symm.trans hcomp2)
      have hw2 : mfderiv productModel lineModel Prod.snd p₀ w = 0 := by
        rw [mfderiv_snd]; rfl
      rw [h1, hw2, map_zero]
    have hΨ_zero : mfderiv productModel productModel Ψ p₀ w = 0 := by
      have h1' : (mfderiv productModel productModel Ψ p₀ w : Q).1 = 0 := by
        rw [mfderiv_fst] at hfst_zero; exact hfst_zero
      have h2' : (mfderiv productModel productModel Ψ p₀ w : Q).2 = 0 := by
        rw [mfderiv_snd] at hsnd_zero; exact hsnd_zero
      exact Prod.ext h1' h2'
    have hw0 : w = 0 := by
      apply hΨ_inj p₀
      rw [hΨ_zero, map_zero]
    have hdiff0 : v₁ - v₂ = 0 := congr_arg Prod.fst hw0
    exact sub_eq_zero.mp hdiff0
  have hG_eq : ∀ᶠ z in 𝓝[S] z₀, ∀ α β : Fin 3,
      OMA.S_mo_333343.chartCoefficients
        (pullbackProductMetric (productMetric h) Ψ hΨ_sm hΨ_inj) p₀ z α β =
        (∑ p : Fin 2, ∑ q : Fin 2,
          H (Y z) p q *
            (fderivWithin ℝ Y S z (OMA.S_mo_333343.basisVector α) p) *
            (fderivWithin ℝ Y S z (OMA.S_mo_333343.basisVector β) q)) +
        (if α = 2 then deriv σ z.2 else 0) * (if β = 2 then deriv σ z.2 else 0) := by
    filter_upwards [hnhd_src, self_mem_nhdsWithin] with z hz hzS
    intro α β
    dsimp only [OMA.S_mo_333343.chartCoefficients]
    change productBilin h (Ψ (c.symm z))
      (mfderiv productModel productModel Ψ (c.symm z)
        (mfderivWithin 𝓘(ℝ, Q) productModel c.symm S z (OMA.S_mo_333343.basisVector α)))
      (mfderiv productModel productModel Ψ (c.symm z)
        (mfderivWithin 𝓘(ℝ, Q) productModel c.symm S z (OMA.S_mo_333343.basisVector β))) = _
    rw [productBilin_apply_tangent]
    have hc_symm_md : MDifferentiableWithinAt 𝓘(ℝ, Q) productModel c.symm S z :=
      mdifferentiableWithinAt_extChartAt_symm hz.1
    have hmem_chart : Φ (c.symm z) ∈ (chartAt (EuclideanHalfSpace 2) (Φ p₀)).source := by
      simpa [cs] using hz.2
    have huniqM : UniqueMDiffWithinAt 𝓘(ℝ, Q) S z :=
      (productModel.uniqueDiffOn z hzS).uniqueMDiffWithinAt
    have hM_part := hM_part_all z hzS hz.1 hz.2
    have hR_part : ∀ v : Q,
        lineForm (Ψ (c.symm z)).2
          (mfderiv productModel lineModel Prod.snd (Ψ (c.symm z))
            (mfderiv productModel productModel Ψ (c.symm z)
              (mfderivWithin 𝓘(ℝ, Q) productModel c.symm S z v))) =
        deriv σ z.2 * v.2 := by
      intro v
      have h1 := mfderiv_comp (c.symm z) (mdifferentiable_snd (Ψ (c.symm z)))
        (hΨ_sm.mdifferentiable (by simp) (c.symm z))
      have hEq1 : Prod.snd ∘ Ψ = σ ∘ Prod.snd := rfl
      rw [hEq1] at h1
      have h2 := mfderiv_comp_mfderivWithin z
        (((hσ_sm.contMDiff).comp (contMDiff_snd (I := surfaceModel) (J := lineModel))).mdifferentiable (by simp) (c.symm z))
        hc_symm_md huniqM
      have hEq2 : (σ ∘ Prod.snd) ∘ c.symm = (fun w : Q => σ w.2) := by
        funext w; rfl
      have hLHS : mfderiv productModel lineModel Prod.snd (Ψ (c.symm z))
          (mfderiv productModel productModel Ψ (c.symm z)
            (mfderivWithin 𝓘(ℝ, Q) productModel c.symm S z v)) =
          mfderivWithin 𝓘(ℝ, Q) lineModel (fun w : Q => σ w.2) S z v := by
        have ha := congr_arg (fun L => L (mfderivWithin 𝓘(ℝ, Q) productModel c.symm S z v)) h1.symm
        have hb := congr_arg (fun L => L v) h2.symm
        rw [hEq2] at hb
        exact ha.trans hb
      rw [hLHS]
      have hfd_val : fderivWithin ℝ (fun w : Q => σ w.2) S z v = deriv σ z.2 * v.2 := by
        have hcomp := ((hσ_sm.differentiable (by simp) z.2).hasFDerivAt.comp z
          (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ) (p := z))).hasFDerivWithinAt (s := S)
        change fderivWithin ℝ (σ ∘ Prod.snd) S z v = _
        rw [hcomp.fderivWithin (productModel.uniqueDiffOn z hzS), ContinuousLinearMap.comp_apply]
        change fderiv ℝ σ z.2 v.2 = _
        exact fderiv_real_apply (hσ_sm.differentiable (by simp) z.2) v.2
      have hval : mfderivWithin 𝓘(ℝ, Q) lineModel (fun w : Q => σ w.2) S z v = deriv σ z.2 * v.2 := by
        have h1 : mfderivWithin 𝓘(ℝ, Q) lineModel (fun w : Q => σ w.2) S z =
            fderivWithin ℝ (fun w : Q => σ w.2) S z := mfderivWithin_eq_fderivWithin
        exact (congr_arg (fun L => L v) h1).trans hfd_val
      rw [hval]
      exact lineForm_apply _ _
    rw [hM_part, hM_part, hR_part, hR_part]
    congr 1
    · let uα := fderivWithin ℝ Y S z (OMA.S_mo_333343.basisVector α)
      let uβ := fderivWithin ℝ Y S z (OMA.S_mo_333343.basisVector β)
      let symL := (trivializationAt E (TangentSpace surfaceModel) (Φ p₀)).symmL ℝ (Φ (c.symm z))
      have hH_eval : ∀ p q : Fin 2, H (Y z) p q =
          h.inner (Φ (c.symm z)) (symL (EuclideanSpace.single p 1))
            (symL (EuclideanSpace.single q 1)) := by
        intro p q
        dsimp only [H, Y]
        rw [cs.left_inv hz.2, tangent_bilin_triv_apply (Φ p₀) (Φ (c.symm z)) hmem_chart
          (h.inner (Φ (c.symm z)))]
      change h.inner (Φ (c.symm z)) (symL uα) (symL uβ) = _
      rw [E_eq_basis_sum uα, E_eq_basis_sum uβ]
      simp only [Fin.sum_univ_two, hH_eval, map_add, map_smul, add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · have hb : ∀ γ : Fin 3, deriv σ z.2 * (OMA.S_mo_333343.basisVector γ).2 =
          if γ = 2 then deriv σ z.2 else 0 := fun γ => by
        fin_cases γ <;> simp [OMA.S_mo_333343.basisVector]
      rw [hb α, hb β]
  exact christoffel_pullback_block_eq_zero hz₀ hY_sm (hσ' z₀.2) hH_sm hH_symm hY_maps hY_inj
    hH_pos hG_eq i j

/-- The exact product metric `productMetric g` has totally geodesic slices. -/
lemma hasTotallyGeodesicSlices_product {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (g : OMA.S_mo_333343.SurfaceMetric (M := M)) :
    OMA.S_mo_333343.HasTotallyGeodesicSlices (productMetric g) := by
  have hΨ_sm : ContMDiff productModel productModel ∞
      (fun p : M × ℝ => (Prod.fst (p.1, id p.2), id p.2)) := contMDiff_id
  have hΨ_inj : ∀ p : M × ℝ, Function.Injective
      (mfderiv productModel productModel (fun p : M × ℝ => (Prod.fst (p.1, id p.2), id p.2)) p) := by
    intro p
    have hEq : (fun p : M × ℝ => (Prod.fst (p.1, id p.2), id p.2)) = id := rfl
    rw [hEq, mfderiv_id]
    exact Function.injective_id
  have hpb := hasTotallyGeodesicSlices_pullback g Prod.fst id id contMDiff_fst contDiff_id
    contDiff_id (fun _ => by simp) hΨ_sm hΨ_inj
  intro p₀ i j
  have hcoeff : OMA.S_mo_333343.chartCoefficients (productMetric g) p₀ =
      OMA.S_mo_333343.chartCoefficients
        (pullbackProductMetric (productMetric g)
          (fun p : M × ℝ => (Prod.fst (p.1, id p.2), id p.2)) hΨ_sm hΨ_inj) p₀ := by
    funext z α β
    dsimp only [OMA.S_mo_333343.chartCoefficients]
    change productBilin g _ _ _ = productBilin g _
      (mfderiv productModel productModel id _ _) (mfderiv productModel productModel id _ _)
    rw [mfderiv_id]
    rfl
  rw [hcoeff]
  exact hpb p₀ i j

/-! ### Section 2: Boundary characterization, chart transitions, and boundary-defining function `r₀` -/

/-- Any point in the target of an extended half-space chart has nonnegative `0`-th coordinate. -/
lemma extChart_zero_nonneg {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (x₀ x : M) (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    0 ≤ (extChartAt surfaceModel x₀ x) 0 := by
  have hmem : extChartAt surfaceModel x₀ x ∈ Set.range surfaceModel :=
    (extChartAt_target_subset_range x₀) ((extChartAt surfaceModel x₀).map_source (by simpa using hx))
  rw [range_modelWithCornersEuclideanHalfSpace] at hmem
  exact hmem

/-- A point `x` in a half-space chart `chartAt _ x₀` lies on `∂M` iff its `0`-th coordinate is `0`. -/
lemma mem_boundary_iff_extChart_zero {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (x₀ x : M) (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    x ∈ surfaceModel.boundary M ↔ (extChartAt surfaceModel x₀ x) 0 = 0 := by
  have hmem_tgt : extChartAt surfaceModel x₀ x ∈ (extChartAt surfaceModel x₀).target :=
    (extChartAt surfaceModel x₀).map_source (by simpa using hx)
  have hge : 0 ≤ (extChartAt surfaceModel x₀ x) 0 := extChart_zero_nonneg x₀ x hx
  have hint_iff : extChartAt surfaceModel x₀ x ∈ interior (extChartAt surfaceModel x₀).target ↔
      0 < (extChartAt surfaceModel x₀ x) 0 := by
    constructor
    · intro h
      have h1 : extChartAt surfaceModel x₀ x ∈ interior (Set.range surfaceModel) :=
        interior_mono (extChartAt_target_subset_range x₀) h
      rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
      exact h1
    · intro hpos
      have hnhd := extChartAt_target_mem_nhdsWithin_of_mem (I := surfaceModel) hmem_tgt
      rw [mem_nhdsWithin] at hnhd
      obtain ⟨U, hU_open, huU, hU_sub⟩ := hnhd
      have hV_open : IsOpen (U ∩ interior (Set.range surfaceModel)) := hU_open.inter isOpen_interior
      have huV : extChartAt surfaceModel x₀ x ∈ U ∩ interior (Set.range surfaceModel) := by
        refine ⟨huU, ?_⟩
        rw [interior_range_modelWithCornersEuclideanHalfSpace]
        exact hpos
      have hV_sub : U ∩ interior (Set.range surfaceModel) ⊆ (extChartAt surfaceModel x₀).target :=
        fun y hy => hU_sub ⟨hy.1, interior_subset hy.2⟩
      exact mem_interior.mpr ⟨_, hV_sub, hV_open, huV⟩
  have hbdry : x ∈ surfaceModel.boundary M ↔
      extChartAt surfaceModel x₀ x ∉ interior (extChartAt surfaceModel x₀).target := by
    change surfaceModel.IsBoundaryPoint x ↔ _
    rw [← not_iff_not, not_not, ← surfaceModel.isInteriorPoint_iff_not_isBoundaryPoint]
    exact surfaceModel.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ x₀) hx
  rw [hbdry, hint_iff]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- At a boundary point `x ∈ ∂M` lying in the chart `chartAt _ x₀`, the transition derivative
`L = D(extChartAt x₀ ∘ (extChartAt x).symm)` satisfies `(L u) 0 = c * u 0` for some `c > 0`. -/
lemma chart_transition_deriv_boundary {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (x₀ x : M) (hx_mem : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (hx_bdry : x ∈ surfaceModel.boundary M) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : E,
      (fderivWithin ℝ ((extChartAt surfaceModel x₀) ∘ (extChartAt surfaceModel x).symm)
        (Set.range surfaceModel) (extChartAt surfaceModel x x) u) 0 = c * u 0 := by
  let c₀ := extChartAt surfaceModel x₀
  let cx := extChartAt surfaceModel x
  let SE : Set E := Set.range surfaceModel
  let z : E := cx x
  let φ : E → E := c₀ ∘ cx.symm
  let L : E →L[ℝ] E := fderivWithin ℝ φ SE z
  have hz_mem : z ∈ SE := (extChartAt_target_subset_range x) (mem_extChartAt_target x)
  have hz0 : z 0 = 0 := (mem_boundary_iff_extChart_zero x x (mem_chart_source _ x)).mp hx_bdry
  have hmem_inter : z ∈ (cx.symm ≫ c₀).source := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    change cx.symm z ∈ c₀.source
    rw [cx.left_inv (mem_extChartAt_source x)]
    simpa [c₀] using hx_mem
  have hφ_sm : ContDiffWithinAt ℝ ∞ φ SE z :=
    contDiffWithinAt_ext_coord_change (I := surfaceModel) x₀ x hmem_inter
  have hφ_fd : HasFDerivWithinAt φ L SE z :=
    (hφ_sm.differentiableWithinAt (by simp)).hasFDerivWithinAt
  -- Open neighborhood of `z` inside `cx.target` mapped into `c₀.source`
  have hU_nhd : (cx.symm ≫ c₀).source ∈ 𝓝[SE] z := by
    have h1 : cx.target ∈ 𝓝[SE] z := extChartAt_target_mem_nhdsWithin x
    have hc_cont : ContinuousWithinAt cx.symm SE z :=
      ((continuousOn_extChartAt_symm x).continuousWithinAt (mem_extChartAt_target x)).mono_of_mem_nhdsWithin h1
    have h2 : cx.symm ⁻¹' c₀.source ∈ 𝓝[SE] z := by
      refine hc_cont.preimage_mem_nhdsWithin ?_
      rw [cx.left_inv (mem_extChartAt_source x)]
      exact (isOpen_extChartAt_source x₀).mem_nhds (by simpa [c₀] using hx_mem)
    exact inter_mem h1 h2
  rw [mem_nhdsWithin] at hU_nhd
  obtain ⟨U, hU_open, hzU, hU_sub⟩ := hU_nhd
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
  -- Step 1: `(L e₁) 0 = 0` because `t ↦ (φ (z + t • e₁)) 0` is identically `0` on `(-δ, δ)`
  have hLe1 : (L (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 = 0 := by
    let γ : ℝ → E := fun t => z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hγ_maps : MapsTo γ (Set.Ioo (-δ) δ) SE := by
      intro t _
      change γ t ∈ Set.range surfaceModel
      rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0
      simp [hz0]
    have hγ_zero : ∀ t ∈ Set.Ioo (-δ) δ, (φ (γ t)) 0 = 0 := by
      intro t ht
      have hdist : dist (γ t) z < δ := by
        rw [dist_eq_norm]
        have hsub : γ t - z = t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by simp [γ]
        rw [hsub, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
        exact abs_lt.mpr ⟨ht.1, ht.2⟩
      have hmem : γ t ∈ (cx.symm ≫ c₀).source := hU_sub ⟨hball hdist, hγ_maps ht⟩
      have hy_bdry : cx.symm (γ t) ∈ surfaceModel.boundary M := by
        have hsrc : cx.symm (γ t) ∈ (chartAt (EuclideanHalfSpace 2) x).source := by
          simpa [cx] using cx.map_target hmem.1
        rw [mem_boundary_iff_extChart_zero x (cx.symm (γ t)) hsrc, cx.right_inv hmem.1]
        change (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0
        simp [hz0]
      have hy_src0 : cx.symm (γ t) ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
        simpa [c₀] using hmem.2
      exact (mem_boundary_iff_extChart_zero x₀ (cx.symm (γ t)) hy_src0).mp hy_bdry
    have hγ_fd : HasFDerivAt γ
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := by
      have h1 : HasFDerivAt (fun t : ℝ => t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 :=
        (hasFDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      exact h1.const_add z
    have hγ0_eq : γ 0 = z := by simp [γ]
    have hcomp_fd : HasFDerivWithinAt (fun t => (φ (γ t)) 0)
        (((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).comp L).comp
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) (Set.Ioo (-δ) δ) 0 := by
      have h1 : HasFDerivWithinAt (fun u => (φ u) 0)
          ((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).comp L) SE (γ 0) := by
        rw [hγ0_eq]
        exact (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt z hφ_fd
      exact h1.comp 0 hγ_fd.hasFDerivWithinAt hγ_maps
    have hconst_fd : HasFDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) (Set.Ioo (-δ) δ) 0 :=
      hasFDerivWithinAt_const (0 : ℝ) (0 : ℝ) (Set.Ioo (-δ) δ)
    have heq_fd : HasFDerivWithinAt (fun t => (φ (γ t)) 0) 0 (Set.Ioo (-δ) δ) 0 :=
      hconst_fd.congr hγ_zero (hγ_zero 0 ⟨by linarith, hδ_pos⟩)
    have huniq0 : UniqueDiffWithinAt ℝ (Set.Ioo (-δ) δ) 0 :=
      isOpen_Ioo.uniqueDiffWithinAt ⟨by linarith, hδ_pos⟩
    have hfd_eq := (hcomp_fd.fderivWithin huniq0).symm.trans (heq_fd.fderivWithin huniq0)
    have h1 := congr_arg (fun f : ℝ →L[ℝ] ℝ => f 1) hfd_eq
    simpa using h1
  -- Step 2: `0 ≤ (L e₀) 0` because `t ↦ (φ (z + t • e₀)) 0 ≥ 0` for `t ∈ [0, δ)` and `= 0` at `t = 0`
  have hLe0_nonneg : 0 ≤ (L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 := by
    let γ : ℝ → E := fun t => z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hγ_maps : MapsTo γ (Set.Ico 0 δ) SE := by
      intro t ht
      change γ t ∈ Set.range surfaceModel
      rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
      simp [hz0, ht.1]
    have hγ_nonneg : ∀ t ∈ Set.Ico 0 δ, 0 ≤ (φ (γ t)) 0 := by
      intro t ht
      have hdist : dist (γ t) z < δ := by
        rw [dist_eq_norm]
        have hsub : γ t - z = t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by simp [γ]
        rw [hsub, norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_one, mul_one]
        exact ht.2
      have hmem : γ t ∈ (cx.symm ≫ c₀).source := hU_sub ⟨hball hdist, hγ_maps ht⟩
      have hy_src0 : cx.symm (γ t) ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
        simpa [c₀] using hmem.2
      exact extChart_zero_nonneg x₀ (cx.symm (γ t)) hy_src0
    have hγ0 : (φ (γ 0)) 0 = 0 := by
      have h0 : γ 0 = z := by simp [γ]
      rw [h0]
      change (c₀ (cx.symm z)) 0 = 0
      rw [cx.left_inv (mem_extChartAt_source x)]
      exact (mem_boundary_iff_extChart_zero x₀ x hx_mem).mp hx_bdry
    have hγ_fd : HasFDerivAt γ
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add z
    have hγ0_eq : γ 0 = z := by simp [γ]
    have hcomp_fd : HasFDerivWithinAt (fun t => (φ (γ t)) 0)
        (((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).comp L).comp
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) (Set.Ico 0 δ) 0 := by
      have h1 : HasFDerivWithinAt (fun u => (φ u) 0)
          ((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).comp L) SE (γ 0) := by
        rw [hγ0_eq]
        exact (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt z hφ_fd
      exact h1.comp 0 hγ_fd.hasFDerivWithinAt hγ_maps
    have hcomp_deriv : HasDerivWithinAt (fun t => (φ (γ t)) 0)
        ((L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0) (Set.Ioi 0) 0 := by
      have h1 := (hcomp_fd.mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hδ_pos)).hasDerivWithinAt
      simpa using h1
    have hlim : Tendsto (fun t : ℝ => t⁻¹ * ((φ (γ t)) 0 - (φ (γ 0)) 0)) (𝓝[>] 0)
        (𝓝 ((L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hcomp_deriv
      have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
        ext t; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
        intro ht; exact ne_of_gt ht
      rw [hset] at h1
      have hslope_eq : slope (fun t => (φ (γ t)) 0) 0 =
          fun t : ℝ => t⁻¹ * ((φ (γ t)) 0 - (φ (γ 0)) 0) := by
        funext t
        rw [slope_def_field, sub_zero, div_eq_inv_mul]
      rwa [hslope_eq] at h1
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    rw [hγ0, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht.1)) (hγ_nonneg t ⟨le_of_lt ht.1, ht.2⟩)
  -- Step 3: `L` is surjective (its right inverse is the reverse transition derivative), so `(L e₀) 0 ≠ 0`
  have hLe0_ne : (L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 ≠ 0 := by
    intro h0
    have hL_zero : ∀ u : E, (L u) 0 = 0 := fun u => by
      rw [E_eq_basis_sum u, map_add, map_smul, map_smul]
      simp [h0, hLe1]
    let ψ : E → E := cx ∘ c₀.symm
    have hmem_rev : c₀ x ∈ (c₀.symm ≫ cx).source := by
      refine ⟨c₀.map_source (by simpa [c₀] using hx_mem), ?_⟩
      change c₀.symm (c₀ x) ∈ cx.source
      rw [c₀.left_inv (by simpa [c₀] using hx_mem)]
      exact mem_extChartAt_source x
    have hψ_fd : HasFDerivWithinAt ψ (fderivWithin ℝ ψ SE (c₀ x)) SE (c₀ x) :=
      ((contDiffWithinAt_ext_coord_change (I := surfaceModel) (n := ∞) x x₀ hmem_rev).differentiableWithinAt
        (by simp)).hasFDerivWithinAt
    have hφz : φ z = c₀ x := by
      change c₀ (cx.symm (cx x)) = c₀ x
      rw [cx.left_inv (mem_extChartAt_source x)]
    have hrev_nhd : (c₀.symm ≫ cx).source ∈ 𝓝[SE] (c₀ x) := by
      have h1 : c₀.target ∈ 𝓝[SE] (c₀ x) :=
        extChartAt_target_mem_nhdsWithin' (I := surfaceModel) (by simpa [c₀] using hx_mem)
      have hc0_cont : ContinuousWithinAt c₀.symm SE (c₀ x) :=
        ((continuousOn_extChartAt_symm x₀).continuousWithinAt
          (c₀.map_source (by simpa [c₀] using hx_mem))).mono_of_mem_nhdsWithin h1
      have h2 : c₀.symm ⁻¹' cx.source ∈ 𝓝[SE] (c₀ x) := by
        refine hc0_cont.preimage_mem_nhdsWithin ?_
        rw [c₀.left_inv (by simpa [c₀] using hx_mem)]
        exact (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
      exact inter_mem h1 h2
    have hcomp_id : (φ ∘ ψ) =ᶠ[𝓝[SE] (c₀ x)] id := by
      filter_upwards [hrev_nhd] with u hu
      have hu2 : c₀.symm u ∈ cx.source := hu.2
      change c₀ (cx.symm (cx (c₀.symm u))) = u
      rw [cx.left_inv hu2, c₀.right_inv hu.1]
    have hψ_maps : ∀ᶠ u in 𝓝[SE] (c₀ x), ψ u ∈ SE := by
      filter_upwards [hrev_nhd] with u hu
      exact (extChartAt_target_subset_range x) (cx.map_source hu.2)
    let T := SE ∩ ψ ⁻¹' SE
    have hT_nhd : T ∈ 𝓝[SE] (c₀ x) := inter_mem self_mem_nhdsWithin hψ_maps
    have hcomp_fd : HasFDerivWithinAt (φ ∘ ψ) (L.comp (fderivWithin ℝ ψ SE (c₀ x))) SE (c₀ x) := by
      have h1 : HasFDerivWithinAt φ L SE (ψ (c₀ x)) := by
        have hψ0 : ψ (c₀ x) = z := by
          change cx (c₀.symm (c₀ x)) = cx x
          rw [c₀.left_inv (by simpa [c₀] using hx_mem)]
        rwa [hψ0]
      exact (h1.comp (c₀ x) (hψ_fd.mono inter_subset_left) (fun u hu => hu.2)).mono_of_mem_nhdsWithin hT_nhd
    have hc0x_mem : c₀ x ∈ SE :=
      (extChartAt_target_subset_range x₀) (c₀.map_source (by simpa [c₀] using hx_mem))
    have huniq := surfaceModel.uniqueDiffOn (c₀ x) hc0x_mem
    have hid_fd : HasFDerivWithinAt (φ ∘ ψ) (ContinuousLinearMap.id ℝ E) SE (c₀ x) :=
      (hasFDerivWithinAt_id (c₀ x) SE).congr_of_eventuallyEq hcomp_id
        (hcomp_id.self_of_nhdsWithin hc0x_mem)
    have hLL : L.comp (fderivWithin ℝ ψ SE (c₀ x)) = ContinuousLinearMap.id ℝ E :=
      (hcomp_fd.fderivWithin huniq).symm.trans (hid_fd.fderivWithin huniq)
    have hcontra := congr_arg (fun f : E →L[ℝ] E => (f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0) hLL
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL_zero,
      PiLp.single_apply, ite_true] at hcontra
    exact zero_ne_one hcontra
  refine ⟨(L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0,
    lt_of_le_of_ne hLe0_nonneg (Ne.symm hLe0_ne), fun u => ?_⟩
  have hsum := E_eq_basis_sum u
  change (L u) 0 = _
  conv_lhs => rw [hsum]
  rw [map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, hLe1, smul_eq_mul]
  ring

/-- Existence of a global smooth boundary-defining function `r₀ : M → [0, ∞)` with
`r₀ x = 0 ↔ x ∈ ∂M` and strictly positive inward boundary derivative `dr r₀ x u = c_x * u 0`. -/
lemma exists_boundary_defining_function {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M] :
    ∃ r₀ : M → ℝ,
      ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀ ∧
      (∀ x, 0 ≤ r₀ x) ∧
      (∀ x, r₀ x = 0 ↔ x ∈ surfaceModel.boundary M) ∧
      (∀ x ∈ surfaceModel.boundary M,
        ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr r₀ x u = c_x * u 0) := by
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := surfaceModel.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source surfaceModel M
  let g_loc : M → M → ℝ := fun i x => (extChartAt surfaceModel i x) 0
  let r₀ : M → ℝ := fun x => ∑ᶠ i : M, ρ i x * g_loc i x
  have hg_sm : ∀ i : M, ContMDiffOn surfaceModel 𝓘(ℝ, ℝ) ∞ (g_loc i)
      (chartAt (EuclideanHalfSpace 2) i).source := by
    intro i
    have h1 : ContMDiffOn surfaceModel 𝓘(ℝ, E) ∞ (extChartAt surfaceModel i)
        (chartAt (EuclideanHalfSpace 2) i).source := by
      simpa [extChartAt_source] using contMDiffOn_extChartAt (I := surfaceModel) (x := i)
    exact ((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).contDiff.contMDiff).comp_contMDiffOn h1
  have hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀ := by
    have h := hρ.contMDiff_finsum_smul (fun i => (chartAt (EuclideanHalfSpace 2) i).open_source) hg_sm
    simpa [r₀, smul_eq_mul] using h
  have hr₀_nonneg : ∀ x, 0 ≤ r₀ x := by
    intro x
    have hsum_eq : r₀ x = ∑ i ∈ ρ.finsupport x, ρ i x * g_loc i x := by
      simpa [smul_eq_mul] using (ρ.sum_finsupport_smul_eq_finsum x (fun i y => g_loc i y)).symm
    rw [hsum_eq]
    refine Finset.sum_nonneg fun i hi => ?_
    have hmem : x ∈ (chartAt (EuclideanHalfSpace 2) i).source :=
      hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))
    exact mul_nonneg (ρ.nonneg i x) (extChart_zero_nonneg i x hmem)
  have hr₀_zero : ∀ x, r₀ x = 0 ↔ x ∈ surfaceModel.boundary M := by
    intro x
    have hsum_eq : r₀ x = ∑ i ∈ ρ.finsupport x, ρ i x * g_loc i x := by
      simpa [smul_eq_mul] using (ρ.sum_finsupport_smul_eq_finsum x (fun i y => g_loc i y)).symm
    rw [hsum_eq]
    have hne : (ρ.finsupport x).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := ρ.sum_finsupport x (mem_univ x)
      rw [hempty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    constructor
    · intro h0
      obtain ⟨i, hi⟩ := hne
      have hterm0 : ρ i x * g_loc i x = 0 := by
        have hle := Finset.single_le_sum (f := fun j => ρ j x * g_loc j x)
          (fun j hj => mul_nonneg (ρ.nonneg j x)
            (extChart_zero_nonneg j x (hρ j (subset_closure ((ρ.mem_finsupport x).mp hj))))) hi
        have hge := mul_nonneg (ρ.nonneg i x)
          (extChart_zero_nonneg i x (hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))))
        linarith
      have hρi_ne : ρ i x ≠ 0 := (ρ.mem_finsupport x).mp hi
      have hgi0 : g_loc i x = 0 := (mul_eq_zero.mp hterm0).resolve_left hρi_ne
      have hmem : x ∈ (chartAt (EuclideanHalfSpace 2) i).source :=
        hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))
      exact (mem_boundary_iff_extChart_zero i x hmem).mpr hgi0
    · intro hbdry
      refine Finset.sum_eq_zero fun i hi => ?_
      have hmem : x ∈ (chartAt (EuclideanHalfSpace 2) i).source :=
        hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))
      dsimp only [g_loc]
      rw [(mem_boundary_iff_extChart_zero i x hmem).mp hbdry, mul_zero]
  have hr₀_bdry : ∀ x ∈ surfaceModel.boundary M,
      ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr r₀ x u = c_x * u 0 := by
    intro x hx
    let F : Finset M := ρ.fintsupport x
    let cx := extChartAt surfaceModel x
    let SE : Set E := Set.range surfaceModel
    have hcx_mem : cx x ∈ SE := (extChartAt_target_subset_range x) (mem_extChartAt_target x)
    -- Near `x`, `r₀ y = ∑ i ∈ F, ρ i y * g_loc i y`
    have hev_sum : r₀ =ᶠ[𝓝 x] (fun y => ∑ i ∈ F, ρ i y * g_loc i y) := by
      filter_upwards [ρ.eventually_finsupport_subset x] with y hy
      have h1 : r₀ y = ∑ i ∈ ρ.finsupport y, ρ i y * g_loc i y := by
        simpa [smul_eq_mul] using (ρ.sum_finsupport_smul_eq_finsum y (fun i z => g_loc i z)).symm
      rw [h1]
      refine Finset.sum_subset hy fun i _ hi => ?_
      have h0 : ρ i y = 0 := by
        rw [ρ.mem_finsupport] at hi
        simpa [Function.mem_support] using hi
      rw [h0, zero_mul]
    -- For each `i ∈ F`, `x ∈ U_i` so `g_loc i x = 0` and `dg_loc i x u = c_i * u 0` with `c_i > 0`
    have hmemF : ∀ i ∈ F, x ∈ (chartAt (EuclideanHalfSpace 2) i).source := fun i hi =>
      hρ i ((ρ.mem_fintsupport_iff x i).mp hi)
    have hc_exists : ∀ i ∈ F, ∃ c_i : ℝ, 0 < c_i ∧
        HasFDerivWithinAt (fun z : E => g_loc i (cx.symm z))
          (c_i • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)) SE (cx x) := by
      intro i hi
      obtain ⟨c_i, hc_i_pos, hc_i⟩ := chart_transition_deriv_boundary i x (hmemF i hi) hx
      refine ⟨c_i, hc_i_pos, ?_⟩
      have hmem_inter : cx x ∈ (cx.symm ≫ extChartAt surfaceModel i).source := by
        refine ⟨mem_extChartAt_target x, ?_⟩
        change cx.symm (cx x) ∈ (extChartAt surfaceModel i).source
        rw [cx.left_inv (mem_extChartAt_source x)]
        simpa using hmemF i hi
      have hφ_fd : HasFDerivWithinAt ((extChartAt surfaceModel i) ∘ cx.symm)
          (fderivWithin ℝ ((extChartAt surfaceModel i) ∘ cx.symm) SE (cx x)) SE (cx x) :=
        ((contDiffWithinAt_ext_coord_change (I := surfaceModel) (n := ∞) i x hmem_inter).differentiableWithinAt
          (by simp)).hasFDerivWithinAt
      have hproj_fd := (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
        (cx x) hφ_fd
      have hclm_eq : (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).comp
          (fderivWithin ℝ ((extChartAt surfaceModel i) ∘ cx.symm) SE (cx x)) =
          c_i • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) := by
        apply ContinuousLinearMap.ext; intro u
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        exact hc_i u
      rwa [hclm_eq] at hproj_fd
    choose c_fun hc_pos hc_fd using hc_exists
    -- Product rule in chart `cx`: since `g_loc i x = 0`, `D(ρ i * g_loc i) = ρ i x • D(g_loc i)`!
    have hterm_fd : ∀ i (hi : i ∈ F),
        HasFDerivWithinAt (fun z : E => ρ i (cx.symm z) * g_loc i (cx.symm z))
          ((ρ i x * c_fun i hi) • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)) SE (cx x) := by
      intro i hi
      have hρi_fd : DifferentiableWithinAt ℝ (fun z : E => ρ i (cx.symm z)) SE (cx x) :=
        ((contMDiffAt_iff.mp ((ρ i).contMDiff x)).2).differentiableWithinAt (by simp)
      have hgi0 : g_loc i (cx.symm (cx x)) = 0 := by
        rw [cx.left_inv (mem_extChartAt_source x)]
        exact (mem_boundary_iff_extChart_zero i x (hmemF i hi)).mp hx
      have hρix : ρ i (cx.symm (cx x)) = ρ i x := by
        rw [cx.left_inv (mem_extChartAt_source x)]
      have hmul := hρi_fd.hasFDerivWithinAt.fun_mul (hc_fd i hi)
      rw [hgi0, hρix, zero_smul, add_zero, smul_smul] at hmul
      exact hmul
    -- Sum over `F`
    let c_x : ℝ := ∑ i ∈ F.attach, ρ i.1 x * c_fun i.1 i.2
    have hcx_pos : 0 < c_x := by
      have hsum1 : ∑ i ∈ F.attach, ρ i.1 x = 1 := by
        rw [Finset.sum_attach (f := fun i => ρ i x)]
        exact ρ.sum_finsupport' x (mem_univ x) (ρ.finsupport_subset_fintsupport x)
      have hex : ∃ i ∈ F.attach, 0 < ρ i.1 x := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i ∈ F.attach, ρ i.1 x = 0 :=
          Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (ρ.nonneg i.1 x)
        linarith
      obtain ⟨i₀, hi₀, hρ_pos⟩ := hex
      have hle := Finset.single_le_sum (f := fun i : {j // j ∈ F} => ρ i.1 x * c_fun i.1 i.2)
        (fun i _ => mul_nonneg (ρ.nonneg i.1 x) (le_of_lt (hc_pos i.1 i.2))) hi₀
      have hpos0 : 0 < ρ i₀.1 x * c_fun i₀.1 i₀.2 := mul_pos hρ_pos (hc_pos i₀.1 i₀.2)
      linarith
    have hsum_fd : HasFDerivWithinAt (fun z : E => ∑ i ∈ F.attach, ρ i.1 (cx.symm z) * g_loc i.1 (cx.symm z))
        (c_x • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)) SE (cx x) := by
      have hind : ∀ (S : Finset {j // j ∈ F}),
          HasFDerivWithinAt (fun z : E => ∑ i ∈ S, ρ i.1 (cx.symm z) * g_loc i.1 (cx.symm z))
            ((∑ i ∈ S, ρ i.1 x * c_fun i.1 i.2) • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ))
            SE (cx x) := by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          simpa using hasFDerivWithinAt_const (0 : ℝ) (cx x) SE
        | cons a s ha ih =>
          simp only [Finset.sum_cons, add_smul]
          exact (hterm_fd a.1 a.2).fun_add ih
      exact hind F.attach
    have hev_chart : (r₀ ∘ cx.symm) =ᶠ[𝓝[SE] (cx x)]
        (fun z : E => ∑ i ∈ F.attach, ρ i.1 (cx.symm z) * g_loc i.1 (cx.symm z)) := by
      have hc_cont : ContinuousWithinAt cx.symm SE (cx x) :=
        ((continuousOn_extChartAt_symm x).continuousWithinAt (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin x)
      have hpre := hc_cont.preimage_mem_nhdsWithin (by rw [cx.left_inv (mem_extChartAt_source x)]; exact hev_sum)
      filter_upwards [hpre] with z hz
      change r₀ (cx.symm z) = _
      rw [hz, Finset.sum_attach (f := fun i => ρ i (cx.symm z) * g_loc i (cx.symm z))]
    have hr₀_fd : HasFDerivWithinAt (r₀ ∘ cx.symm)
        (c_x • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)) SE (cx x) :=
      hsum_fd.congr_of_eventuallyEq hev_chart (hev_chart.self_of_nhdsWithin hcx_mem)
    refine ⟨c_x, hcx_pos, fun u => ?_⟩
    have hmd_r₀ : MDifferentiableAt surfaceModel 𝓘(ℝ, ℝ) r₀ x := hr₀_sm.mdifferentiable (by simp) x
    have hdef : mfderiv surfaceModel 𝓘(ℝ, ℝ) r₀ x = fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x) := by
      simp only [mfderiv, hmd_r₀, ↓reduceIte]; rfl
    have hdef_u : mfderiv surfaceModel 𝓘(ℝ, ℝ) r₀ x u =
        fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x) u := congr_arg (fun L => L u) hdef
    change lineForm (r₀ x) (mfderiv surfaceModel 𝓘(ℝ, ℝ) r₀ x u) = c_x * u 0
    rw [hdef_u, lineForm_apply, hr₀_fd.fderivWithin (surfaceModel.uniqueDiffOn (cx x) hcx_mem)]
    simp [smul_eq_mul]
  exact ⟨r₀, hr₀_sm, hr₀_nonneg, hr₀_zero, hr₀_bdry⟩

/-! ### Section 3a: Conformal metric with unit normal for `r` on a closed subset `K₀ ⊆ U₁` -/

/-- Explicit 2×2 dual norm squared and Riesz representative for a positive-definite symmetric
bilinear form on `E = EuclideanSpace ℝ (Fin 2)`. -/
def dualNormSq2 (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) : ℝ :=
  let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let a := B e0 e0
  let b := B e0 e1
  let d := B e1 e1
  let α0 := ℓ e0
  let α1 := ℓ e1
  (d * α0 ^ 2 - 2 * b * α0 * α1 + a * α1 ^ 2) / (a * d - b ^ 2)

lemma posDef2_det_pos (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ u v, B u v = B v u)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) :
    let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    0 < B e0 e0 * B e1 e1 - (B e0 e1) ^ 2 := by
  intro e0 e1
  have he1_ne : e1 ≠ 0 := by
    intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 1; simp [e1] at this
  have hd_pos : 0 < B e1 e1 := hpos e1 he1_ne
  let v : E := B e1 e1 • e0 - B e0 e1 • e1
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [v, e0, e1] at this
    linarith
  have hv_pos : 0 < B v v := hpos v hv_ne
  have hcalc : B v v = B e1 e1 * (B e0 e0 * B e1 e1 - (B e0 e1) ^ 2) := by
    dsimp only [v]
    simp only [map_sub, map_smul, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hsymm e1 e0]
    ring
  rw [hcalc] at hv_pos
  nlinarith

lemma exists_riesz_rep2 (B : E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ)
    (hsymm : ∀ u v, B u v = B v u)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) :
    ∃ v : E, (∀ u : E, B v u = ℓ u) ∧ B v v = dualNormSq2 B ℓ := by
  let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let a := B e0 e0
  let b := B e0 e1
  let d := B e1 e1
  let det := a * d - b ^ 2
  have hdet_pos : 0 < det := posDef2_det_pos B hsymm hpos
  let α0 := ℓ e0
  let α1 := ℓ e1
  let v : E := ((d * α0 - b * α1) / det) • e0 + ((a * α1 - b * α0) / det) • e1
  have hve0 : B v e0 = α0 := by
    dsimp only [v]
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hsymm e1 e0]
    change (d * α0 - b * α1) / det * a + (a * α1 - b * α0) / det * b = α0
    field_simp [ne_of_gt hdet_pos]
    dsimp only [det]; ring
  have hve1 : B v e1 = α1 := by
    dsimp only [v]
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change (d * α0 - b * α1) / det * b + (a * α1 - b * α0) / det * d = α1
    field_simp [ne_of_gt hdet_pos]
    dsimp only [det]; ring
  have hvu : ∀ u : E, B v u = ℓ u := fun u => by
    rw [E_eq_basis_sum u]
    simp only [map_add, map_smul, smul_eq_mul]
    change u 0 * B v e0 + u 1 * B v e1 = u 0 * ℓ e0 + u 1 * ℓ e1
    rw [hve0, hve1]
  refine ⟨v, hvu, ?_⟩
  rw [hvu v]
  dsimp only [v, dualNormSq2]
  simp only [map_add, map_smul, smul_eq_mul]
  change (d * α0 - b * α1) / det * α0 + (a * α1 - b * α0) / det * α1 =
    (d * α0 ^ 2 - 2 * b * α0 * α1 + a * α1 ^ 2) / det
  field_simp [ne_of_gt hdet_pos]
  ring

/-- Given a smooth `r : M → ℝ`, an open set `U₁` where `dr r ≠ 0`, and a closed subset `K₀ ⊆ U₁`,
there exists a conformal metric `h = ψ • g` with unit `h`-normal `ν` for `r` on `K₀`. -/
lemma conformal_unit_normal_metric {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M]
    (g : OMA.S_mo_333343.SurfaceMetric (M := M))
    (r : M → ℝ) (hr_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r)
    (U₁ K₀ : Set M) (hU₁_open : IsOpen U₁) (hK₀_closed : IsClosed K₀) (hsub : K₀ ⊆ U₁)
    (hdr_ne : ∀ x ∈ U₁, dr r x ≠ 0) :
    ∃ h : OMA.S_mo_333343.SurfaceMetric (M := M),
      ∀ x ∈ K₀, ∃ ν : TangentSpace surfaceModel x,
        h.inner x ν ν = 1 ∧ ∀ u : TangentSpace surfaceModel x, h.inner x ν u = -(dr r x u) := by
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := surfaceModel.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  -- Canonical coordinate-independent dual norm squared of `dr r x` w.r.t. `g.inner x`
  let trivB : ∀ x : M, E →L[ℝ] E →L[ℝ] ℝ := fun x =>
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
      x ⟨x, g.inner x⟩).2
  let trivL : ∀ x : M, E →L[ℝ] ℝ := fun x =>
    (dr r x).comp ((trivializationAt E (TangentSpace surfaceModel) x).symmL ℝ x)
  let Nsq : M → ℝ := fun x => dualNormSq2 (trivB x) (trivL x)
  -- Coordinate independence: for any base chart `x₀` containing `x`, `Nsq x` equals `dualNormSq2`
  -- computed in the `x₀`-trivialization!
  have hNsq_indep : ∀ x₀ x : M, x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source →
      Nsq x = dualNormSq2
        (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
          x₀ ⟨x, g.inner x⟩).2
        ((dr r x).comp ((trivializationAt E (TangentSpace surfaceModel) x₀).symmL ℝ x)) := by
    intro x₀ x hx
    let sym_x := (trivializationAt E (TangentSpace surfaceModel) x).symmL ℝ x
    let sym_x₀ := (trivializationAt E (TangentSpace surfaceModel) x₀).symmL ℝ x
    let B₁ := trivB x
    let L₁ := trivL x
    let B₂ := (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
      x₀ ⟨x, g.inner x⟩).2
    let L₂ := (dr r x).comp sym_x₀
    have hB_eq : ∀ (y₀ : M) (hy : x ∈ (chartAt (EuclideanHalfSpace 2) y₀).source) (u v : E),
        (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
          y₀ ⟨x, g.inner x⟩).2 u v =
        g.inner x ((trivializationAt E (TangentSpace surfaceModel) y₀).symmL ℝ x u)
          ((trivializationAt E (TangentSpace surfaceModel) y₀).symmL ℝ x v) :=
      fun y₀ hy u v => tangent_bilin_triv_apply y₀ x hy (g.inner x) u v
    have hsym_inj : ∀ (y₀ : M) (hy : x ∈ (chartAt (EuclideanHalfSpace 2) y₀).source),
        Function.Injective ((trivializationAt E (TangentSpace surfaceModel) y₀).symmL ℝ x) := by
      intro y₀ hy u₁ u₂ hu
      have h1 := (trivializationAt E (TangentSpace surfaceModel) y₀).continuousLinearMapAt_symmL
        (R := ℝ) hy u₁
      have h2 := (trivializationAt E (TangentSpace surfaceModel) y₀).continuousLinearMapAt_symmL
        (R := ℝ) hy u₂
      rw [← h1, ← h2, hu]
    have hsym_surj : ∀ (y₀ : M) (hy : x ∈ (chartAt (EuclideanHalfSpace 2) y₀).source),
        Function.Surjective ((trivializationAt E (TangentSpace surfaceModel) y₀).symmL ℝ x) := by
      intro y₀ hy w
      exact ⟨(trivializationAt E (TangentSpace surfaceModel) y₀).continuousLinearMapAt ℝ x w,
        (trivializationAt E (TangentSpace surfaceModel) y₀).symmL_continuousLinearMapAt (R := ℝ) hy w⟩
    obtain ⟨v₁, hv₁_rep, hv₁_norm⟩ := exists_riesz_rep2 B₁ L₁
      (fun u v => by rw [hB_eq x (mem_chart_source _ x), hB_eq x (mem_chart_source _ x), g.symm])
      (fun u hu => by
        rw [hB_eq x (mem_chart_source _ x)]
        refine g.pos x _ (fun h0 => hu (hsym_inj x (mem_chart_source _ x) (by simpa using h0))))
    obtain ⟨v₂, hv₂_rep, hv₂_norm⟩ := exists_riesz_rep2 B₂ L₂
      (fun u v => by rw [hB_eq x₀ hx, hB_eq x₀ hx, g.symm])
      (fun u hu => by
        rw [hB_eq x₀ hx]
        refine g.pos x _ (fun h0 => hu (hsym_inj x₀ hx (by simpa using h0))))
    -- Both `sym_x v₁` and `sym_x₀ v₂` represent `dr r x` in `TangentSpace surfaceModel x`, so they are equal!
    have hrep_eq : sym_x v₁ = sym_x₀ v₂ := by
      by_contra hne
      have hpos := g.pos x (sym_x v₁ - sym_x₀ v₂) (sub_ne_zero.mpr hne)
      have hrep1 : ∀ w : TangentSpace surfaceModel x, g.inner x (sym_x v₁) w = dr r x w := by
        intro w
        obtain ⟨u, rfl⟩ := hsym_surj x (mem_chart_source _ x) w
        have := hv₁_rep u
        rwa [hB_eq x (mem_chart_source _ x)] at this
      have hrep2 : ∀ w : TangentSpace surfaceModel x, g.inner x (sym_x₀ v₂) w = dr r x w := by
        intro w
        obtain ⟨u, rfl⟩ := hsym_surj x₀ hx w
        have := hv₂_rep u
        rwa [hB_eq x₀ hx] at this
      have h0 : g.inner x (sym_x v₁ - sym_x₀ v₂) (sym_x v₁ - sym_x₀ v₂) = 0 := by
        simp only [map_sub, sub_apply, hrep1, hrep2, sub_self]
      linarith
    change dualNormSq2 B₁ L₁ = dualNormSq2 B₂ L₂
    rw [← hv₁_norm, ← hv₂_norm, hB_eq x (mem_chart_source _ x), hB_eq x₀ hx, hrep_eq]
  -- Smoothness of `Nsq` on `M`
  have hNsq_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ Nsq := by
    intro x₀
    let c₀ := extChartAt surfaceModel x₀
    let SE : Set E := Set.range surfaceModel
    let B_loc : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun x =>
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y => TangentSpace surfaceModel y →L[ℝ] TangentSpace surfaceModel y →L[ℝ] ℝ)
        x₀ ⟨x, g.inner x⟩).2
    let L_loc : M → (E →L[ℝ] ℝ) := fun x =>
      (dr r x).comp ((trivializationAt E (TangentSpace surfaceModel) x₀).symmL ℝ x)
    have hB_sm : ContMDiffAt surfaceModel 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B_loc x₀ :=
      (contMDiffAt_bilin_section g.inner x₀).mp (g.contMDiff x₀)
    have hL_sm : ContMDiffAt surfaceModel 𝓘(ℝ, E →L[ℝ] ℝ) ∞ L_loc x₀ := by
      have hD : ContMDiffAt surfaceModel 𝓘(ℝ, E →L[ℝ] ℝ) ∞
          (inTangentCoordinates surfaceModel 𝓘(ℝ, ℝ) id r (mfderiv surfaceModel 𝓘(ℝ, ℝ) r) x₀) x₀ :=
        (hr_sm x₀).mfderiv_const (m := ∞) (by simp)
      refine hD.congr_of_eventuallyEq ?_
      filter_upwards with x
      apply ContinuousLinearMap.ext; intro u
      dsimp only [L_loc, dr, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, lineForm]
      rw [TangentBundle.continuousLinearMapAt_model_space,
        TangentBundle.continuousLinearMapAt_model_space]
      rfl
    let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hsm_a : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => B_loc x e0 e0) x₀ :=
      (hB_sm.clm_apply contMDiffAt_const).clm_apply contMDiffAt_const
    have hsm_b : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => B_loc x e0 e1) x₀ :=
      (hB_sm.clm_apply contMDiffAt_const).clm_apply contMDiffAt_const
    have hsm_d : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => B_loc x e1 e1) x₀ :=
      (hB_sm.clm_apply contMDiffAt_const).clm_apply contMDiffAt_const
    have hsm_α0 : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => L_loc x e0) x₀ :=
      hL_sm.clm_apply contMDiffAt_const
    have hsm_α1 : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => L_loc x e1) x₀ :=
      hL_sm.clm_apply contMDiffAt_const
    have hdet_ne : B_loc x₀ e0 e0 * B_loc x₀ e1 e1 - (B_loc x₀ e0 e1) ^ 2 ≠ 0 := by
      have hpos : 0 < B_loc x₀ e0 e0 * B_loc x₀ e1 e1 - (B_loc x₀ e0 e1) ^ 2 := by
        refine posDef2_det_pos (B_loc x₀) ?_ ?_
        · intro u v
          rw [tangent_bilin_triv_apply x₀ x₀ (mem_chart_source _ x₀),
            tangent_bilin_triv_apply x₀ x₀ (mem_chart_source _ x₀), g.symm]
        · intro v hv
          rw [tangent_bilin_triv_apply x₀ x₀ (mem_chart_source _ x₀)]
          refine g.pos x₀ _ fun h0 => hv ?_
          have h1 := (trivializationAt E (TangentSpace surfaceModel) x₀).continuousLinearMapAt_symmL
            (R := ℝ) (mem_chart_source _ x₀) v
          rw [h0, map_zero] at h1
          exact h1.symm
      exact ne_of_gt hpos
    have hrat : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => dualNormSq2 (B_loc x) (L_loc x)) x₀ := by
      have hnum : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞
          (fun x => B_loc x e1 e1 * (L_loc x e0) ^ 2 - 2 * B_loc x e0 e1 * L_loc x e0 * L_loc x e1 +
            B_loc x e0 e0 * (L_loc x e1) ^ 2) x₀ :=
        ((hsm_d.mul (hsm_α0.pow 2)).sub (((contMDiffAt_const (c := (2 : ℝ))).mul hsm_b).mul hsm_α0 |>.mul hsm_α1)).add
          (hsm_a.mul (hsm_α1.pow 2))
      have hden : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞
          (fun x => B_loc x e0 e0 * B_loc x e1 e1 - (B_loc x e0 e1) ^ 2) x₀ :=
        (hsm_a.mul hsm_d).sub (hsm_b.pow 2)
      have hden_inv : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞
          (fun x => (B_loc x e0 e0 * B_loc x e1 e1 - (B_loc x e0 e1) ^ 2)⁻¹) x₀ :=
        (contDiffAt_inv (𝕜 := ℝ) hdet_ne).contMDiffAt.comp x₀ hden
      have hprod_eq : (fun x => dualNormSq2 (B_loc x) (L_loc x)) =
          (fun x => B_loc x e1 e1 * (L_loc x e0) ^ 2 - 2 * B_loc x e0 e1 * L_loc x e0 * L_loc x e1 +
            B_loc x e0 e0 * (L_loc x e1) ^ 2) *
          (fun x => (B_loc x e0 e0 * B_loc x e1 e1 - (B_loc x e0 e1) ^ 2)⁻¹) := by
        funext x; simp [dualNormSq2, div_eq_mul_inv, e0, e1]
      rw [hprod_eq]
      exact hnum.mul hden_inv
    refine hrat.congr_of_eventuallyEq ?_
    have hsrc : (chartAt (EuclideanHalfSpace 2) x₀).source ∈ 𝓝 x₀ :=
      (chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds (mem_chart_source _ _)
    filter_upwards [hsrc] with x hx
    exact hNsq_indep x₀ x hx
  -- Positivity of `Nsq` on `U₁`
  have hNsq_pos : ∀ x ∈ U₁, 0 < Nsq x := by
    intro x hx
    obtain ⟨v, hv_rep, hv_norm⟩ := exists_riesz_rep2 (trivB x) (trivL x)
      (fun u w => by
        rw [tangent_bilin_triv_apply x x (mem_chart_source _ x),
          tangent_bilin_triv_apply x x (mem_chart_source _ x), g.symm])
      (fun u hu => by
        rw [tangent_bilin_triv_apply x x (mem_chart_source _ x)]
        refine g.pos x _ fun h0 => hu ?_
        have h1 := (trivializationAt E (TangentSpace surfaceModel) x).continuousLinearMapAt_symmL
          (R := ℝ) (mem_chart_source _ x) u
        rw [h0, map_zero] at h1
        exact h1.symm)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hdr_ne x hx
      apply ContinuousLinearMap.ext; intro w
      let u := (trivializationAt E (TangentSpace surfaceModel) x).continuousLinearMapAt ℝ x w
      have hu : (trivializationAt E (TangentSpace surfaceModel) x).symmL ℝ x u = w :=
        (trivializationAt E (TangentSpace surfaceModel) x).symmL_continuousLinearMapAt
          (R := ℝ) (mem_chart_source _ x) w
      have h1 := hv_rep u
      rw [hv0, map_zero, zero_apply] at h1
      change dr r x w = 0
      rw [← hu]
      exact h1.symm
    change 0 < dualNormSq2 (trivB x) (trivL x)
    rw [← hv_norm, tangent_bilin_triv_apply x x (mem_chart_source _ x)]
    refine g.pos x _ fun h0 => hv_ne ?_
    have h1 := (trivializationAt E (TangentSpace surfaceModel) x).continuousLinearMapAt_symmL
      (R := ℝ) (mem_chart_source _ x) v
    rw [h0, map_zero] at h1
    exact h1.symm
  -- Build smooth cutoff `χ : M → [0, 1]` with `χ = 0` on `U₁ᶜ` and `χ = 1` on `K₀`
  obtain ⟨χ, hχ0, hχ1, hχ_range⟩ := exists_contMDiffMap_zero_one_of_isClosed surfaceModel
    hU₁_open.isClosed_compl hK₀_closed (Set.disjoint_compl_left_iff_subset.mpr hsub) (n := (⊤ : ℕ∞))
  let ψ : M → ℝ := fun x => χ x * Nsq x + (1 - χ x)
  have hψ_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ ψ :=
    (χ.contMDiff.mul hNsq_sm).add (contMDiff_const.sub χ.contMDiff)
  have hψ_pos : ∀ x, 0 < ψ x := by
    intro x
    by_cases hx : x ∈ U₁
    · have hN := hNsq_pos x hx
      obtain ⟨h0, h1⟩ := hχ_range x
      dsimp only [ψ]
      by_cases hχz : χ x = 0
      · rw [hχz]; linarith
      · have hχp : 0 < χ x := lt_of_le_of_ne h0 (Ne.symm hχz)
        nlinarith
    · have h0 : χ x = 0 := hχ0 hx
      dsimp only [ψ]; rw [h0]; linarith
  refine ⟨conformalSurfaceMetric g ψ hψ_sm hψ_pos, fun x hx => ?_⟩
  have hχx : χ x = 1 := hχ1 hx
  have hψx : ψ x = Nsq x := by dsimp only [ψ]; rw [hχx]; ring
  have hψx_pos : 0 < ψ x := hψ_pos x
  obtain ⟨v, hv_rep, hv_norm⟩ := exists_riesz_rep2 (trivB x) (trivL x)
    (fun u w => by
      rw [tangent_bilin_triv_apply x x (mem_chart_source _ x),
        tangent_bilin_triv_apply x x (mem_chart_source _ x), g.symm])
    (fun u hu => by
      rw [tangent_bilin_triv_apply x x (mem_chart_source _ x)]
      refine g.pos x _ fun h0 => hu ?_
      have h1 := (trivializationAt E (TangentSpace surfaceModel) x).continuousLinearMapAt_symmL
        (R := ℝ) (mem_chart_source _ x) u
      rw [h0, map_zero] at h1
      exact h1.symm)
  let sym_x := (trivializationAt E (TangentSpace surfaceModel) x).symmL ℝ x
  let ν : TangentSpace surfaceModel x := -(ψ x)⁻¹ • sym_x v
  have hg_rep : ∀ w : TangentSpace surfaceModel x, g.inner x (sym_x v) w = dr r x w := by
    intro w
    let u := (trivializationAt E (TangentSpace surfaceModel) x).continuousLinearMapAt ℝ x w
    have hu : sym_x u = w :=
      (trivializationAt E (TangentSpace surfaceModel) x).symmL_continuousLinearMapAt
        (R := ℝ) (mem_chart_source _ x) w
    have h1 := hv_rep u
    rw [tangent_bilin_triv_apply x x (mem_chart_source _ x)] at h1
    rw [← hu]; exact h1
  have hν_inner : ∀ w : TangentSpace surfaceModel x,
      (conformalSurfaceMetric g ψ hψ_sm hψ_pos).inner x ν w = -(dr r x w) := by
    intro w
    change ψ x * g.inner x (-(ψ x)⁻¹ • sym_x v) w = -(dr r x w)
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hg_rep w]
    field_simp [ne_of_gt hψx_pos]
  refine ⟨ν, ?_, hν_inner⟩
  rw [hν_inner ν]
  change -(dr r x (-(ψ x)⁻¹ • sym_x v)) = 1
  rw [map_smul, smul_eq_mul, ← hg_rep (sym_x v)]
  have hgv : g.inner x (sym_x v) (sym_x v) = ψ x := by
    rw [hψx]
    change _ = dualNormSq2 (trivB x) (trivL x)
    rw [← hv_norm, tangent_bilin_triv_apply x x (mem_chart_source _ x)]
  rw [hgv]
  field_simp [ne_of_gt hψx_pos]

/-! ### Section 3b: 1D smooth implicit function bootstrap on `UniqueDiffOn` sets -/

/-- 1D smooth implicit function theorem on any `UniqueDiffOn` domain `U` (including half-space
subsets): if `G : ℝ × X → ℝ` is `C^∞` on `Ioo a b ×ˢ U`, `τ : X → ℝ` maps `U` into `Ioo a b`
with `G (τ p, p) = 0`, and `∂_q G > 0` on `Ioo a b ×ˢ U`, then `τ` is `C^∞` on `U` with the
exact implicit derivative formula. -/
lemma contDiffOn_implicit1D {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : UniqueDiffOn ℝ U)
    {a b : ℝ} {G : ℝ × X → ℝ} {τ : X → ℝ}
    (hG_sm : ContDiffOn ℝ ∞ G (Set.Ioo a b ×ˢ U))
    (hτ_mem : ∀ p ∈ U, τ p ∈ Set.Ioo a b)
    (hG_eq : ∀ p ∈ U, G (τ p, p) = 0)
    (hG_pos : ∀ p ∈ U, ∀ q ∈ Set.Ioo a b,
      0 < fderivWithin ℝ G (Set.Ioo a b ×ˢ U) (q, p) (1, 0)) :
    ContDiffOn ℝ ∞ τ U ∧
    ∀ p ∈ U, fderivWithin ℝ τ U p =
      (-(fderivWithin ℝ G (Set.Ioo a b ×ˢ U) (τ p, p) (1, 0))⁻¹) •
        ((fderivWithin ℝ G (Set.Ioo a b ×ˢ U) (τ p, p)).comp (ContinuousLinearMap.inr ℝ ℝ X)) := by
  let W : Set (ℝ × X) := Set.Ioo a b ×ˢ U
  have hW_uniq : UniqueDiffOn ℝ W := isOpen_Ioo.uniqueDiffOn.prod hU
  -- Step 1: For fixed `p ∈ U`, `q ↦ G (q, p)` is strictly increasing on `Ioo a b`.
  have hstrict : ∀ p ∈ U, StrictMonoOn (fun q => G (q, p)) (Set.Ioo a b) := by
    intro p hp x hx y hy hxy
    have hcont : ContinuousOn (fun q => G (q, p)) (Set.Icc x y) := by
      have h1 : ContinuousOn G W := hG_sm.continuousOn
      refine h1.comp (continuousOn_id.prodMk continuousOn_const) fun q hq => ?_
      exact ⟨⟨lt_of_lt_of_le hx.1 hq.1, lt_of_le_of_lt hq.2 hy.2⟩, hp⟩
    have hderiv : ∀ q ∈ Set.Ioo x y,
        HasDerivAt (fun t : ℝ => G (t, p)) (fderivWithin ℝ G W (q, p) (1, 0)) q := by
      intro q hq
      have hq' : q ∈ Set.Ioo a b := ⟨lt_trans hx.1 hq.1, lt_trans hq.2 hy.2⟩
      have hG_fd : HasFDerivWithinAt G (fderivWithin ℝ G W (q, p)) W (q, p) :=
        ((hG_sm (q, p) ⟨hq', hp⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hinl : HasFDerivAt (fun t : ℝ => (t, p)) (ContinuousLinearMap.inl ℝ ℝ X) q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const p q)
      have hmaps : MapsTo (fun t : ℝ => (t, p)) (Set.Ioo a b) W := fun t ht => ⟨ht, hp⟩
      have hcomp : HasFDerivWithinAt (G ∘ fun t : ℝ => (t, p))
          ((fderivWithin ℝ G W (q, p)).comp (ContinuousLinearMap.inl ℝ ℝ X)) (Set.Ioo a b) q :=
        HasFDerivWithinAt.comp q hG_fd (hinl.hasFDerivWithinAt (s := Set.Ioo a b)) hmaps
      simpa [Function.comp_def] using (hcomp.hasFDerivAt (isOpen_Ioo.mem_nhds hq')).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => G (t, p))
      (fun q => fderivWithin ℝ G W (q, p) (1, 0)) hxy hcont hderiv
    have hc' : c ∈ Set.Ioo a b := ⟨lt_trans hx.1 hc.1, lt_trans hc.2 hy.2⟩
    have hpos : 0 < fderivWithin ℝ G W (c, p) (1, 0) := hG_pos p hp c hc'
    rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hxy)] at hpos
    linarith
  -- Step 2: `ContinuousOn τ U` via intermediate values & strict monotonicity.
  have hτ_cont : ContinuousOn τ U := by
    intro p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hq₀ : τ p₀ ∈ Set.Ioo a b := hτ_mem p₀ hp₀
    let δ : ℝ := min (ε / 2) (min ((τ p₀ - a) / 2) ((b - τ p₀) / 2))
    have hδ_pos : 0 < δ := by
      simp only [δ, lt_min_iff]
      exact ⟨half_pos hε, half_pos (sub_pos.mpr hq₀.1), half_pos (sub_pos.mpr hq₀.2)⟩
    have hq_lo : τ p₀ - δ ∈ Set.Ioo a b := by
      have h1 : δ ≤ (τ p₀ - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ ≤ (b - τ p₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hq₀.1], by linarith [hq₀.2]⟩
    have hq_hi : τ p₀ + δ ∈ Set.Ioo a b := by
      have h1 : δ ≤ (τ p₀ - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ ≤ (b - τ p₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hq₀.1], by linarith [hq₀.2]⟩
    have hneg : G (τ p₀ - δ, p₀) < 0 := by
      rw [← hG_eq p₀ hp₀]
      exact hstrict p₀ hp₀ hq_lo hq₀ (by linarith)
    have hpos : 0 < G (τ p₀ + δ, p₀) := by
      rw [← hG_eq p₀ hp₀]
      exact hstrict p₀ hp₀ hq₀ hq_hi (by linarith)
    have hcont_lo : ContinuousWithinAt (fun p => G (τ p₀ - δ, p)) U p₀ :=
      (hG_sm.continuousOn (τ p₀ - δ, p₀) ⟨hq_lo, hp₀⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id) fun p hp => ⟨hq_lo, hp⟩
    have hcont_hi : ContinuousWithinAt (fun p => G (τ p₀ + δ, p)) U p₀ :=
      (hG_sm.continuousOn (τ p₀ + δ, p₀) ⟨hq_hi, hp₀⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id) fun p hp => ⟨hq_hi, hp⟩
    have hnhd_lo : ∀ᶠ p in 𝓝[U] p₀, G (τ p₀ - δ, p) < 0 :=
      hcont_lo.eventually (Iio_mem_nhds hneg)
    have hnhd_hi : ∀ᶠ p in 𝓝[U] p₀, 0 < G (τ p₀ + δ, p) :=
      hcont_hi.eventually (Ioi_mem_nhds hpos)
    have hnhd := Filter.Eventually.and hnhd_lo hnhd_hi
    rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hnhd
    obtain ⟨η, hη_pos, hη⟩ := hnhd
    refine ⟨η, hη_pos, fun p hp hdist => ?_⟩
    obtain ⟨h1, h2⟩ := hη ⟨hdist, hp⟩
    have hgt : τ p₀ - δ < τ p := by
      by_contra hle
      push Not at hle
      have := (hstrict p hp).monotoneOn (hτ_mem p hp) hq_lo hle
      rw [hG_eq p hp] at this
      linarith
    have hlt : τ p < τ p₀ + δ := by
      by_contra hge
      push Not at hge
      have := (hstrict p hp).monotoneOn hq_hi (hτ_mem p hp) hge
      rw [hG_eq p hp] at this
      linarith
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Step 3: Explicit `HasFDerivWithinAt` formula for `τ` on `U`.
  let L_fun : X → (X →L[ℝ] ℝ) := fun p =>
    (-(fderivWithin ℝ G W (τ p, p) (1, 0))⁻¹) •
      ((fderivWithin ℝ G W (τ p, p)).comp (ContinuousLinearMap.inr ℝ ℝ X))
  have hτ_fd : ∀ p₀ ∈ U, HasFDerivWithinAt τ (L_fun p₀) U p₀ := by
    intro p₀ hp₀
    let q₀ : ℝ := τ p₀
    have hq₀ : q₀ ∈ Set.Ioo a b := hτ_mem p₀ hp₀
    let D : (ℝ × X) →L[ℝ] ℝ := fderivWithin ℝ G W (q₀, p₀)
    let c₀ : ℝ := D (1, 0)
    have hc₀_pos : 0 < c₀ := hG_pos p₀ hp₀ q₀ hq₀
    have hG_fd : HasFDerivWithinAt G D W (q₀, p₀) :=
      ((hG_sm (q₀, p₀) ⟨hq₀, hp₀⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hD_split : ∀ (dq : ℝ) (dx : X), D (dq, dx) = c₀ * dq + D (0, dx) := by
      intro dq dx
      have hpair : (dq, dx) = dq • ((1 : ℝ), (0 : X)) + ((0 : ℝ), dx) := by ext <;> simp
      rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm]
    -- `p ↦ (τ p, p)` tends to `(q₀, p₀)` along `𝓝[U] p₀` inside `W`
    have hpair_tend : Tendsto (fun p : X => (τ p, p)) (𝓝[U] p₀) (𝓝[W] (q₀, p₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hτ_cont p₀ hp₀).prodMk continuousWithinAt_id)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp => ⟨hτ_mem p hp, hp⟩)
    -- Little-o expansion of `G (τ p, p) - G (q₀, p₀) = 0`
    have hiso : (fun p : X => -(D (τ p - q₀, p - p₀))) =o[𝓝[U] p₀]
        (fun p : X => (τ p - q₀, p - p₀)) := by
      have h1 := hG_fd.isLittleO.comp_tendsto hpair_tend
      refine h1.congr' ?_ (Filter.EventuallyEq.of_eq rfl)
      filter_upwards [self_mem_nhdsWithin] with p hp
      dsimp only [Function.comp]
      rw [hG_eq p hp, hG_eq p₀ hp₀, sub_self, zero_sub]
      rfl
    -- First deduce `|τ p - q₀| ≤ C * ‖p - p₀‖` eventually on `𝓝[U] p₀`
    have hbound : ∀ᶠ p in 𝓝[U] p₀,
        ‖τ p - q₀‖ ≤ (2 * (‖D‖ + c₀ / 2) / c₀) * ‖p - p₀‖ := by
      have hhalf : ∀ᶠ p in 𝓝[U] p₀,
          ‖-(D (τ p - q₀, p - p₀))‖ ≤ (c₀ / 2) * ‖(τ p - q₀, p - p₀)‖ :=
        hiso.bound (half_pos hc₀_pos)
      filter_upwards [hhalf] with p hp
      rw [norm_neg, hD_split] at hp
      have hprod_le : ‖(τ p - q₀, p - p₀)‖ ≤ ‖τ p - q₀‖ + ‖p - p₀‖ := by
        rw [Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      have hD0_le : ‖D (0, p - p₀)‖ ≤ ‖D‖ * ‖p - p₀‖ := by
        calc ‖D (0, p - p₀)‖ ≤ ‖D‖ * ‖((0 : ℝ), p - p₀)‖ := D.le_opNorm _
          _ = ‖D‖ * ‖p - p₀‖ := by simp [Prod.norm_def]
      have htri : c₀ * ‖τ p - q₀‖ - ‖D‖ * ‖p - p₀‖ ≤ ‖c₀ * (τ p - q₀) + D (0, p - p₀)‖ := by
        have ha := norm_add_le (c₀ * (τ p - q₀) + D (0, p - p₀)) (-(D (0, p - p₀)))
        rw [add_neg_cancel_right, norm_neg, norm_mul, Real.norm_of_nonneg (le_of_lt hc₀_pos)] at ha
        linarith
      have hineq : (c₀ / 2) * ‖τ p - q₀‖ ≤ (‖D‖ + c₀ / 2) * ‖p - p₀‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
      linarith
    -- Now prove `HasFDerivWithinAt τ (L_fun p₀) U p₀` via `isLittleO_iff`
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro r hr
    let C : ℝ := 2 * (‖D‖ + c₀ / 2) / c₀
    have hC_nonneg : 0 ≤ C := by
      apply div_nonneg _ (le_of_lt hc₀_pos)
      have := norm_nonneg D
      linarith
    let r' : ℝ := r * c₀ / (C + 1)
    have hr'_pos : 0 < r' := div_pos (mul_pos hr hc₀_pos) (by linarith)
    filter_upwards [hiso.bound hr'_pos, hbound] with p hp hbd
    rw [norm_neg, hD_split] at hp
    have hLHS_eq : τ p - q₀ - L_fun p₀ (p - p₀) =
        c₀⁻¹ * (c₀ * (τ p - q₀) + D (0, p - p₀)) := by
      dsimp only [L_fun, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      change τ p - q₀ - (-c₀⁻¹ * D (0, p - p₀)) = c₀⁻¹ * (c₀ * (τ p - q₀) + D (0, p - p₀))
      field_simp [ne_of_gt hc₀_pos]
      ring
    have hprod_le : ‖(τ p - q₀, p - p₀)‖ ≤ (C + 1) * ‖p - p₀‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg (p - p₀)]) (by nlinarith [norm_nonneg (p - p₀)])
    rw [hLHS_eq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hc₀_pos))]
    calc c₀⁻¹ * ‖c₀ * (τ p - q₀) + D (0, p - p₀)‖
        ≤ c₀⁻¹ * (r' * ‖(τ p - q₀, p - p₀)‖) := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (le_of_lt hc₀_pos))
      _ ≤ c₀⁻¹ * (r' * ((C + 1) * ‖p - p₀‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (le_of_lt hr'_pos))
          (inv_nonneg.mpr (le_of_lt hc₀_pos))
      _ = r * ‖p - p₀‖ := by
        dsimp only [r']
        have hC1 : C + 1 ≠ 0 := by linarith
        field_simp [ne_of_gt hc₀_pos, hC1]
  have hτ_fderiv : ∀ p ∈ U, fderivWithin ℝ τ U p = L_fun p := fun p hp =>
    (hτ_fd p hp).fderivWithin (hU p hp)
  -- Step 4: Bootstrap `ContDiffOn ℝ n τ U` for every `n : ℕ` by induction!
  have hτ_nat : ∀ n : ℕ, ContDiffOn ℝ n τ U := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr hτ_cont
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU]
      refine ⟨fun p hp => (hτ_fd p hp).differentiableWithinAt, ?_, ?_⟩
      · exact by simp
      · -- Show `ContDiffOn ℝ k L_fun U` and transfer via `hτ_fderiv`
        have hG_fd_sm : ContDiffOn ℝ k (fderivWithin ℝ G W) W :=
          (hG_sm.fderivWithin hW_uniq (m := ∞) (by simp)).of_le (by norm_cast; exact le_top)
        have hpair_sm : ContDiffOn ℝ k (fun p : X => (τ p, p)) U :=
          ih.prodMk contDiffOn_id
        have hD_sm : ContDiffOn ℝ k (fun p : X => fderivWithin ℝ G W (τ p, p)) U :=
          hG_fd_sm.comp hpair_sm fun p hp => ⟨hτ_mem p hp, hp⟩
        have hc_sm : ContDiffOn ℝ k (fun p : X => fderivWithin ℝ G W (τ p, p) (1, 0)) U :=
          hD_sm.clm_apply contDiffOn_const
        have hc_inv : ContDiffOn ℝ k (fun p : X => -(fderivWithin ℝ G W (τ p, p) (1, 0))⁻¹) U :=
          (hc_sm.inv fun p hp => ne_of_gt (hG_pos p hp (τ p) (hτ_mem p hp))).neg
        have hcomp_sm : ContDiffOn ℝ k
            (fun p : X => (fderivWithin ℝ G W (τ p, p)).comp (ContinuousLinearMap.inr ℝ ℝ X)) U :=
          hD_sm.clm_comp contDiffOn_const
        have hL_sm : ContDiffOn ℝ k L_fun U := hc_inv.smul hcomp_sm
        exact hL_sm.congr hτ_fderiv
  exact ⟨contDiffOn_infty.mpr hτ_nat, hτ_fderiv⟩

/-! ### Section 4a: Global inward push `Φ : ℝ → M → M` -/

/-- Helper: `f 0 = x` and `f` smooth on `Ici 0 × M` implies `derivWithin` of `r₀ (Φ₁ q (Φ₂ q x))`
at `0` splits additively. -/
lemma push_comp {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M]
    {r₀ : M → ℝ} (hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀)
    {Φ₁ Φ₂ : ℝ → M → M}
    (h1_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
      (fun p : ℝ × M => Φ₁ p.1 p.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (h2_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
      (fun p : ℝ × M => Φ₂ p.1 p.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (h1_zero : ∀ x, Φ₁ 0 x = x) (h2_zero : ∀ x, Φ₂ 0 x = x)
    (h1_imm : ∀ q ∈ Set.Ici (0 : ℝ), ∀ x, Function.Injective (mfderiv surfaceModel surfaceModel (Φ₁ q) x))
    (h2_imm : ∀ q ∈ Set.Ici (0 : ℝ), ∀ x, Function.Injective (mfderiv surfaceModel surfaceModel (Φ₂ q) x)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
      (fun p : ℝ × M => Φ₁ p.1 (Φ₂ p.1 p.2)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    (∀ x, Φ₁ 0 (Φ₂ 0 x) = x) ∧
    (∀ q ∈ Set.Ici (0 : ℝ), ∀ x,
      Function.Injective (mfderiv surfaceModel surfaceModel (fun y => Φ₁ q (Φ₂ q y)) x)) ∧
    (∀ x, derivWithin (fun q : ℝ => r₀ (Φ₁ q (Φ₂ q x))) (Set.Ici 0) 0 =
      derivWithin (fun q : ℝ => r₀ (Φ₁ q x)) (Set.Ici 0) 0 +
      derivWithin (fun q : ℝ => r₀ (Φ₂ q x)) (Set.Ici 0) 0) := by
  have hcomp_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
      (fun p : ℝ × M => Φ₁ p.1 (Φ₂ p.1 p.2)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    have hpair : ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) (𝓘(ℝ, ℝ).prod surfaceModel) ∞
        (fun p : ℝ × M => (p.1, Φ₂ p.1 p.2)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      contMDiff_fst.contMDiffOn.prodMk h2_sm
    exact h1_sm.comp hpair fun p hp => ⟨hp.1, mem_univ _⟩
  have hcomp_zero : ∀ x, Φ₁ 0 (Φ₂ 0 x) = x := fun x => by rw [h2_zero, h1_zero]
  have hcomp_imm : ∀ q ∈ Set.Ici (0 : ℝ), ∀ x,
      Function.Injective (mfderiv surfaceModel surfaceModel (fun y => Φ₁ q (Φ₂ q y)) x) := by
    intro q hq x
    have h1q : ContMDiff surfaceModel surfaceModel ∞ (Φ₁ q) := by
      intro y
      have h1' := h1_sm (q, y) ⟨hq, mem_univ _⟩
      have hin : ContMDiffAt surfaceModel (𝓘(ℝ, ℝ).prod surfaceModel) ∞ (fun z : M => (q, z)) y :=
        contMDiffAt_const.prodMk contMDiffAt_id
      exact (h1'.comp y hin.contMDiffWithinAt (fun z _ => ⟨hq, mem_univ _⟩)).contMDiffAt
        Filter.univ_mem
    have h2q : ContMDiff surfaceModel surfaceModel ∞ (Φ₂ q) := by
      intro y
      have h2' := h2_sm (q, y) ⟨hq, mem_univ _⟩
      have hin : ContMDiffAt surfaceModel (𝓘(ℝ, ℝ).prod surfaceModel) ∞ (fun z : M => (q, z)) y :=
        contMDiffAt_const.prodMk contMDiffAt_id
      exact (h2'.comp y hin.contMDiffWithinAt (fun z _ => ⟨hq, mem_univ _⟩)).contMDiffAt
        Filter.univ_mem
    have hchain : mfderiv surfaceModel surfaceModel (fun y => Φ₁ q (Φ₂ q y)) x =
        (mfderiv surfaceModel surfaceModel (Φ₁ q) (Φ₂ q x)).comp
          (mfderiv surfaceModel surfaceModel (Φ₂ q) x) :=
      mfderiv_comp x ((h1q (Φ₂ q x)).mdifferentiableAt (by simp))
        ((h2q x).mdifferentiableAt (by simp))
    rw [hchain]
    exact (h1_imm q hq (Φ₂ q x)).comp (h2_imm q hq x)
  have hderiv_add : ∀ x, derivWithin (fun q : ℝ => r₀ (Φ₁ q (Φ₂ q x))) (Set.Ici 0) 0 =
      derivWithin (fun q : ℝ => r₀ (Φ₁ q x)) (Set.Ici 0) 0 +
      derivWithin (fun q : ℝ => r₀ (Φ₂ q x)) (Set.Ici 0) 0 := by
    intro x
    let H : ℝ × ℝ → ℝ := fun p => r₀ (Φ₁ p.1 (Φ₂ p.2 x))
    let S : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
    have hH_sm : ContDiffOn ℝ ∞ H S := by
      have h2x : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) surfaceModel ∞
          (fun p : ℝ × ℝ => Φ₂ p.2 x) S := by
        have harg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod surfaceModel) ∞
            (fun p : ℝ × ℝ => (p.2, x)) S :=
          (contDiff_snd.contMDiff.contMDiffOn).prodMk contMDiffOn_const
        exact h2_sm.comp harg fun p hp => ⟨hp.2, mem_univ _⟩
      have h12 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) surfaceModel ∞
          (fun p : ℝ × ℝ => Φ₁ p.1 (Φ₂ p.2 x)) S := by
        have harg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod surfaceModel) ∞
            (fun p : ℝ × ℝ => (p.1, Φ₂ p.2 x)) S :=
          (contDiff_fst.contMDiff.contMDiffOn).prodMk h2x
        exact h1_sm.comp harg fun p hp => ⟨hp.1, mem_univ _⟩
      have hH_m : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ H S :=
        hr₀_sm.comp_contMDiffOn h12
      exact contMDiffOn_iff_contDiffOn.mp hH_m
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ S := ⟨show (0 : ℝ) ≤ 0 from le_rfl, show (0 : ℝ) ≤ 0 from le_rfl⟩
    have hH_fd : HasFDerivWithinAt H (fderivWithin ℝ H S (0, 0)) S (0, 0) :=
      ((hH_sm (0, 0) h00).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have huniq0 : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
    -- Diagonal curve `q ↦ (q, q)`
    have hdiag : HasFDerivAt (fun q : ℝ => (q, q))
        ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_id 0)
    have hmaps_diag : MapsTo (fun q : ℝ => (q, q)) (Set.Ici (0 : ℝ)) S := fun q hq => ⟨hq, hq⟩
    have hcomp_diag := HasFDerivWithinAt.comp (f := fun q : ℝ => (q, q)) 0 hH_fd
      (hdiag.hasFDerivWithinAt (s := Set.Ici (0 : ℝ))) hmaps_diag
    have hd_diag : derivWithin (fun q : ℝ => r₀ (Φ₁ q (Φ₂ q x))) (Set.Ici 0) 0 =
        fderivWithin ℝ H S (0, 0) (1, 1) := by
      have h1 := hcomp_diag.hasDerivWithinAt.derivWithin huniq0
      simpa [H, Function.comp_def] using h1
    -- First axis `q ↦ (q, 0)`
    have hax1 : HasFDerivAt (fun q : ℝ => (q, (0 : ℝ)))
        (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const 0 0)
    have hmaps1 : MapsTo (fun q : ℝ => (q, (0 : ℝ))) (Set.Ici (0 : ℝ)) S :=
      fun q hq => ⟨hq, show (0 : ℝ) ≤ 0 from le_rfl⟩
    have hcomp1 := HasFDerivWithinAt.comp (f := fun q : ℝ => (q, (0 : ℝ))) 0 hH_fd
      (hax1.hasFDerivWithinAt (s := Set.Ici (0 : ℝ))) hmaps1
    have hd1 : derivWithin (fun q : ℝ => r₀ (Φ₁ q x)) (Set.Ici 0) 0 =
        fderivWithin ℝ H S (0, 0) (1, 0) := by
      have h1 := hcomp1.hasDerivWithinAt.derivWithin huniq0
      simpa [H, h2_zero, Function.comp_def] using h1
    -- Second axis `q ↦ (0, q)`
    have hax2 : HasFDerivAt (fun q : ℝ => ((0 : ℝ), q))
        (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id 0)
    have hmaps2 : MapsTo (fun q : ℝ => ((0 : ℝ), q)) (Set.Ici (0 : ℝ)) S :=
      fun q hq => ⟨show (0 : ℝ) ≤ 0 from le_rfl, hq⟩
    have hcomp2 := HasFDerivWithinAt.comp (f := fun q : ℝ => ((0 : ℝ), q)) 0 hH_fd
      (hax2.hasFDerivWithinAt (s := Set.Ici (0 : ℝ))) hmaps2
    have hd2 : derivWithin (fun q : ℝ => r₀ (Φ₂ q x)) (Set.Ici 0) 0 =
        fderivWithin ℝ H S (0, 0) (0, 1) := by
      have h1 := hcomp2.hasDerivWithinAt.derivWithin huniq0
      simpa [H, h1_zero, Function.comp_def] using h1
    rw [hd_diag, hd1, hd2, ← map_add]
    congr 1
    ext <;> simp
  exact ⟨hcomp_sm, hcomp_zero, hcomp_imm, hderiv_add⟩

set_option maxHeartbeats 800000 in
/-- Elementary boundary push supported inside a compact subset `K ⊆ V` of a single chart around
`p ∈ ∂M`: shifts the inward half-space coordinate by `δ * arctan q * b(z)` for `q ≥ 0`. -/
lemma exists_elem_push {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    {r₀ : M → ℝ} (hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀)
    (hr₀_bdry : ∀ x ∈ surfaceModel.boundary M,
      ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr r₀ x u = c_x * u 0)
    (p : M) (_hp : p ∈ surfaceModel.boundary M)
    (V : Set M) (hV_open : IsOpen V) (hpV : p ∈ V)
    (hV_sub : V ⊆ (chartAt (EuclideanHalfSpace 2) p).source) :
    ∃ (φ : ℝ → M → M) (W K_supp : Set M),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      IsCompact K_supp ∧ K_supp ⊆ V ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
        (fun a : ℝ × M => φ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
      (∀ x, φ 0 x = x) ∧
      (∀ q, ∀ x ∉ K_supp, φ q x = x) ∧
      (∀ q ∈ Set.Ici (0 : ℝ), ∀ x ∈ K_supp, φ q x ∈ K_supp) ∧
      (∀ q ∈ Set.Ici (0 : ℝ), ∀ x, Function.Injective (mfderiv surfaceModel surfaceModel (φ q) x)) ∧
      (∀ x ∈ surfaceModel.boundary M, 0 ≤ derivWithin (fun q : ℝ => r₀ (φ q x)) (Set.Ici 0) 0) ∧
      (∀ x ∈ W ∩ surfaceModel.boundary M, 0 < derivWithin (fun q : ℝ => r₀ (φ q x)) (Set.Ici 0) 0) := by
  let c := extChartAt surfaceModel p
  let SE : Set E := Set.range surfaceModel
  let z₀ : E := c p
  have hz₀_mem : z₀ ∈ c.target := mem_extChartAt_target p
  have hz₀_SE : z₀ ∈ SE := extChartAt_target_subset_range p hz₀_mem
  have hcV_nhd : c '' V ∈ 𝓝[SE] z₀ := by
    have hV_sub_c : V ⊆ c.source := by simpa [c, extChartAt_source] using hV_sub
    have h1 : c.symm ⁻¹' V ∈ 𝓝[SE] z₀ := by
      have hc_cont : ContinuousWithinAt c.symm SE z₀ :=
        ((continuousOn_extChartAt_symm p).continuousWithinAt hz₀_mem).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin (I := surfaceModel) p)
      refine hc_cont.preimage_mem_nhdsWithin ?_
      rw [c.left_inv (mem_extChartAt_source p)]
      exact hV_open.mem_nhds hpV
    have h2 : c.target ∩ c.symm ⁻¹' V ⊆ c '' V := by
      intro z ⟨hzt, hzv⟩
      exact ⟨c.symm z, hzv, c.right_inv hzt⟩
    exact Filter.mem_of_superset (inter_mem (extChartAt_target_mem_nhdsWithin (I := surfaceModel) p) h1) h2
  rw [Metric.mem_nhdsWithin_iff] at hcV_nhd
  obtain ⟨R, hR_pos, hR_sub⟩ := hcV_nhd
  -- Smooth bump `b : E → ℝ` with `b = 1` on `closedBall z₀ (R/4)` and `tsupport b ⊆ ball z₀ (R/2)`
  let bf : ContDiffBump z₀ := ⟨R / 4, R / 2, by linarith, by linarith⟩
  have hb_sm : ContDiff ℝ ∞ (bf : E → ℝ) := bf.contDiff
  have hb_nonneg : ∀ z, 0 ≤ bf z := bf.nonneg'
  have hb_le_one : ∀ z, bf z ≤ 1 := fun z => bf.le_one
  -- Bound `‖fderiv ℝ bf z‖` on `closedBall z₀ R`
  have hbf_deriv_cont : Continuous (fun z : E => ‖fderiv ℝ (bf : E → ℝ) z‖) :=
    (hb_sm.continuous_fderiv (by simp)).norm
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_closedBall z₀ R).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (le_of_lt hR_pos)) hbf_deriv_cont.continuousOn
  let M_b : ℝ := ‖fderiv ℝ (bf : E → ℝ) z_max‖ + 1
  have hMb_pos : 0 < M_b := by have := norm_nonneg (fderiv ℝ (bf : E → ℝ) z_max); linarith
  have hMb_bound : ∀ z : E, ‖fderiv ℝ (bf : E → ℝ) z‖ ≤ M_b := by
    intro z
    by_cases hz : z ∈ Metric.closedBall z₀ R
    · have hle : ‖fderiv ℝ (bf : E → ℝ) z‖ ≤ ‖fderiv ℝ (bf : E → ℝ) z_max‖ := hz_max hz
      linarith
    · have hzero : (bf : E → ℝ) =ᶠ[𝓝 z] 0 := by
        have hopen : IsOpen (Metric.closedBall z₀ (R / 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
        have hz_mem : z ∈ (Metric.closedBall z₀ (R / 2))ᶜ := by
          simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hz ⊢
          linarith
        filter_upwards [hopen.mem_nhds hz_mem] with w hw
        have hnw : w ∉ Metric.ball z₀ (R / 2) := fun h => hw (Metric.ball_subset_closedBall h)
        exact bf.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hnw)
      have hfd0 : fderiv ℝ (bf : E → ℝ) z = 0 := by
        rw [hzero.fderiv_eq]; simp
      rw [hfd0, norm_zero]
      exact le_of_lt hMb_pos
  -- Choose `δ > 0` so `(Real.pi / 2) * δ < R / 4` and `(Real.pi / 2) * δ * M_b ≤ 1 / 2`
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let δ : ℝ := min (R / (8 * Real.pi)) (1 / (4 * Real.pi * M_b))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_R : (Real.pi / 2) * δ < R / 4 := by
    have h1 : δ ≤ R / (8 * Real.pi) := min_le_left _ _
    have h2 : (Real.pi / 2) * δ ≤ (Real.pi / 2) * (R / (8 * Real.pi)) := by nlinarith
    have h3 : (Real.pi / 2) * (R / (8 * Real.pi)) = R / 16 := by field_simp [ne_of_gt hpi_pos]; ring
    linarith
  have hδ_Mb : (Real.pi / 2) * δ * M_b ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (4 * Real.pi * M_b) := min_le_right _ _
    have h2 : (Real.pi / 2) * δ * M_b ≤ (Real.pi / 2) * (1 / (4 * Real.pi * M_b)) * M_b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_of_lt hMb_pos)
    have h3 : (Real.pi / 2) * (1 / (4 * Real.pi * M_b)) * M_b = 1 / 8 := by
      field_simp [ne_of_gt hpi_pos, ne_of_gt hMb_pos]; ring
    linarith
  -- Local chart push `φ_loc : ℝ × E → E`
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let φ_loc : ℝ × E → E := fun a => a.2 + (δ * Real.arctan a.1 * bf a.2) • e₀
  have hφ_loc_sm : ContDiff ℝ ∞ φ_loc := by
    have ha : ContDiff ℝ ∞ (fun a : ℝ × E => Real.arctan a.1) :=
      Real.contDiff_arctan.comp contDiff_fst
    have hb : ContDiff ℝ ∞ (fun a : ℝ × E => bf a.2) := hb_sm.comp contDiff_snd
    exact contDiff_snd.add (((contDiff_const.mul ha).mul hb).smul contDiff_const)
  have hφ_loc_id_out : ∀ q : ℝ, ∀ z : E, z ∉ Metric.ball z₀ (R / 2) → φ_loc (q, z) = z := by
    intro q z hz
    have h0 : bf z = 0 := bf.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hz)
    simp [φ_loc, h0]
  have hφ_loc_SE : ∀ q ∈ Set.Ici (0 : ℝ), ∀ z ∈ SE, φ_loc (q, z) ∈ SE := by
    intro q hq z hz
    change φ_loc (q, z) ∈ Set.range surfaceModel
    rw [range_modelWithCornersEuclideanHalfSpace]
    have hz0 : 0 ≤ z 0 := by
      change z ∈ Set.range surfaceModel at hz
      rwa [range_modelWithCornersEuclideanHalfSpace] at hz
    have hq_atan : 0 ≤ Real.arctan q := by
      rw [← Real.arctan_zero]
      exact Real.arctan_mono hq
    have hshift : 0 ≤ δ * Real.arctan q * bf z :=
      mul_nonneg (mul_nonneg (le_of_lt hδ_pos) hq_atan) (hb_nonneg z)
    change 0 ≤ (z + (δ * Real.arctan q * bf z) • e₀) 0
    simp [e₀]
    linarith
  have hφ_loc_ball : ∀ q ∈ Set.Ici (0 : ℝ), ∀ z ∈ Metric.closedBall z₀ (3 * R / 4),
      φ_loc (q, z) ∈ Metric.closedBall z₀ (3 * R / 4) := by
    intro q hq z hz
    by_cases hzb : z ∈ Metric.ball z₀ (R / 2)
    · have hatan : |Real.arctan q| ≤ Real.pi / 2 := by
        rw [abs_le]
        exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan q), le_of_lt (Real.arctan_lt_pi_div_two q)⟩
      have hdist : dist (φ_loc (q, z)) z ≤ (Real.pi / 2) * δ := by
        rw [dist_eq_norm]
        have hsub : φ_loc (q, z) - z = (δ * Real.arctan q * bf z) • e₀ := by simp [φ_loc]
        rw [hsub, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos hδ_pos, abs_of_nonneg (hb_nonneg z)]
        have h1 : |Real.arctan q| * bf z ≤ (Real.pi / 2) * 1 :=
          mul_le_mul hatan (hb_le_one z) (hb_nonneg z) (by positivity)
        nlinarith
      rw [Metric.mem_closedBall]
      have hz' : dist z z₀ < R / 2 := Metric.mem_ball.mp hzb
      calc dist (φ_loc (q, z)) z₀ ≤ dist (φ_loc (q, z)) z + dist z z₀ := dist_triangle _ _ _
        _ ≤ (Real.pi / 2) * δ + R / 2 := by linarith
        _ ≤ 3 * R / 4 := by linarith
    · rwa [hφ_loc_id_out q z hzb]
  -- Compact support `K_supp` and open neighborhood `W`
  let K_E : Set E := Metric.closedBall z₀ (3 * R / 4) ∩ SE
  have hKE_sub : K_E ⊆ c '' V := fun z hz =>
    hR_sub ⟨Metric.closedBall_subset_ball (by linarith) hz.1, hz.2⟩
  have hKE_target : K_E ⊆ c.target := fun z hz => by
    obtain ⟨y, hyV, rfl⟩ := hKE_sub hz
    exact c.map_source (by simpa [c, extChartAt_source] using hV_sub hyV)
  have hKE_comp : IsCompact K_E := by
    have hSE_closed : IsClosed SE := by
      change IsClosed (Set.range surfaceModel)
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    exact (isCompact_closedBall z₀ (3 * R / 4)).inter_right hSE_closed
  let K_supp : Set M := c.symm '' K_E
  have hK_comp : IsCompact K_supp :=
    hKE_comp.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKE_target)
  have hK_sub_V : K_supp ⊆ V := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨y, hyV, hyz⟩ := hKE_sub hz
    rw [← hyz, c.left_inv (by simpa [c, extChartAt_source] using hV_sub hyV)]
    exact hyV
  let W : Set M := c.source ∩ c ⁻¹' Metric.ball z₀ (R / 4)
  have hW_open : IsOpen W :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hpW : p ∈ W := ⟨mem_extChartAt_source p, Metric.mem_ball_self (by linarith)⟩
  have hW_sub_V : W ⊆ V := by
    intro x ⟨hx_src, hx_ball⟩
    have hcx_SE : c x ∈ SE := extChartAt_target_subset_range p (c.map_source hx_src)
    have hcx_V : c x ∈ c '' V := hR_sub ⟨Metric.ball_subset_ball (by linarith) hx_ball, hcx_SE⟩
    obtain ⟨y, hyV, hyx⟩ := hcx_V
    have hy_src : y ∈ c.source := by simpa [c, extChartAt_source] using hV_sub hyV
    have : y = x := by
      have := congr_arg c.symm hyx
      rwa [c.left_inv hy_src, c.left_inv hx_src] at this
    rwa [← this]
  -- Define global `φ : ℝ → M → M`
  let φ : ℝ → M → M := fun q x =>
    @ite _ (x ∈ c.source) (Classical.propDecidable _) (c.symm (φ_loc (q, c x))) x
  -- Show `φ q x = x` outside `K_supp`, and `φ q` preserves `K_supp`
  have hφ_out : ∀ q : ℝ, ∀ x ∉ K_supp, φ q x = x := by
    intro q x hx
    by_cases hsrc : x ∈ c.source
    · have hnb : c x ∉ Metric.ball z₀ (R / 2) := by
        intro hmem
        apply hx
        refine ⟨c x, ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hmem),
          extChartAt_target_subset_range p (c.map_source hsrc)⟩, c.left_inv hsrc⟩
      simp only [φ, hsrc, ↓reduceIte]
      rw [hφ_loc_id_out q (c x) hnb, c.left_inv hsrc]
    · simp only [φ, hsrc, ↓reduceIte]
  have hφ_K : ∀ q ∈ Set.Ici (0 : ℝ), ∀ x ∈ K_supp, φ q x ∈ K_supp := by
    rintro q hq x ⟨z, hz, rfl⟩
    have hz_t : z ∈ c.target := hKE_target hz
    have hsrc : c.symm z ∈ c.source := c.map_target hz_t
    dsimp only [φ]
    rw [if_pos hsrc, c.right_inv hz_t]
    exact ⟨φ_loc (q, z), ⟨hφ_loc_ball q hq z hz.1, hφ_loc_SE q hq z hz.2⟩, rfl⟩
  -- For `q ≥ 0` and `x ∈ c.source` with `c x ∈ ball z₀ (3R/4)`, `φ_loc (q, c x) ∈ c.target`
  have hφ_loc_maps_c : ∀ q ∈ Set.Ici (0 : ℝ), ∀ x ∈ c.source,
      φ_loc (q, c x) ∈ c.target := by
    intro q hq x hsrc
    by_cases hzb : c x ∈ Metric.ball z₀ (R / 2)
    · exact hKE_target ⟨hφ_loc_ball q hq (c x)
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hzb)),
        hφ_loc_SE q hq (c x) (extChartAt_target_subset_range p (c.map_source hsrc))⟩
    · rw [hφ_loc_id_out q (c x) hzb]
      exact c.map_source hsrc
  -- Smoothness of `(q, x) ↦ φ q x` on `Ici 0 ×ˢ univ`
  have hφ_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
      (fun a : ℝ × M => φ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    intro ⟨q, x⟩ ⟨hq, _⟩
    by_cases hxK : x ∈ K_supp
    · -- Inside `c.source`, `φ a.1 a.2 = c.symm (φ_loc (a.1, c a.2))`
      have hx_ch : x ∈ (chartAt (EuclideanHalfSpace 2) p).source := hV_sub (hK_sub_V hxK)
      have hx_src : x ∈ c.source := by simpa [c, extChartAt_source] using hx_ch
      have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod surfaceModel) 𝓘(ℝ, ℝ × E) ∞
          (fun a : ℝ × M => (a.1, c a.2)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) (q, x) :=
        contMDiffWithinAt_fst.prodMk_space
          (((contMDiffAt_extChartAt' (I := surfaceModel) hx_ch).comp (q, x)
            contMDiffAt_snd).contMDiffWithinAt)
      have h2 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod surfaceModel) 𝓘(ℝ, E) ∞
          (fun a : ℝ × M => φ_loc (a.1, c a.2)) (Set.Ici (0 : ℝ) ×ˢ Set.univ) (q, x) :=
        (hφ_loc_sm.contMDiff.contMDiffAt).comp_contMDiffWithinAt (q, x) h1
      have h3 : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm c.target (φ_loc (q, c x)) :=
        (contMDiffOn_extChartAt_symm p) (φ_loc (q, c x)) (hφ_loc_maps_c q hq x hx_src)
      have hmaps_nhd : ∀ᶠ a : ℝ × M in 𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] (q, x),
          φ_loc (a.1, c a.2) ∈ c.target := by
        have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ c.source) := isOpen_univ.prod (isOpen_extChartAt_source p)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ q, hx_src⟩),
          self_mem_nhdsWithin] with a ha1 ha2
        exact hφ_loc_maps_c a.1 ha2.1 a.2 ha1.2
      let T : Set (ℝ × M) := (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set M)) ∩
        (fun a : ℝ × M => φ_loc (a.1, c a.2)) ⁻¹' c.target
      have hT_nhd : T ∈ 𝓝[Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set M)] (q, x) :=
        inter_mem self_mem_nhdsWithin hmaps_nhd
      have hcomp := (ContMDiffWithinAt.comp (I := 𝓘(ℝ, ℝ).prod surfaceModel) (q, x) h3
        (h2.mono inter_subset_left) (fun a ha => ha.2)).mono_of_mem_nhdsWithin hT_nhd
      refine hcomp.congr_of_eventuallyEq ?_ (by simp [φ, hx_src])
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ c.source) := isOpen_univ.prod (isOpen_extChartAt_source p)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ q, hx_src⟩)] with a ha
      simp [φ, ha.2]
    · -- Outside compact `K_supp`, `φ a.1 a.2 = a.2` on an open neighborhood
      have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ K_suppᶜ) := isOpen_univ.prod hK_comp.isClosed.isOpen_compl
      refine contMDiffWithinAt_snd.congr_of_eventuallyEq ?_ (hφ_out q x hxK)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ q, hxK⟩)] with a ha
      exact hφ_out a.1 a.2 ha.2
  have hφ_zero : ∀ x, φ 0 x = x := by
    intro x
    by_cases hsrc : x ∈ c.source
    · simp [φ, hsrc, φ_loc, c.left_inv hsrc]
    · simp [φ, hsrc]
  -- Immersion: for fixed `q ≥ 0`, `z ↦ φ_loc (q, z)` has injective derivative everywhere on `E`
  have hφ_loc_inj : ∀ q ∈ Set.Ici (0 : ℝ), ∀ z : E,
      Function.Injective (fderiv ℝ (fun w : E => φ_loc (q, w)) z) := by
    intro q hq z
    have hfd : HasFDerivAt (fun w : E => φ_loc (q, w))
        (ContinuousLinearMap.id ℝ E +
          ((δ * Real.arctan q) • (fderiv ℝ (bf : E → ℝ) z)).smulRight e₀) z := by
      have h1 : HasFDerivAt (fun w : E => δ * Real.arctan q * bf w)
          ((δ * Real.arctan q) • fderiv ℝ (bf : E → ℝ) z) z :=
        ((hb_sm.differentiable (by simp)).differentiableAt.hasFDerivAt).const_mul (δ * Real.arctan q)
      exact (hasFDerivAt_id z).add (h1.smul_const e₀)
    rw [hfd.fderiv]
    intro v₁ v₂ hv
    have hsub : (ContinuousLinearMap.id ℝ E +
        ((δ * Real.arctan q) • fderiv ℝ (bf : E → ℝ) z).smulRight e₀) (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    let v : E := v₁ - v₂
    have hv_eq : v + (δ * Real.arctan q * fderiv ℝ (bf : E → ℝ) z v) • e₀ = 0 := by
      simpa [v] using hsub
    -- Second coordinate gives `v 1 = 0`, so `v = (v 0) • e₀`
    have hv1 : v 1 = 0 := by
      have h1 := congr_arg (fun w : E => w 1) hv_eq
      simpa [e₀] using h1
    have hv_e0 : v = (v 0) • e₀ := by
      ext i; fin_cases i
      · simp [e₀]
      · simp [e₀, hv1]
    -- First coordinate gives `(1 + δ * arctan q * fderiv bf z e₀) * v 0 = 0`
    have hv0_eq : (1 + δ * Real.arctan q * fderiv ℝ (bf : E → ℝ) z e₀) * v 0 = 0 := by
      have h0 := congr_arg (fun w : E => w 0) hv_eq
      rw [hv_e0, map_smul, smul_eq_mul] at h0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, e₀, PiLp.single_apply,
        ite_true, smul_eq_mul, mul_one] at h0
      linarith
    have hcoef_pos : 0 < 1 + δ * Real.arctan q * fderiv ℝ (bf : E → ℝ) z e₀ := by
      have hatan : |Real.arctan q| ≤ Real.pi / 2 := by
        rw [abs_le]
        exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan q), le_of_lt (Real.arctan_lt_pi_div_two q)⟩
      have hfe : |fderiv ℝ (bf : E → ℝ) z e₀| ≤ M_b := by
        calc |fderiv ℝ (bf : E → ℝ) z e₀| = ‖fderiv ℝ (bf : E → ℝ) z e₀‖ := rfl
          _ ≤ ‖fderiv ℝ (bf : E → ℝ) z‖ * ‖e₀‖ := (fderiv ℝ (bf : E → ℝ) z).le_opNorm e₀
          _ = ‖fderiv ℝ (bf : E → ℝ) z‖ := by simp [e₀, PiLp.norm_single]
          _ ≤ M_b := hMb_bound z
      have habs : |δ * Real.arctan q * fderiv ℝ (bf : E → ℝ) z e₀| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hδ_pos]
        have h1 : |Real.arctan q| * |fderiv ℝ (bf : E → ℝ) z e₀| ≤ (Real.pi / 2) * M_b :=
          mul_le_mul hatan hfe (abs_nonneg _) (by positivity)
        calc δ * |Real.arctan q| * |fderiv ℝ (bf : E → ℝ) z e₀|
            = δ * (|Real.arctan q| * |fderiv ℝ (bf : E → ℝ) z e₀|) := by ring
          _ ≤ δ * ((Real.pi / 2) * M_b) := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
          _ = (Real.pi / 2) * δ * M_b := by ring
          _ ≤ 1 / 2 := hδ_Mb
      linarith [(abs_le.mp habs).1]
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hv0_eq).resolve_left (ne_of_gt hcoef_pos)
    have hv_zero : v = 0 := by rw [hv_e0, hv0, zero_smul]
    exact sub_eq_zero.mp hv_zero
  have hφ_imm : ∀ q ∈ Set.Ici (0 : ℝ), ∀ x,
      Function.Injective (mfderiv surfaceModel surfaceModel (φ q) x) := by
    intro q hq x
    by_cases hxK : x ∈ K_supp
    · have hx_ch : x ∈ (chartAt (EuclideanHalfSpace 2) p).source := hV_sub (hK_sub_V hxK)
      have hx_src : x ∈ c.source := by simpa [c, extChartAt_source] using hx_ch
      have hfx_ch : φ q x ∈ (chartAt (EuclideanHalfSpace 2) p).source :=
        hV_sub (hK_sub_V (hφ_K q hq x hxK))
      -- `c ∘ φ q = φ_loc (q, ·) ∘ c` near `x`
      have hev : (c ∘ φ q) =ᶠ[𝓝 x] (fun y => φ_loc (q, c y)) := by
        filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx_src] with y hy
        dsimp only [Function.comp, φ]
        rw [if_pos hy, c.right_inv (hφ_loc_maps_c q hq y hy)]
      have hφq_md : MDifferentiableAt surfaceModel surfaceModel (φ q) x := by
        have h1 := hφ_sm (q, x) ⟨hq, mem_univ _⟩
        have hin : ContMDiffAt surfaceModel (𝓘(ℝ, ℝ).prod surfaceModel) ∞ (fun z : M => (q, z)) x :=
          contMDiffAt_const.prodMk contMDiffAt_id
        exact ((h1.comp x hin.contMDiffWithinAt (fun z _ => ⟨hq, mem_univ _⟩)).contMDiffAt
          Filter.univ_mem).mdifferentiableAt (by simp)
      have hc_md1 : MDifferentiableAt surfaceModel 𝓘(ℝ, E) c (φ q x) :=
        (contMDiffAt_extChartAt' (I := surfaceModel) (n := ∞) hfx_ch).mdifferentiableAt (by simp)
      have hc_md2 : MDifferentiableAt surfaceModel 𝓘(ℝ, E) c x :=
        (contMDiffAt_extChartAt' (I := surfaceModel) (n := ∞) hx_ch).mdifferentiableAt (by simp)
      have hfloc_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => φ_loc (q, w)) (c x) :=
        ((hφ_loc_sm.comp ((contDiff_const (c := q)).prodMk contDiff_id)).differentiable (by simp) (c x)).mdifferentiableAt
      have hmf_eq : (mfderiv surfaceModel 𝓘(ℝ, E) c (φ q x)).comp
          (mfderiv surfaceModel surfaceModel (φ q) x) =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => φ_loc (q, w)) (c x)).comp
            (mfderiv surfaceModel 𝓘(ℝ, E) c x) := by
        rw [← mfderiv_comp x hc_md1 hφq_md, ← mfderiv_comp x hfloc_md hc_md2]
        exact hev.mfderiv_eq
      -- `mfderiv c x` is injective (its left inverse is `mfderivWithin c.symm`)
      have hc_inj : Function.Injective (mfderiv surfaceModel 𝓘(ℝ, E) c x) := by
        have hcs_md : MDifferentiableWithinAt 𝓘(ℝ, E) surfaceModel c.symm SE (c x) :=
          ((contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) p (c x) (c.map_source hx_src)).mono_of_mem_nhdsWithin
            (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hx_src)).mdifferentiableWithinAt (by simp)
        have hcomp_id : (c.symm ∘ c) =ᶠ[𝓝 x] id := by
          filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx_src] with y hy
          exact c.left_inv hy
        have hcomp_mf : (mfderivWithin 𝓘(ℝ, E) surfaceModel c.symm SE (c x)).comp
            (mfderiv surfaceModel 𝓘(ℝ, E) c x) = ContinuousLinearMap.id ℝ (TangentSpace surfaceModel x) := by
          have h1 : mfderivWithin surfaceModel surfaceModel (c.symm ∘ c) c.source x =
              (mfderivWithin 𝓘(ℝ, E) surfaceModel c.symm SE (c x)).comp
                (mfderivWithin surfaceModel 𝓘(ℝ, E) c c.source x) :=
            mfderivWithin_comp x hcs_md hc_md2.mdifferentiableWithinAt
              (fun y hy => extChartAt_target_subset_range p (c.map_source hy))
              ((isOpen_extChartAt_source p).uniqueMDiffOn x hx_src)
          rw [mfderivWithin_eq_mfderiv ((isOpen_extChartAt_source p).uniqueMDiffOn x hx_src)
            hc_md2] at h1
          have h2 : mfderivWithin surfaceModel surfaceModel (c.symm ∘ c) c.source x =
              mfderiv surfaceModel surfaceModel id x := by
            rw [mfderivWithin_eq_mfderiv ((isOpen_extChartAt_source p).uniqueMDiffOn x hx_src)
              ((mdifferentiableAt_id (I := surfaceModel)).congr_of_eventuallyEq hcomp_id)]
            exact hcomp_id.mfderiv_eq
          rw [h2, mfderiv_id] at h1
          exact h1.symm
        intro v₁ v₂ hv
        have h1 := congr_arg (fun L : TangentSpace surfaceModel x →L[ℝ] TangentSpace surfaceModel x =>
          L v₁ = L v₂) hcomp_mf
        simp only [ContinuousLinearMap.id_apply] at h1
        exact h1.mp (congr_arg (mfderivWithin 𝓘(ℝ, E) surfaceModel c.symm SE (c x)) hv)
      -- Now deduce injectivity of `mfderiv (φ q) x` from `hmf_eq`
      have hfloc_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => φ_loc (q, w)) (c x) =
          fderiv ℝ (fun w : E => φ_loc (q, w)) (c x) := mfderiv_eq_fderiv
      intro v₁ v₂ hv
      have h1 : ((mfderiv surfaceModel 𝓘(ℝ, E) c (φ q x)).comp
          (mfderiv surfaceModel surfaceModel (φ q) x)) v₁ =
          ((mfderiv surfaceModel 𝓘(ℝ, E) c (φ q x)).comp
          (mfderiv surfaceModel surfaceModel (φ q) x)) v₂ := by
        simp [hv]
      rw [hmf_eq] at h1
      simp only [hfloc_eq] at h1
      exact hc_inj (hφ_loc_inj q hq (c x) h1)
    · -- Outside `K_supp`, `φ q = id` near `x`
      have hev : φ q =ᶠ[𝓝 x] id := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        exact hφ_out q y hy
      rw [hev.mfderiv_eq, mfderiv_id]
      exact Function.injective_id
  -- Compute `derivWithin (fun q => r₀ (φ q x)) (Set.Ici 0) 0` for `x ∈ ∂M`!
  have hderiv_val : ∀ x ∈ surfaceModel.boundary M,
      (x ∈ c.source → ∃ c_x : ℝ, 0 < c_x ∧
        derivWithin (fun q : ℝ => r₀ (φ q x)) (Set.Ici 0) 0 = c_x * δ * bf (c x)) ∧
      (x ∉ c.source → derivWithin (fun q : ℝ => r₀ (φ q x)) (Set.Ici 0) 0 = 0) := by
    intro x hx
    constructor
    · intro hx_src
      -- Express `r₀ (φ q x) = (r₀ ∘ c.symm) (φ_loc (q, c x))` for `q ≥ 0`
      -- Compare derivative with `dr r₀ x` via `chart_transition_deriv_boundary`!
      obtain ⟨c_x, hc_x_pos, hc_x⟩ := hr₀_bdry x hx
      obtain ⟨c_tr, hc_tr_pos, hc_tr⟩ := chart_transition_deriv_boundary p x
        (by simpa [c, extChartAt_source] using hx_src) hx
      -- Wait: `r₀ (c.symm z)` has fderiv along `e₀` equal to `(c_x / c_tr) * 1`!
      -- Let's compute directly via chain rule on `M`: `q ↦ φ q x` has chart deriv `(δ * bf (c x)) • e₀`!
      have hcurve_eq : ∀ q : ℝ, r₀ (φ q x) = r₀ (c.symm (φ_loc (q, c x))) := fun q => by
        simp [φ, hx_src]
      have hcurve_fd : HasFDerivAt (fun q : ℝ => φ_loc (q, c x))
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((δ * bf (c x)) • e₀)) 0 := by
        have h1 : HasDerivAt (fun q : ℝ => δ * Real.arctan q * bf (c x)) (δ * bf (c x)) 0 := by
          have ha := Real.hasDerivAt_arctan (0 : ℝ)
          have h2 := (ha.const_mul δ).mul_const (bf (c x))
          simpa using h2
        have h3 : HasFDerivAt (fun q : ℝ => (δ * Real.arctan q * bf (c x)) • e₀)
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((δ * bf (c x)) • e₀)) 0 := by
          have hsm := h1.hasFDerivAt.smul_const e₀
          have hclm : ((ContinuousLinearMap.toSpanSingleton ℝ (δ * bf (c x))).smulRight e₀) =
              ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ((δ * bf (c x)) • e₀) := by
            apply ContinuousLinearMap.ext; intro q
            simp [smul_smul, mul_comm]
          rwa [hclm] at hsm
        exact h3.const_add (c x)
      have hmaps_curve : MapsTo (fun q : ℝ => φ_loc (q, c x)) (Set.Ici (0 : ℝ)) SE :=
        fun q hq => hφ_loc_SE q hq (c x) (extChartAt_target_subset_range p (c.map_source hx_src))
      -- Differentiate `r₀ ∘ c.symm` at `c x` within `SE` via `cx ∘ c.symm` and `dr r₀ x`
      let cx := extChartAt surfaceModel x
      have hr0_cx_fd : HasFDerivWithinAt (fun z : E => r₀ (cx.symm z))
          (c_x • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)) SE (cx x) := by
        have h1 : HasFDerivWithinAt (fun z : E => r₀ (cx.symm z))
            (fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x)) SE (cx x) :=
          ((contMDiffAt_iff.mp (hr₀_sm x)).2.differentiableWithinAt (by simp)).hasFDerivWithinAt
        have hclm : fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x) =
            c_x • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) := by
          apply ContinuousLinearMap.ext; intro u
          have hmd_r0 : MDifferentiableAt surfaceModel 𝓘(ℝ, ℝ) r₀ x := hr₀_sm.mdifferentiable (by simp) x
          have hdef : mfderiv surfaceModel 𝓘(ℝ, ℝ) r₀ x = fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x) := by
            simp only [mfderiv, hmd_r0, ↓reduceIte]; rfl
          have h2 : dr r₀ x u = fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x) u := by
            change lineForm (r₀ x) (mfderiv surfaceModel 𝓘(ℝ, ℝ) r₀ x u) = _
            rw [congr_arg (fun L => L u) hdef]
            exact lineForm_apply (r₀ x) _
          rw [← h2, hc_x u]
          simp
        rwa [hclm] at h1
      -- Transition `ψ := cx ∘ c.symm` at `c x`
      have hmem_tr : c x ∈ (c.symm ≫ cx).source := by
        refine ⟨c.map_source hx_src, ?_⟩
        change c.symm (c x) ∈ cx.source
        rw [c.left_inv hx_src]
        exact mem_extChartAt_source x
      have hψ_fd : HasFDerivWithinAt (cx ∘ c.symm)
          (fderivWithin ℝ (cx ∘ c.symm) SE (c x)) SE (c x) :=
        ((contDiffWithinAt_ext_coord_change (I := surfaceModel) (n := ∞) x p hmem_tr).differentiableWithinAt
          (by simp)).hasFDerivWithinAt
      have htr_nhd : (c.symm ≫ cx).source ∈ 𝓝[SE] (c x) := by
        have h1 := extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hx_src
        have hc_cont : ContinuousWithinAt c.symm SE (c x) :=
          ((continuousOn_extChartAt_symm p).continuousWithinAt (c.map_source hx_src)).mono_of_mem_nhdsWithin h1
        have h2 : c.symm ⁻¹' cx.source ∈ 𝓝[SE] (c x) := by
          refine hc_cont.preimage_mem_nhdsWithin ?_
          rw [c.left_inv hx_src]
          exact (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
        exact inter_mem h1 h2
      have hψ_maps : ∀ᶠ z in 𝓝[SE] (c x), (cx ∘ c.symm) z ∈ SE := by
        filter_upwards [htr_nhd] with z hz
        exact extChartAt_target_subset_range x (cx.map_source hz.2)
      let T : Set E := SE ∩ (cx ∘ c.symm) ⁻¹' SE
      have hT_nhd : T ∈ 𝓝[SE] (c x) := inter_mem self_mem_nhdsWithin hψ_maps
      have hψ0 : (cx ∘ c.symm) (c x) = cx x := by simp [c.left_inv hx_src]
      have hcomp_r0 : HasFDerivWithinAt ((fun z => r₀ (cx.symm z)) ∘ (cx ∘ c.symm))
          ((c_x • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)).comp
            (fderivWithin ℝ (cx ∘ c.symm) SE (c x))) SE (c x) := by
        have h1 : HasFDerivWithinAt (fun z => r₀ (cx.symm z))
            (c_x • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)) SE ((cx ∘ c.symm) (c x)) := by
          rwa [hψ0]
        exact (h1.comp (c x) (hψ_fd.mono inter_subset_left) (fun z hz => hz.2)).mono_of_mem_nhdsWithin hT_nhd
      have hcomp_eq : ((fun z => r₀ (cx.symm z)) ∘ (cx ∘ c.symm)) =ᶠ[𝓝[SE] (c x)] (fun z => r₀ (c.symm z)) := by
        filter_upwards [htr_nhd] with z hz
        have hz2 : c.symm z ∈ cx.source := hz.2
        change r₀ (cx.symm (cx (c.symm z))) = r₀ (c.symm z)
        rw [cx.left_inv hz2]
      have hr0_c_fd : HasFDerivWithinAt (fun z : E => r₀ (c.symm z))
          ((c_x • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)).comp
            (fderivWithin ℝ (cx ∘ c.symm) SE (c x))) SE (c x) :=
        hcomp_r0.congr_of_eventuallyEq hcomp_eq.symm (by simp [cx.left_inv (mem_extChartAt_source x), c.left_inv hx_src])
      -- Now evaluate `(fderivWithin (cx ∘ c.symm) SE (c x) e₀) 0 = c_tr⁻¹ > 0`!
      have hinv_e0 : (fderivWithin ℝ (cx ∘ c.symm) SE (c x) e₀) 0 = c_tr⁻¹ := by
        -- From `c ∘ cx.symm` composed with `cx ∘ c.symm = id` near `c x`
        have hmem_fwd : cx x ∈ (cx.symm ≫ c).source := by
          refine ⟨mem_extChartAt_target x, ?_⟩
          change cx.symm (cx x) ∈ c.source
          rw [cx.left_inv (mem_extChartAt_source x)]
          exact hx_src
        have hfwd_fd : HasFDerivWithinAt (c ∘ cx.symm)
            (fderivWithin ℝ (c ∘ cx.symm) SE (cx x)) SE (cx x) :=
          ((contDiffWithinAt_ext_coord_change (I := surfaceModel) (n := ∞) p x hmem_fwd).differentiableWithinAt
            (by simp)).hasFDerivWithinAt
        have hcomp_id : ((c ∘ cx.symm) ∘ (cx ∘ c.symm)) =ᶠ[𝓝[SE] (c x)] id := by
          filter_upwards [htr_nhd] with z hz
          have hz1 : z ∈ c.target := hz.1
          have hz2 : c.symm z ∈ cx.source := hz.2
          change c (cx.symm (cx (c.symm z))) = z
          rw [cx.left_inv hz2, c.right_inv hz1]
        have hcomp_id_fd : HasFDerivWithinAt ((c ∘ cx.symm) ∘ (cx ∘ c.symm))
            ((fderivWithin ℝ (c ∘ cx.symm) SE (cx x)).comp
              (fderivWithin ℝ (cx ∘ c.symm) SE (c x))) SE (c x) := by
          have h1 : HasFDerivWithinAt (c ∘ cx.symm)
              (fderivWithin ℝ (c ∘ cx.symm) SE (cx x)) SE ((cx ∘ c.symm) (c x)) := by
            rwa [hψ0]
          exact (h1.comp (c x) (hψ_fd.mono inter_subset_left) (fun z hz => hz.2)).mono_of_mem_nhdsWithin hT_nhd
        have huniq := surfaceModel.uniqueDiffOn (c x)
          (extChartAt_target_subset_range p (c.map_source hx_src))
        have hid_fd : HasFDerivWithinAt ((c ∘ cx.symm) ∘ (cx ∘ c.symm))
            (ContinuousLinearMap.id ℝ E) SE (c x) :=
          (hasFDerivWithinAt_id (c x) SE).congr_of_eventuallyEq hcomp_id (by simp [c.left_inv hx_src, cx.left_inv (mem_extChartAt_source x)])
        have hprod_id := (hcomp_id_fd.fderivWithin huniq).symm.trans (hid_fd.fderivWithin huniq)
        have h1 := congr_arg (fun L : E →L[ℝ] E => (L e₀) 0) hprod_id
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, e₀,
          PiLp.single_apply, ite_true] at h1
        rw [hc_tr] at h1
        have hmul : c_tr * (fderivWithin ℝ (cx ∘ c.symm) SE (c x) e₀) 0 = 1 := h1
        exact eq_inv_of_mul_eq_one_right hmul
      -- Compose `hr0_c_fd` with `hcurve_fd`!
      have hφ0 : φ_loc (0, c x) = c x := by simp [φ_loc]
      have hr0_c_fd' : HasFDerivWithinAt (fun z : E => r₀ (c.symm z))
          ((c_x • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)).comp
            (fderivWithin ℝ (cx ∘ c.symm) SE (c x))) SE (φ_loc (0, c x)) := by
        rwa [hφ0]
      have htot := HasFDerivWithinAt.comp 0 hr0_c_fd'
        (hcurve_fd.hasFDerivWithinAt (s := Set.Ici (0 : ℝ))) hmaps_curve
      have hdw := htot.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
      refine ⟨c_x * c_tr⁻¹, mul_pos hc_x_pos (inv_pos.mpr hc_tr_pos), ?_⟩
      have heq_fn : (fun q : ℝ => r₀ (φ q x)) = (fun z : E => r₀ (c.symm z)) ∘ (fun q => φ_loc (q, c x)) := by
        funext q; exact hcurve_eq q
      rw [heq_fn, hdw]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, one_smul,
        map_smul]
      change δ * bf (c x) * (c_x * ((fderivWithin ℝ (cx ∘ c.symm) SE (c x) e₀) 0)) =
        c_x * c_tr⁻¹ * δ * bf (c x)
      rw [hinv_e0]
      ring
    · intro hx_nsrc
      have hconst : (fun q : ℝ => r₀ (φ q x)) = fun _ => r₀ x := by
        funext q; simp [φ, hx_nsrc]
      rw [hconst, (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (r₀ x)).derivWithin (uniqueDiffWithinAt_Ici 0)]
  refine ⟨φ, W, K_supp, hW_open, hpW, hW_sub_V, hK_comp, hK_sub_V,
    hφ_sm, hφ_zero, hφ_out, hφ_K, hφ_imm, ?_, ?_⟩
  · intro x hx
    by_cases hsrc : x ∈ c.source
    · obtain ⟨c_x, hc_pos, hval⟩ := (hderiv_val x hx).1 hsrc
      rw [hval]
      exact mul_nonneg (mul_nonneg (le_of_lt hc_pos) (le_of_lt hδ_pos)) (hb_nonneg (c x))
    · rw [(hderiv_val x hx).2 hsrc]
  · intro x ⟨hxW, hx⟩
    obtain ⟨c_x, hc_pos, hval⟩ := (hderiv_val x hx).1 hxW.1
    rw [hval]
    have hbf1 : bf (c x) = 1 :=
      bf.one_of_mem_closedBall (Metric.ball_subset_closedBall hxW.2)
    rw [hbf1, mul_one]
    exact mul_pos hc_pos hδ_pos

/-- Global inward push `Φ : ℝ → M → M` that is `C^∞` on `[0, ∞) × M`, equals `id` at `q = 0`,
is an immersion in `x` for every `q ≥ 0`, and has strictly positive inward derivative
`∂_q|_{q=0} r₀ (Φ q x) > 0` at every boundary point `x ∈ ∂M`. -/
lemma exists_global_inward_push {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M]
    {r₀ : M → ℝ} (hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀)
    (hr₀_bdry : ∀ x ∈ surfaceModel.boundary M,
      ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr r₀ x u = c_x * u 0) :
    ∃ Φ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
        (fun a : ℝ × M => Φ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ q ∈ Set.Ici (0 : ℝ), ∀ x,
        Function.Injective (mfderiv surfaceModel surfaceModel (Φ q) x)) ∧
      (∀ x ∈ surfaceModel.boundary M,
        0 < derivWithin (fun q : ℝ => r₀ (Φ q x)) (Set.Ici 0) 0) := by
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := surfaceModel.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  let KE : CompactExhaustion M := CompactExhaustion.choice M
  -- Shifted compact exhaustion `C 0 = ∅`, `C (n+1) = KE n`
  let C : ℕ → Set M := fun n => match n with | 0 => ∅ | n + 1 => KE n
  have hC_comp : ∀ n, IsCompact (C n) := fun n => by
    cases n with | zero => exact isCompact_empty | succ k => exact KE.isCompact k
  have hC_sub_int : ∀ n, C n ⊆ interior (C (n + 1)) := fun n => by
    cases n with | zero => exact empty_subset _ | succ k => exact KE.subset_interior_succ k
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun n =>
    (hC_sub_int n).trans interior_subset
  have hC_union : ⋃ n, C n = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (KE.iUnion_eq.symm ▸ mem_univ x)
    exact ⟨k + 1, hk⟩
  -- Compact shells `S n = C (n+1) \ interior (C n)` and open neighborhoods `O n = interior (C (n+2)) \ C (n-1)`
  let S : ℕ → Set M := fun n => C (n + 1) \ interior (C n)
  let O : ℕ → Set M := fun n => interior (C (n + 2)) \ C (n - 1)
  have hS_comp : ∀ n, IsCompact (S n) := fun n => (hC_comp (n + 1)).diff isOpen_interior
  have hO_open : ∀ n, IsOpen (O n) := fun n => isOpen_interior.sdiff (hC_comp (n - 1)).isClosed
  have hS_sub_O : ∀ n, S n ⊆ O n := by
    intro n x ⟨hx1, hx2⟩
    refine ⟨hC_sub_int (n + 1) hx1, ?_⟩
    cases n with
    | zero => exact notMem_empty x
    | succ k => exact fun h => hx2 (hC_sub_int k h)
  have hO_disj : ∀ m n : ℕ, m + 3 ≤ n → Disjoint (O m) (O n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    have h1 : x ∈ C (m + 2) := interior_subset hxm.1
    have hle : m + 2 ≤ n - 1 := by omega
    have h2 : C (m + 2) ⊆ C (n - 1) := hC_mono hle
    exact hxn.2 (h2 h1)
  have hS_cover : ∀ x : M, ∃ n : ℕ, x ∈ S n := by
    intro x
    have hex : ∃ n, x ∈ C (n + 1) := by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hC_union.symm ▸ mem_univ x)
      cases k with
      | zero => exact False.elim hk
      | succ n => exact ⟨n, hk⟩
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hn : Nat.find hex with
    | zero => simp [C]
    | succ k =>
      intro hmem
      have hlt : k < Nat.find hex := by omega
      exact Nat.find_min hex hlt (interior_subset hmem)
  -- For each `n : ℕ`, cover `S n ∩ ∂M` by finitely many elementary pushes inside `O n` and compose them!
  have hbdry_closed : IsClosed (surfaceModel.boundary M) := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    let cx := extChartAt surfaceModel x
    have hx_pos : 0 < (cx x) 0 := by
      have hge := extChart_zero_nonneg x x (mem_chart_source _ x)
      have hne : (cx x) 0 ≠ 0 := fun h0 => hx ((mem_boundary_iff_extChart_zero x x (mem_chart_source _ x)).mpr h0)
      exact lt_of_le_of_ne hge (Ne.symm hne)
    let U := cx.source ∩ cx ⁻¹' {z : E | 0 < z 0}
    refine ⟨U, ?_, ?_, ⟨mem_extChartAt_source x, hx_pos⟩⟩
    · intro y ⟨hy_src, hy_pos⟩ hy_bdry
      have h0 := (mem_boundary_iff_extChart_zero x y (by simpa [cx, extChartAt_source] using hy_src)).mp hy_bdry
      exact ne_of_gt hy_pos h0
    · exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)
  have hshell_push : ∀ n : ℕ, ∃ (ψ : ℝ → M → M) (K_n : Set M),
      IsCompact K_n ∧ K_n ⊆ O n ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
        (fun a : ℝ × M => ψ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
      (∀ x, ψ 0 x = x) ∧
      (∀ q, ∀ x ∉ K_n, ψ q x = x) ∧
      (∀ q ∈ Set.Ici (0 : ℝ), ∀ x ∈ K_n, ψ q x ∈ K_n) ∧
      (∀ q ∈ Set.Ici (0 : ℝ), ∀ x, Function.Injective (mfderiv surfaceModel surfaceModel (ψ q) x)) ∧
      (∀ x ∈ surfaceModel.boundary M, 0 ≤ derivWithin (fun q : ℝ => r₀ (ψ q x)) (Set.Ici 0) 0) ∧
      (∀ x ∈ S n ∩ surfaceModel.boundary M, 0 < derivWithin (fun q : ℝ => r₀ (ψ q x)) (Set.Ici 0) 0) := by
    intro n
    have hSnB_comp : IsCompact (S n ∩ surfaceModel.boundary M) :=
      (hS_comp n).inter_right hbdry_closed
    have hloc : ∀ p ∈ S n ∩ surfaceModel.boundary M,
        ∃ (φ : ℝ → M → M) (W K_p : Set M),
          IsOpen W ∧ p ∈ W ∧ W ⊆ O n ∧
          IsCompact K_p ∧ K_p ⊆ O n ∧
          ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
            (fun a : ℝ × M => φ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
          (∀ x, φ 0 x = x) ∧
          (∀ q, ∀ x ∉ K_p, φ q x = x) ∧
          (∀ q ∈ Set.Ici (0 : ℝ), ∀ x ∈ K_p, φ q x ∈ K_p) ∧
          (∀ q ∈ Set.Ici (0 : ℝ), ∀ x, Function.Injective (mfderiv surfaceModel surfaceModel (φ q) x)) ∧
          (∀ x ∈ surfaceModel.boundary M, 0 ≤ derivWithin (fun q : ℝ => r₀ (φ q x)) (Set.Ici 0) 0) ∧
          (∀ x ∈ W ∩ surfaceModel.boundary M, 0 < derivWithin (fun q : ℝ => r₀ (φ q x)) (Set.Ici 0) 0) := by
      intro p ⟨hpS, hpB⟩
      let V := O n ∩ (chartAt (EuclideanHalfSpace 2) p).source
      obtain ⟨φ, W, K_p, hW_open, hpW, hWV, hKp_comp, hKpV, hsm, h0, hout, hK, himm, hnn, hpos⟩ :=
        exists_elem_push hr₀_sm hr₀_bdry p hpB V
          ((hO_open n).inter (chartAt (EuclideanHalfSpace 2) p).open_source)
          ⟨hS_sub_O n hpS, mem_chart_source _ p⟩ inter_subset_right
      exact ⟨φ, W, K_p, hW_open, hpW, hWV.trans inter_subset_left, hKp_comp,
        hKpV.trans inter_subset_left, hsm, h0, hout, hK, himm, hnn, hpos⟩
    -- Extract finite subcover of `S n ∩ ∂M`
    choose φ_p W_p K_p hWp_open hpWp hWp_sub hKp_comp hKp_sub hφ_sm hφ_0 hφ_out hφ_K hφ_imm hφ_nn hφ_pos using hloc
    let idx := { p : M // p ∈ S n ∩ surfaceModel.boundary M }
    have hcov : S n ∩ surfaceModel.boundary M ⊆ ⋃ p : idx, W_p p.1 p.2 := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hpWp x hx⟩
    obtain ⟨F, hF_cov⟩ := hSnB_comp.elim_finite_subcover (fun p : idx => W_p p.1 p.2)
      (fun p => hWp_open p.1 p.2) hcov
    -- Induct on `F : Finset idx` using `Finset.cons_induction` to compose the pushes!
    suffices hfin : ∀ G : Finset idx, ∃ (ψ : ℝ → M → M) (K_G : Set M),
        IsCompact K_G ∧ K_G ⊆ O n ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
          (fun a : ℝ × M => ψ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
        (∀ x, ψ 0 x = x) ∧
        (∀ q, ∀ x ∉ K_G, ψ q x = x) ∧
        (∀ q ∈ Set.Ici (0 : ℝ), ∀ x ∈ K_G, ψ q x ∈ K_G) ∧
        (∀ q ∈ Set.Ici (0 : ℝ), ∀ x, Function.Injective (mfderiv surfaceModel surfaceModel (ψ q) x)) ∧
        (∀ x ∈ surfaceModel.boundary M, 0 ≤ derivWithin (fun q : ℝ => r₀ (ψ q x)) (Set.Ici 0) 0) ∧
        (∀ x ∈ (⋃ p ∈ G, W_p p.1 p.2) ∩ surfaceModel.boundary M,
          0 < derivWithin (fun q : ℝ => r₀ (ψ q x)) (Set.Ici 0) 0) by
      obtain ⟨ψ, K_G, hKG_c, hKG_s, hsm, h0, hout, hK, himm, hnn, hpos⟩ := hfin F
      exact ⟨ψ, K_G, hKG_c, hKG_s, hsm, h0, hout, hK, himm, hnn,
        fun x hx => hpos x ⟨hF_cov hx, hx.2⟩⟩
    intro G
    refine Finset.cons_induction ?_ ?_ G
    · refine ⟨fun _ x => x, ∅, isCompact_empty, empty_subset _,
        contMDiff_snd.contMDiffOn, fun _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ h => False.elim h,
        fun _ _ x => by change Function.Injective (mfderiv surfaceModel surfaceModel id x); rw [mfderiv_id]; exact Function.injective_id,
        fun x _ => by
          change 0 ≤ derivWithin (fun _ : ℝ => r₀ x) (Set.Ici 0) 0
          rw [(hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (r₀ x)).derivWithin (uniqueDiffWithinAt_Ici 0)],
        fun x hx => by simp at hx⟩
    · intro a s ha ⟨ψ, K_s, hKs_c, hKs_s, hψ_sm, hψ_0, hψ_out, hψ_K, hψ_imm, hψ_nn, hψ_pos⟩
      obtain ⟨hsm, h0, himm, hadd⟩ := push_comp hr₀_sm
        (hφ_sm a.1 a.2) hψ_sm (hφ_0 a.1 a.2) hψ_0 (hφ_imm a.1 a.2) hψ_imm
      refine ⟨fun q x => φ_p a.1 a.2 q (ψ q x), K_p a.1 a.2 ∪ K_s,
        (hKp_comp a.1 a.2).union hKs_c, Set.union_subset (hKp_sub a.1 a.2) hKs_s,
        hsm, h0, ?_, ?_, himm, ?_, ?_⟩
      · intro q x hx
        dsimp only
        rw [mem_union, not_or] at hx
        have h1 : ψ q x = x := hψ_out q x hx.2
        have h2 : φ_p a.1 a.2 q x = x := hφ_out a.1 a.2 q x hx.1
        rw [h1, h2]
      · intro q hq x hx
        dsimp only
        rcases hx with hxa | hxs
        · by_cases hxs' : x ∈ K_s
          · by_cases hψa : ψ q x ∈ K_p a.1 a.2
            · exact Or.inl (hφ_K a.1 a.2 q hq _ hψa)
            · have h1 := hφ_out a.1 a.2 q (ψ q x) hψa
              rw [h1]; exact Or.inr (hψ_K q hq x hxs')
          · have h1 := hψ_out q x hxs'
            rw [h1]; exact Or.inl (hφ_K a.1 a.2 q hq x hxa)
        · by_cases hψa : ψ q x ∈ K_p a.1 a.2
          · exact Or.inl (hφ_K a.1 a.2 q hq _ hψa)
          · have h1 := hφ_out a.1 a.2 q (ψ q x) hψa
            rw [h1]; exact Or.inr (hψ_K q hq x hxs)
      · intro x hx
        rw [hadd x]
        exact add_nonneg (hφ_nn a.1 a.2 x hx) (hψ_nn x hx)
      · intro x ⟨hxU, hxB⟩
        rw [hadd x]
        simp only [Finset.mem_cons, mem_iUnion, exists_prop] at hxU
        rcases hxU with ⟨b, hb | hb, hxWp⟩
        · subst hb
          exact add_pos_of_pos_of_nonneg (hφ_pos b.1 b.2 x ⟨hxWp, hxB⟩) (hψ_nn x hxB)
        · exact add_pos_of_nonneg_of_pos (hφ_nn a.1 a.2 x hxB)
            (hψ_pos x ⟨Set.mem_biUnion hb hxWp, hxB⟩)
  choose ψ_n K_n hKn_comp hKn_sub hψn_sm hψn_0 hψn_out hψn_K hψn_imm hψn_nn hψn_pos using hshell_push
  -- Assemble 3 disjoint-shell global pushes `Ψ r` (`r = 0, 1, 2`)
  have hmod_push : ∀ r : Fin 3, ∃ Ψ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
        (fun a : ℝ × M => Ψ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
      (∀ x, Ψ 0 x = x) ∧
      (∀ q ∈ Set.Ici (0 : ℝ), ∀ x, Function.Injective (mfderiv surfaceModel surfaceModel (Ψ q) x)) ∧
      (∀ x ∈ surfaceModel.boundary M, 0 ≤ derivWithin (fun q : ℝ => r₀ (Ψ q x)) (Set.Ici 0) 0) ∧
      (∀ m : ℕ, ∀ x ∈ S (3 * m + r.1) ∩ surfaceModel.boundary M,
        0 < derivWithin (fun q : ℝ => r₀ (Ψ q x)) (Set.Ici 0) 0) := by
    intro r
    let Ψ : ℝ → M → M := fun q x =>
      @dite _ (∃ m : ℕ, x ∈ O (3 * m + r.1)) (Classical.propDecidable _)
        (fun h => ψ_n (3 * h.choose + r.1) q x) (fun _ => x)
    have hΨ_eq_O : ∀ m : ℕ, ∀ q : ℝ, ∀ x ∈ O (3 * m + r.1), Ψ q x = ψ_n (3 * m + r.1) q x := by
      intro m q x hx
      have hex : ∃ k : ℕ, x ∈ O (3 * k + r.1) := ⟨m, hx⟩
      dsimp only [Ψ]
      rw [dif_pos hex]
      have hkm : hex.choose = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Set.disjoint_left.mp (hO_disj (3 * hex.choose + r.1) (3 * m + r.1) (by omega))
            hex.choose_spec hx
        · exact Set.disjoint_left.mp (hO_disj (3 * m + r.1) (3 * hex.choose + r.1) (by omega))
            hx hex.choose_spec
      rw [hkm]
    -- The union `⋃ m, K_n (3 * m + r.1)` is CLOSED (locally finite union of compact sets)
    let U_K : Set M := ⋃ m : ℕ, K_n (3 * m + r.1)
    have hUK_closed : IsClosed U_K := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (hC_union.symm ▸ mem_univ x)
      -- Inside `interior (C (N + 1))`, only `m` with `3 * m + r.1 ≤ N + 1` can meet `x`!
      let F_bad : Set M := ⋃ m ∈ Finset.range (N + 2), K_n (3 * m + r.1)
      have hF_closed : IsClosed F_bad :=
        (Finset.range (N + 2)).finite_toSet.isClosed_biUnion fun m _ => (hKn_comp (3 * m + r.1)).isClosed
      refine ⟨interior (C (N + 1)) \ F_bad, ?_, isOpen_interior.sdiff hF_closed,
        ⟨hC_sub_int N hN, fun hmem => hx (by
          simp only [F_bad, mem_iUnion, exists_prop] at hmem
          obtain ⟨m, _, hm⟩ := hmem
          exact Set.mem_iUnion.mpr ⟨m, hm⟩)⟩⟩
      intro y ⟨hy1, hy2⟩ hyUK
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hyUK
      by_cases hmlt : m < N + 2
      · exact hy2 (Set.mem_biUnion (Finset.mem_range.mpr hmlt) hm)
      · have hO := hKn_sub (3 * m + r.1) hm
        have hle : N + 1 ≤ 3 * m + r.1 - 1 := by omega
        have hsub : C (N + 1) ⊆ C (3 * m + r.1 - 1) := hC_mono hle
        exact hO.2 (hsub (interior_subset hy1))
    have hΨ_eq_id : ∀ q : ℝ, ∀ x ∉ U_K, Ψ q x = x := by
      intro q x hx
      dsimp only [Ψ]
      rcases Classical.em (∃ m : ℕ, x ∈ O (3 * m + r.1)) with hex | hex
      · rw [dif_pos hex]
        apply hψn_out (3 * hex.choose + r.1) q x
        intro hmem
        exact hx (Set.mem_iUnion.mpr ⟨hex.choose, hmem⟩)
      · rw [dif_neg hex]
    refine ⟨Ψ, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨q, x⟩ ⟨hq, _⟩
      by_cases hxK : x ∈ U_K
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxK
        have hxO : x ∈ O (3 * m + r.1) := hKn_sub (3 * m + r.1) hm
        have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ O (3 * m + r.1)) := isOpen_univ.prod (hO_open (3 * m + r.1))
        refine (hψn_sm (3 * m + r.1) (q, x) ⟨hq, mem_univ _⟩).congr_of_eventuallyEq ?_
          (hΨ_eq_O m q x hxO)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ q, hxO⟩)] with a ha
        exact hΨ_eq_O m a.1 a.2 ha.2
      · have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ U_Kᶜ) := isOpen_univ.prod hUK_closed.isOpen_compl
        refine contMDiffWithinAt_snd.congr_of_eventuallyEq ?_ (hΨ_eq_id q x hxK)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ q, hxK⟩)] with a ha
        exact hΨ_eq_id a.1 a.2 ha.2
    · intro x
      dsimp only [Ψ]
      rcases Classical.em (∃ m : ℕ, x ∈ O (3 * m + r.1)) with hex | hex
      · rw [dif_pos hex]
        exact hψn_0 (3 * hex.choose + r.1) x
      · rw [dif_neg hex]
    · intro q hq x
      by_cases hxK : x ∈ U_K
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxK
        have hxO : x ∈ O (3 * m + r.1) := hKn_sub (3 * m + r.1) hm
        have hev : Ψ q =ᶠ[𝓝 x] ψ_n (3 * m + r.1) q := by
          filter_upwards [(hO_open (3 * m + r.1)).mem_nhds hxO] with y hy
          exact hΨ_eq_O m q y hy
        rw [hev.mfderiv_eq]
        exact hψn_imm (3 * m + r.1) q hq x
      · have hev : Ψ q =ᶠ[𝓝 x] id := by
          filter_upwards [hUK_closed.isOpen_compl.mem_nhds hxK] with y hy
          exact hΨ_eq_id q y hy
        rw [hev.mfderiv_eq, mfderiv_id]
        exact Function.injective_id
    · intro x hx
      rcases Classical.em (∃ m : ℕ, x ∈ O (3 * m + r.1)) with hex | hex
      · obtain ⟨m, hm⟩ := hex
        have heq : (fun q : ℝ => r₀ (Ψ q x)) = fun q => r₀ (ψ_n (3 * m + r.1) q x) := by
          funext q; rw [hΨ_eq_O m q x hm]
        rw [heq]
        exact hψn_nn (3 * m + r.1) x hx
      · have hconst : (fun q : ℝ => r₀ (Ψ q x)) = fun _ => r₀ x := by
          funext q; dsimp only [Ψ]; rw [dif_neg hex]
        rw [hconst, (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (r₀ x)).derivWithin (uniqueDiffWithinAt_Ici 0)]
    · intro m x ⟨hxS, hxB⟩
      have hxO : x ∈ O (3 * m + r.1) := hS_sub_O (3 * m + r.1) hxS
      have heq : (fun q : ℝ => r₀ (Ψ q x)) = fun q => r₀ (ψ_n (3 * m + r.1) q x) := by
        funext q; rw [hΨ_eq_O m q x hxO]
      rw [heq]
      exact hψn_pos (3 * m + r.1) x ⟨hxS, hxB⟩
  choose Ψ hΨ_sm hΨ_0 hΨ_imm hΨ_nn hΨ_pos using hmod_push
  obtain ⟨h12_sm, h12_0, h12_imm, h12_add⟩ := push_comp hr₀_sm
    (hΨ_sm 1) (hΨ_sm 2) (hΨ_0 1) (hΨ_0 2) (hΨ_imm 1) (hΨ_imm 2)
  obtain ⟨h012_sm, h012_0, h012_imm, h012_add⟩ := push_comp hr₀_sm
    (hΨ_sm 0) h12_sm (hΨ_0 0) h12_0 (hΨ_imm 0) h12_imm
  refine ⟨fun q x => Ψ 0 q (Ψ 1 q (Ψ 2 q x)), h012_sm, h012_0, h012_imm, ?_⟩
  intro x hxB
  rw [h012_add x, h12_add x]
  obtain ⟨n, hn⟩ := hS_cover x
  have hnn0 := hΨ_nn 0 x hxB
  have hnn1 := hΨ_nn 1 x hxB
  have hnn2 := hΨ_nn 2 x hxB
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hpos0 : 0 < derivWithin (fun q : ℝ => r₀ (Ψ 0 q x)) (Set.Ici 0) 0 := by
      apply hΨ_pos 0 (n / 3) x
      have heq : 3 * (n / 3) + (0 : Fin 3).1 = n := by omega
      rw [heq]; exact ⟨hn, hxB⟩
    linarith
  · have hpos1 : 0 < derivWithin (fun q : ℝ => r₀ (Ψ 1 q x)) (Set.Ici 0) 0 := by
      apply hΨ_pos 1 (n / 3) x
      have heq : 3 * (n / 3) + (1 : Fin 3).1 = n := by omega
      rw [heq]; exact ⟨hn, hxB⟩
    linarith
  · have hpos2 : 0 < derivWithin (fun q : ℝ => r₀ (Ψ 2 q x)) (Set.Ici 0) 0 := by
      apply hΨ_pos 2 (n / 3) x
      have heq : 3 * (n / 3) + (2 : Fin 3).1 = n := by omega
      rw [heq]; exact ⟨hn, hxB⟩
    linarith

/-! ### Section 4b: Slow cutoff, clamp map, 2×2 chart inverse, and rescaled defining function + immersion `F` -/

/-- Smooth 1D slow cutoff `χ₀ : ℝ → [0, 1]` equal to `1` on `(-∞, 1/2]`, `0` on `[R_cut, ∞)`,
with `|deriv χ₀ t| ≤ 1/4` everywhere. -/
lemma exists_slow_cutoff :
    ∃ (R_cut : ℝ) (χ₀ : ℝ → ℝ),
      1 < R_cut ∧
      ContDiff ℝ ∞ χ₀ ∧
      (∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1) ∧
      (∀ t, t ≤ 1 / 2 → χ₀ t = 1) ∧
      (∀ t, R_cut ≤ t → χ₀ t = 0) ∧
      (∀ t, |deriv χ₀ t| ≤ 1 / 4) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let β : ℝ → ℝ := fun t => if t ≤ 0 then 1 else b (t + 1 / 2)
  have hβ_one : ∀ t, t ≤ 1 / 2 → β t = 1 := by
    intro t ht
    dsimp only [β]
    split_ifs with h0
    · rfl
    · push Not at h0
      refine b.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      constructor <;> linarith
  have hβ_zero : ∀ t, 3 / 2 ≤ t → β t = 0 := by
    intro t ht
    dsimp only [β]
    rw [if_neg (by linarith)]
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hβ_sm : ContDiff ℝ ∞ β := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < 1 / 2
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with u hu
      exact hβ_one u (le_of_lt hu)
    · push Not at ht
      have hpos : (0 : ℝ) < t := by linarith
      have hsm_b : ContDiffAt ℝ ∞ (fun u : ℝ => b (u + 1 / 2)) t :=
        (b.contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt
      refine hsm_b.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with u hu
      dsimp only [β]
      rw [if_neg (not_le.mpr hu)]
  have hβ_bounds : ∀ t, 0 ≤ β t ∧ β t ≤ 1 := by
    intro t
    dsimp only [β]
    split_ifs
    · exact ⟨by norm_num, le_rfl⟩
    · exact ⟨b.nonneg, b.le_one⟩
  have hβ_deriv_cont : Continuous (fun t : ℝ => |deriv β t|) :=
    (hβ_sm.continuous_deriv (by simp)).abs
  obtain ⟨t_max, _, ht_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ hβ_deriv_cont.continuousOn
  let M_β : ℝ := |deriv β t_max| + 1
  have hMβ_ge1 : 1 ≤ M_β := by have := abs_nonneg (deriv β t_max); linarith
  have hMβ_pos : 0 < M_β := by linarith
  have hβ_deriv_le : ∀ t : ℝ, |deriv β t| ≤ M_β := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 2
    · have hle : |deriv β t| ≤ |deriv β t_max| := ht_max ht
      linarith
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have hd0 : deriv β t = 0 := by
        rcases ht with hlt | hgt
        · have hev : β =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 2)] with u hu
            exact hβ_one u (le_of_lt hu)
          rw [hev.deriv_eq, deriv_const]
        · have hev : β =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds (by linarith : 3 / 2 < t)] with u hu
            exact hβ_zero u (le_of_lt hu)
          rw [hev.deriv_eq, deriv_const]
      rw [hd0, abs_zero]
      exact le_of_lt hMβ_pos
  let L : ℝ := 4 * M_β
  have hL_pos : 0 < L := by positivity
  let R_cut : ℝ := 1 / 2 + (3 / 2) * L
  let χ₀ : ℝ → ℝ := fun t => β ((t - 1 / 2) / L)
  refine ⟨R_cut, χ₀, by dsimp [R_cut, L]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · exact hβ_sm.comp ((contDiff_id.sub contDiff_const).div_const L)
  · intro t; exact hβ_bounds _
  · intro t ht
    refine hβ_one _ ?_
    have h1 : (t - 1 / 2) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hL_pos)
    linarith
  · intro t ht
    refine hβ_zero _ ?_
    rw [le_div_iff₀ hL_pos]
    dsimp [R_cut] at ht
    linarith
  · intro t
    have hhd : HasDerivAt χ₀ (deriv β ((t - 1 / 2) / L) * L⁻¹) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u - 1 / 2) / L) L⁻¹ t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).div_const L
      exact (hβ_sm.differentiable (by simp) _).hasDerivAt.comp t h1
    rw [hhd.deriv, abs_mul, abs_inv, abs_of_pos hL_pos]
    have h1 := hβ_deriv_le ((t - 1 / 2) / L)
    calc |deriv β ((t - 1 / 2) / L)| * L⁻¹ ≤ M_β * L⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hL_pos))
      _ = 1 / 4 := by dsimp [L]; field_simp [ne_of_gt hMβ_pos]

/-- Smooth 1D clamping map `κ : ℝ → (1/16, 7/16)` equal to `id` on `[1/8, 3/8]`. -/
lemma exists_clamp_map :
    ∃ κ : ℝ → ℝ,
      ContDiff ℝ ∞ κ ∧
      (∀ s, κ s ∈ Set.Ioo (1 / 16 : ℝ) (7 / 16 : ℝ)) ∧
      (∀ s ∈ Set.Icc (1 / 8 : ℝ) (3 / 8 : ℝ), κ s = s) := by
  let bm : ContDiffBump (1 / 4 : ℝ) := ⟨1 / 8, 3 / 16, by norm_num, by norm_num⟩
  let κ : ℝ → ℝ := fun s => bm s * s + (1 - bm s) * (1 / 4)
  refine ⟨κ, bm.contDiff.mul contDiff_id |>.add ((contDiff_const.sub bm.contDiff).mul contDiff_const), ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ Metric.ball (1 / 4 : ℝ) (3 / 16)
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have h0 : 0 ≤ bm s := bm.nonneg
      have h1 : bm s ≤ 1 := bm.le_one
      constructor <;> dsimp only [κ] <;> nlinarith
    · have h0 : bm s = 0 := bm.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hs)
      dsimp only [κ]
      rw [h0]; norm_num
  · intro s hs
    have h1 : bm s = 1 := by
      refine bm.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    dsimp only [κ]
    rw [h1]; ring

/-- Explicit 2×2 determinant and inverse application on `E = EuclideanSpace ℝ (Fin 2)`. -/
def det2 (A : E →L[ℝ] E) : ℝ :=
  let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  (A e0) 0 * (A e1) 1 - (A e1) 0 * (A e0) 1

def inv2Apply (A : E →L[ℝ] E) (w : E) : E :=
  let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  (det2 A)⁻¹ • (((A e1) 1 * w 0 - (A e1) 0 * w 1) • e0 +
    (-((A e0) 1) * w 0 + (A e0) 0 * w 1) • e1)

lemma det2_id : det2 (ContinuousLinearMap.id ℝ E) = 1 := by
  simp [det2]

lemma inv2Apply_id (w : E) : inv2Apply (ContinuousLinearMap.id ℝ E) w = w := by
  ext i; fin_cases i <;> simp [inv2Apply, det2]

lemma apply_inv2Apply (A : E →L[ℝ] E) (w : E) (h : det2 A ≠ 0) :
    A (inv2Apply A w) = w := by
  dsimp only [inv2Apply]
  rw [map_smul, map_add, map_smul, map_smul]
  ext i; fin_cases i
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.zero_eta]
    dsimp only [det2] at h ⊢
    field_simp [h]; ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.mk_one]
    dsimp only [det2] at h ⊢
    field_simp [h]; ring

lemma continuous_det2 : Continuous det2 := by
  have hev : ∀ i j : Fin 2, Continuous (fun A : E →L[ℝ] E => (A (EuclideanSpace.single i 1)) j) := fun i j =>
    (EuclideanSpace.proj j).continuous.comp (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1)).continuous
  exact ((hev 0 0).mul (hev 1 1)).sub ((hev 1 0).mul (hev 0 1))

lemma continuousAt_inv2Apply (A₀ : E →L[ℝ] E) (w₀ : E) (h : det2 A₀ ≠ 0) :
    ContinuousAt (fun p : (E →L[ℝ] E) × E => inv2Apply p.1 p.2) (A₀, w₀) := by
  have hev : ∀ i j : Fin 2,
      Continuous (fun p : (E →L[ℝ] E) × E => (p.1 (EuclideanSpace.single i 1)) j) := fun i j =>
    ((EuclideanSpace.proj j).continuous.comp
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1)).continuous).comp continuous_fst
  have hw : ∀ j : Fin 2, Continuous (fun p : (E →L[ℝ] E) × E => p.2 j) := fun j =>
    (EuclideanSpace.proj j).continuous.comp continuous_snd
  have hdet_inv : ContinuousAt (fun p : (E →L[ℝ] E) × E => (det2 p.1)⁻¹) (A₀, w₀) :=
    ((continuous_det2.comp continuous_fst).continuousAt).inv₀ h
  have hvec : Continuous (fun p : (E →L[ℝ] E) × E =>
      (((p.1 (EuclideanSpace.single 1 1)) 1 * p.2 0 - (p.1 (EuclideanSpace.single 1 1)) 0 * p.2 1) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ((-((p.1 (EuclideanSpace.single 0 1)) 1) * p.2 0 + (p.1 (EuclideanSpace.single 0 1)) 0 * p.2 1) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) :=
    ((((hev 1 1).mul (hw 0)).sub ((hev 1 0).mul (hw 1))).smul continuous_const).add
      (((((hev 0 1).neg).mul (hw 0)).add ((hev 0 0).mul (hw 1))).smul continuous_const)
  exact hdet_inv.smul hvec.continuousAt

/-- Helper: if `W` is open in `M` with `W ⊆ c.source`, then `c '' W` is open in `SE = range surfaceModel`
and has `UniqueDiffOn ℝ (c '' W)`. -/
lemma uniqueDiffOn_extChart_image {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (x₀ : M) {W : Set M} (hW_open : IsOpen W) (hW_sub : W ⊆ (extChartAt surfaceModel x₀).source) :
    UniqueDiffOn ℝ ((extChartAt surfaceModel x₀) '' W) ∧
    ∀ z ∈ (extChartAt surfaceModel x₀) '' W,
      (extChartAt surfaceModel x₀) '' W ∈ 𝓝[Set.range surfaceModel] z := by
  let c := extChartAt surfaceModel x₀
  let SE : Set E := Set.range surfaceModel
  have hnhd : ∀ z ∈ c '' W, c '' W ∈ 𝓝[SE] z := by
    rintro z ⟨y, hyW, rfl⟩
    have hy_src : y ∈ c.source := hW_sub hyW
    have h1 : c.target ∈ 𝓝[SE] (c y) := extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hy_src
    have hc_cont : ContinuousWithinAt c.symm SE (c y) :=
      ((continuousOn_extChartAt_symm x₀).continuousWithinAt (c.map_source hy_src)).mono_of_mem_nhdsWithin h1
    have h2 : c.symm ⁻¹' W ∈ 𝓝[SE] (c y) := by
      refine hc_cont.preimage_mem_nhdsWithin ?_
      rw [c.left_inv hy_src]
      exact hW_open.mem_nhds hyW
    refine Filter.mem_of_superset (inter_mem h1 h2) ?_
    rintro w ⟨hwt, hww⟩
    exact ⟨c.symm w, hww, c.right_inv hwt⟩
  refine ⟨fun z hz => ?_, hnhd⟩
  have hzSE : z ∈ SE := by
    obtain ⟨y, hyW, rfl⟩ := hz
    exact extChartAt_target_subset_range x₀ (c.map_source (hW_sub hyW))
  exact (surfaceModel.uniqueDiffOn z hzSE).mono_nhds (nhdsWithin_le_iff.mpr (hnhd z hz))

/-- Helper for `exists_local_push_chart_bounds`: constructs the initial chart neighborhood `W₁`,
`q₁ > 0`, and proves smoothness/continuity of `Φ_loc` and its derivative `DΦ₁`, together with
`A₁ (0, c x₀) = id` and the boundary derivative identity at `x₀`. -/
lemma local_push_chart_setup {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    {r₀ : M → ℝ} (hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀)
    {Φ : ℝ → M → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
      (fun a : ℝ × M => Φ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hΦ_zero : ∀ x, Φ 0 x = x)
    {U : Set M} (hU_open : IsOpen U)
    {x₀ : M} (hx₀_U : x₀ ∈ U) :
    ∃ (W₁ : Set M) (q₁ : ℝ) (DΦ₁ : ℝ × E → ((ℝ × E) →L[ℝ] E)),
      IsOpen W₁ ∧ x₀ ∈ W₁ ∧ W₁ ⊆ U ∩ (extChartAt surfaceModel x₀).source ∧ 0 < q₁ ∧
      (∀ t ∈ Set.Ico (0 : ℝ) (2 * q₁), ∀ y ∈ W₁, Φ t y ∈ U ∩ (extChartAt surfaceModel x₀).source) ∧
      ContDiffOn ℝ ∞ (fun a : ℝ × E => extChartAt surfaceModel x₀ (Φ a.1 ((extChartAt surfaceModel x₀).symm a.2)))
        (Set.Ico (0 : ℝ) (2 * q₁) ×ˢ (extChartAt surfaceModel x₀ '' W₁)) ∧
      (∀ a ∈ Set.Ico (0 : ℝ) (2 * q₁) ×ˢ (extChartAt surfaceModel x₀ '' W₁),
        DΦ₁ a = fderivWithin ℝ
          (fun a : ℝ × E => extChartAt surfaceModel x₀ (Φ a.1 ((extChartAt surfaceModel x₀).symm a.2)))
          (Set.Ico (0 : ℝ) (2 * q₁) ×ˢ (extChartAt surfaceModel x₀ '' W₁)) a) ∧
      ContinuousOn DΦ₁ (Set.Ico (0 : ℝ) (2 * q₁) ×ˢ (extChartAt surfaceModel x₀ '' W₁)) ∧
      (DΦ₁ (0, extChartAt surfaceModel x₀ x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
        ContinuousLinearMap.id ℝ E ∧
      fderivWithin ℝ (r₀ ∘ (extChartAt surfaceModel x₀).symm) (Set.range surfaceModel)
          (extChartAt surfaceModel x₀ x₀) (DΦ₁ (0, extChartAt surfaceModel x₀ x₀) (1, 0)) =
        derivWithin (fun q : ℝ => r₀ (Φ q x₀)) (Set.Ici 0) 0 := by
  let c := extChartAt surfaceModel x₀
  let SE : Set E := Set.range surfaceModel
  let Uc : Set M := U ∩ c.source
  have hUc_open : IsOpen Uc := hU_open.inter (isOpen_extChartAt_source x₀)
  have hx₀_Uc : x₀ ∈ Uc := ⟨hx₀_U, mem_extChartAt_source x₀⟩
  have hΦ_cont : ContinuousWithinAt (fun a : ℝ × M => Φ a.1 a.2)
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set M)) (0, x₀) :=
    (hΦ_sm.continuousOn (0, x₀) ⟨show (0 : ℝ) ≤ 0 from le_rfl, mem_univ _⟩)
  have hpre : (fun a : ℝ × M => Φ a.1 a.2) ⁻¹' Uc ∈ 𝓝[Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set M)] (0, x₀) := by
    refine hΦ_cont.preimage_mem_nhdsWithin ?_
    rw [hΦ_zero x₀]
    exact hUc_open.mem_nhds hx₀_Uc
  rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨S_t, hSt, S_x, hSx, hStx_sub⟩ := hpre
  rw [Metric.mem_nhdsWithin_iff] at hSt
  obtain ⟨q₁', hq₁'_pos, hq₁'_sub⟩ := hSt
  let q₁ : ℝ := q₁' / 3
  have hq₁_pos : 0 < q₁ := by positivity
  rw [nhdsWithin_univ, mem_nhds_iff] at hSx
  obtain ⟨W₁', hW₁'_sub, hW₁'_open, hx₀_W₁'⟩ := hSx
  let W₁ : Set M := W₁' ∩ Uc
  have hW₁_open : IsOpen W₁ := hW₁'_open.inter hUc_open
  have hx₀_W₁ : x₀ ∈ W₁ := ⟨hx₀_W₁', hx₀_Uc⟩
  have hW₁_sub_Uc : W₁ ⊆ Uc := inter_subset_right
  have hΦ_maps₁ : ∀ t ∈ Set.Ico (0 : ℝ) (2 * q₁), ∀ y ∈ W₁, Φ t y ∈ Uc := by
    intro t ht y hy
    have ht_mem : t ∈ S_t := hq₁'_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      dsimp only [q₁] at ht; linarith [ht.2], ht.1⟩
    exact hStx_sub (show (t, y) ∈ S_t ×ˢ S_x from ⟨ht_mem, hW₁'_sub hy.1⟩)
  let Φ_loc : ℝ × E → E := fun a => c (Φ a.1 (c.symm a.2))
  let S₁ : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₁) ×ˢ (c '' W₁)
  obtain ⟨hW1_uniq, _⟩ := uniqueDiffOn_extChart_image x₀ hW₁_open (hW₁_sub_Uc.trans inter_subset_right)
  have hS1_uniq : UniqueDiffOn ℝ S₁ := (uniqueDiffOn_Ico (0 : ℝ) (2 * q₁)).prod hW1_uniq
  have hΦ_loc_sm₁ : ContDiffOn ℝ ∞ Φ_loc S₁ := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro ⟨t, z⟩ ⟨ht, hz⟩
    obtain ⟨y, hyW1, rfl⟩ := hz
    have hy_src : y ∈ c.source := (hW₁_sub_Uc hyW1).2
    have hcs_sm : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm (c '' W₁) (c y) :=
      ((contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀) (c y) (c.map_source hy_src)).mono
        (fun w ⟨u, hu, huw⟩ => huw ▸ c.map_source (hW₁_sub_Uc hu).2)
    have hpair : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod surfaceModel) ∞
        (fun a : ℝ × E => (a.1, c.symm a.2)) S₁ (t, c y) := by
      have hf : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ Prod.fst S₁ (t, c y) :=
        (contDiff_fst.contMDiff (t, c y)).contMDiffWithinAt
      have hs : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) surfaceModel ∞ (c.symm ∘ Prod.snd) S₁ (t, c y) :=
        hcs_sm.comp (t, c y) ((contDiff_snd.contMDiff (t, c y)).contMDiffWithinAt) (fun a ha => ha.2)
      exact hf.prodMk hs
    have hΦ_at : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
        (fun a : ℝ × M => Φ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) (t, c.symm (c y)) :=
      hΦ_sm (t, c.symm (c y)) ⟨ht.1, mem_univ _⟩
    have hΦ_comp : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) surfaceModel ∞
        (fun a : ℝ × E => Φ a.1 (c.symm a.2)) S₁ (t, c y) :=
      hΦ_at.comp (t, c y) hpair (fun a ha => show (a.1, c.symm a.2) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ from ⟨ha.1.1, mem_univ _⟩)
    have hΦty_ch : Φ t (c.symm (c y)) ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
      rw [c.left_inv hy_src]
      simpa [c, extChartAt_source] using (hΦ_maps₁ t ht y hyW1).2
    exact (contMDiffAt_extChartAt' (I := surfaceModel) (n := ∞) hΦty_ch).comp_contMDiffWithinAt (t, c y) hΦ_comp
  have hDΦ1_cont : ContinuousOn (fderivWithin ℝ Φ_loc S₁) S₁ :=
    (hΦ_loc_sm₁.fderivWithin hS1_uniq (m := ∞) (by simp)).continuousOn
  have h0x0_S1 : ((0 : ℝ), c x₀) ∈ S₁ := ⟨⟨le_rfl, by linarith⟩, ⟨x₀, hx₀_W₁, rfl⟩⟩
  have hA1_0 : (fderivWithin ℝ Φ_loc S₁ (0, c x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    have hfd : HasFDerivWithinAt Φ_loc (fderivWithin ℝ Φ_loc S₁ (0, c x₀)) S₁ (0, c x₀) :=
      ((hΦ_loc_sm₁ (0, c x₀) h0x0_S1).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hinr : HasFDerivAt (fun w : E => ((0 : ℝ), w)) (ContinuousLinearMap.inr ℝ ℝ E) (c x₀) :=
      (hasFDerivAt_const (0 : ℝ) (c x₀)).prodMk (hasFDerivAt_id (c x₀))
    have hmaps : MapsTo (fun w : E => ((0 : ℝ), w)) (c '' W₁) S₁ :=
      fun w hw => ⟨⟨le_rfl, by linarith⟩, hw⟩
    have hcomp := HasFDerivWithinAt.comp (f := fun w : E => ((0 : ℝ), w)) (c x₀) hfd
      (hinr.hasFDerivWithinAt (s := c '' W₁)) hmaps
    have heq_id : (Φ_loc ∘ fun w : E => ((0 : ℝ), w)) =ᶠ[𝓝[c '' W₁] (c x₀)] id := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      obtain ⟨y, hyW1, rfl⟩ := hw
      have hy_src : y ∈ c.source := (hW₁_sub_Uc hyW1).2
      change c (Φ 0 (c.symm (c y))) = c y
      rw [c.left_inv hy_src, hΦ_zero y]
    have hid_fd : HasFDerivWithinAt (Φ_loc ∘ fun w : E => ((0 : ℝ), w))
        (ContinuousLinearMap.id ℝ E) (c '' W₁) (c x₀) :=
      (hasFDerivWithinAt_id (c x₀) (c '' W₁)).congr_of_eventuallyEq heq_id
        (heq_id.self_of_nhdsWithin ⟨x₀, hx₀_W₁, rfl⟩)
    exact (hcomp.fderivWithin (hW1_uniq (c x₀) ⟨x₀, hx₀_W₁, rfl⟩)).symm.trans
      (hid_fd.fderivWithin (hW1_uniq (c x₀) ⟨x₀, hx₀_W₁, rfl⟩))
  have hf0_x0 : fderivWithin ℝ (r₀ ∘ c.symm) SE (c x₀) (fderivWithin ℝ Φ_loc S₁ (0, c x₀) (1, 0)) =
      derivWithin (fun q : ℝ => r₀ (Φ q x₀)) (Set.Ici 0) 0 := by
    have hfd_Φ : HasFDerivWithinAt Φ_loc (fderivWithin ℝ Φ_loc S₁ (0, c x₀)) S₁ (0, c x₀) :=
      ((hΦ_loc_sm₁ (0, c x₀) h0x0_S1).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hinl : HasFDerivAt (fun q : ℝ => (q, c x₀)) (ContinuousLinearMap.inl ℝ ℝ E) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (c x₀) 0)
    have hmaps_q : MapsTo (fun q : ℝ => (q, c x₀)) (Set.Ico (0 : ℝ) (2 * q₁)) S₁ :=
      fun q hq => ⟨hq, ⟨x₀, hx₀_W₁, rfl⟩⟩
    have hcurve := HasFDerivWithinAt.comp (f := fun q : ℝ => (q, c x₀)) (0 : ℝ) hfd_Φ
      (hinl.hasFDerivWithinAt (s := Set.Ico (0 : ℝ) (2 * q₁))) hmaps_q
    have hr0_fd : HasFDerivWithinAt (r₀ ∘ c.symm) (fderivWithin ℝ (r₀ ∘ c.symm) SE (c x₀)) SE (c x₀) :=
      ((contMDiffAt_iff.mp (hr₀_sm x₀)).2.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hmaps_SE : MapsTo (Φ_loc ∘ fun q : ℝ => (q, c x₀)) (Set.Ico (0 : ℝ) (2 * q₁)) SE := by
      intro q hq
      change c (Φ q (c.symm (c x₀))) ∈ SE
      rw [c.left_inv (mem_extChartAt_source x₀)]
      exact extChartAt_target_subset_range x₀ (c.map_source (hΦ_maps₁ q hq x₀ hx₀_W₁).2)
    have hΦ0 : (Φ_loc ∘ fun q : ℝ => (q, c x₀)) 0 = c x₀ := by
      change c (Φ 0 (c.symm (c x₀))) = c x₀
      rw [c.left_inv (mem_extChartAt_source x₀), hΦ_zero x₀]
    have hr0_fd' : HasFDerivWithinAt (r₀ ∘ c.symm) (fderivWithin ℝ (r₀ ∘ c.symm) SE (c x₀)) SE
        ((Φ_loc ∘ fun q : ℝ => (q, c x₀)) 0) := by rwa [hΦ0]
    have htot := HasFDerivWithinAt.comp (0 : ℝ) hr0_fd' hcurve hmaps_SE
    have hmem_Ico : Set.Ico (0 : ℝ) (2 * q₁) ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := by
      refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < 2 * q₁)))) ?_
      intro q ⟨hq1, hq2⟩; exact ⟨hq1, hq2⟩
    have htot_Ici : HasDerivWithinAt ((r₀ ∘ c.symm) ∘ (Φ_loc ∘ fun q : ℝ => (q, c x₀)))
        (fderivWithin ℝ (r₀ ∘ c.symm) SE (c x₀) (fderivWithin ℝ Φ_loc S₁ (0, c x₀) (1, 0)))
        (Set.Ici (0 : ℝ)) 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        htot.hasDerivWithinAt.mono_of_mem_nhdsWithin hmem_Ico
    have hev : ((r₀ ∘ c.symm) ∘ (Φ_loc ∘ fun q : ℝ => (q, c x₀))) =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0]
        (fun q : ℝ => r₀ (Φ q x₀)) := by
      filter_upwards [hmem_Ico] with q hq
      change r₀ (c.symm (c (Φ q (c.symm (c x₀))))) = r₀ (Φ q x₀)
      rw [c.left_inv (mem_extChartAt_source x₀), c.left_inv (hΦ_maps₁ q hq x₀ hx₀_W₁).2]
    have hself : ((r₀ ∘ c.symm) ∘ (Φ_loc ∘ fun q : ℝ => (q, c x₀))) 0 = r₀ (Φ 0 x₀) := by
      change r₀ (c.symm (c (Φ 0 (c.symm (c x₀))))) = r₀ (Φ 0 x₀)
      rw [c.left_inv (mem_extChartAt_source x₀), hΦ_zero x₀, c.left_inv (mem_extChartAt_source x₀)]
    exact ((htot_Ici.congr_of_eventuallyEq hev.symm hself.symm).derivWithin (uniqueDiffWithinAt_Ici 0)).symm
  exact ⟨W₁, q₁, fderivWithin ℝ Φ_loc S₁, hW₁_open, hx₀_W₁, hW₁_sub_Uc, hq₁_pos,
    hΦ_maps₁, hΦ_loc_sm₁, fun _ _ => rfl, hDΦ1_cont, hA1_0, hf0_x0⟩

/-- Helper: for any smooth `f : M → ℝ` and open `Uc ⊆ (extChartAt x₀).source`,
`z ↦ fderivWithin ℝ (f ∘ c.symm) SE z` is continuous on `c '' Uc`. -/
lemma continuousOn_fderivWithin_extChart_comp {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (x₀ : M) {Uc : Set M} (hUc_open : IsOpen Uc) (hUc_sub : Uc ⊆ (extChartAt surfaceModel x₀).source)
    (f : M → ℝ) (hf_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ f) :
    ContinuousOn (fun z : E => fderivWithin ℝ (f ∘ (extChartAt surfaceModel x₀).symm)
      (Set.range surfaceModel) z) ((extChartAt surfaceModel x₀) '' Uc) := by
  let c := extChartAt surfaceModel x₀
  let SE : Set E := Set.range surfaceModel
  obtain ⟨hUc_uniq, hUc_nhd⟩ := uniqueDiffOn_extChart_image x₀ hUc_open hUc_sub
  have hf_cd : ContDiffOn ℝ ∞ (f ∘ c.symm) (c '' Uc) := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro z hz
    obtain ⟨y, hyUc, rfl⟩ := hz
    have hcs : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm (c '' Uc) (c y) :=
      ((contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀) (c y)
        (c.map_source (hUc_sub hyUc))).mono
        (fun w ⟨u, hu, huw⟩ => huw ▸ c.map_source (hUc_sub hu))
    exact (hf_sm (c.symm (c y))).comp_contMDiffWithinAt (c y) hcs
  have hcont_Uc : ContinuousOn (fun z : E => fderivWithin ℝ (f ∘ c.symm) (c '' Uc) z) (c '' Uc) :=
    (hf_cd.fderivWithin hUc_uniq (m := ∞) (by simp)).continuousOn
  refine hcont_Uc.congr fun z hz => ?_
  have hnhd_eq : 𝓝[c '' Uc] z = 𝓝[SE] z :=
    le_antisymm (nhdsWithin_mono z (fun w ⟨u, hu, huw⟩ =>
      huw ▸ extChartAt_target_subset_range x₀ (c.map_source (hUc_sub hu))))
      (nhdsWithin_le_iff.mpr (hUc_nhd z hz))
  exact (fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEq.mp hnhd_eq)).symm

/-- Purely topological shrinking lemma on `Ico 0 (2 * q₁) × Ico 0 (2 * q₁) × B`: avoids
unfolding manifold derivatives during kernel `whnf`. -/
lemma exists_shrunk_ball_of_cont {B : Set E} {z₀ : E} {q₁ : ℝ} (hq₁_pos : 0 < q₁)
    (_hz₀_B : z₀ ∈ B)
    {d f0 g1 g2 g3 : ℝ × ℝ × E → ℝ}
    {ρ_fin : Finset ℕ} {h1 h2 h3 : ℕ → ℝ × ℝ × E → ℝ}
    (T₁ : Set (ℝ × ℝ × E)) (hT₁ : T₁ = Set.Ico (0 : ℝ) (2 * q₁) ×ˢ (Set.Ico (0 : ℝ) (2 * q₁) ×ˢ B))
    (hd_cont : ContinuousWithinAt d T₁ (0, 0, z₀))
    (hf0_cont : ContinuousWithinAt f0 T₁ (0, 0, z₀))
    (hg1_cont : ContinuousWithinAt g1 T₁ (0, 0, z₀))
    (hg2_cont : ContinuousWithinAt g2 T₁ (0, 0, z₀))
    (hg3_cont : ContinuousWithinAt g3 T₁ (0, 0, z₀))
    (hh_cont : ∀ m ∈ ρ_fin,
      ContinuousWithinAt (h1 m) T₁ (0, 0, z₀) ∧
      ContinuousWithinAt (h2 m) T₁ (0, 0, z₀) ∧
      ContinuousWithinAt (h3 m) T₁ (0, 0, z₀))
    (hd0 : d (0, 0, z₀) = 1)
    (hf0_pos : 0 < f0 (0, 0, z₀))
    (hg1_0 : g1 (0, 0, z₀) = f0 (0, 0, z₀))
    (hg2_0 : g2 (0, 0, z₀) = f0 (0, 0, z₀))
    (hg3_0 : g3 (0, 0, z₀) = f0 (0, 0, z₀)) :
    ∃ (ε C_dρ : ℝ), 0 < ε ∧ 0 < C_dρ ∧
      ∀ q ∈ Set.Icc (0 : ℝ) (min (q₁ / 2) (ε / 2)),
      ∀ t ∈ Set.Icc (0 : ℝ) (min (q₁ / 2) (ε / 2)),
      ∀ z ∈ B ∩ Metric.ball z₀ ε,
        d (q, t, z) ≠ 0 ∧
        f0 (0, 0, z₀) / 2 ≤ f0 (q, t, z) ∧
        (15 / 16 : ℝ) * f0 (q, t, z) ≤ g1 (q, t, z) ∧
        g1 (q, t, z) ≤ (17 / 16 : ℝ) * f0 (q, t, z) ∧
        (15 / 16 : ℝ) * f0 (q, t, z) ≤ g2 (q, t, z) ∧
        g2 (q, t, z) ≤ (17 / 16 : ℝ) * f0 (q, t, z) ∧
        (15 / 16 : ℝ) * f0 (q, t, z) ≤ g3 (q, t, z) ∧
        g3 (q, t, z) ≤ (17 / 16 : ℝ) * f0 (q, t, z) ∧
        ∀ m ∈ ρ_fin, |h1 m (q, t, z)| ≤ C_dρ ∧ |h2 m (q, t, z)| ≤ C_dρ ∧ |h3 m (q, t, z)| ≤ C_dρ := by
  let p₀ : ℝ × ℝ × E := (0, 0, z₀)
  let C_dρ : ℝ := 1 + ∑ m ∈ ρ_fin, (|h1 m p₀| + |h2 m p₀| + |h3 m p₀|)
  have hCdρ_pos : 0 < C_dρ := by
    have hnn : 0 ≤ ∑ m ∈ ρ_fin, (|h1 m p₀| + |h2 m p₀| + |h3 m p₀|) :=
      Finset.sum_nonneg fun m _ => by positivity
    linarith
  have hev_d : ∀ᶠ p in 𝓝[T₁] p₀, d p ≠ 0 :=
    hd_cont.eventually (isOpen_ne.mem_nhds (by rw [hd0]; norm_num))
  have hev_f0 : ∀ᶠ p in 𝓝[T₁] p₀, f0 p₀ / 2 < f0 p :=
    hf0_cont.eventually (Ioi_mem_nhds (by linarith))
  have hband : ∀ {g : ℝ × ℝ × E → ℝ}, ContinuousWithinAt g T₁ p₀ → g p₀ = f0 p₀ →
      ∀ᶠ p in 𝓝[T₁] p₀, (15 / 16 : ℝ) * f0 p < g p ∧ g p < (17 / 16 : ℝ) * f0 p := by
    intro g hg_cont hg0
    have hlo : ∀ᶠ p in 𝓝[T₁] p₀, (15 / 16 : ℝ) * f0 p - g p < 0 :=
      ((continuousWithinAt_const.mul hf0_cont).sub hg_cont).eventually
        (Iio_mem_nhds (by dsimp only [Pi.sub_apply, Pi.mul_apply]; rw [hg0]; linarith))
    have hhi : ∀ᶠ p in 𝓝[T₁] p₀, g p - (17 / 16 : ℝ) * f0 p < 0 :=
      (hg_cont.sub (continuousWithinAt_const.mul hf0_cont)).eventually
        (Iio_mem_nhds (by dsimp only [Pi.sub_apply, Pi.mul_apply]; rw [hg0]; linarith))
    filter_upwards [hlo, hhi] with p h1p h2p
    exact ⟨by linarith, by linarith⟩
  have hev_g1 := hband hg1_cont hg1_0
  have hev_g2 := hband hg2_cont hg2_0
  have hev_g3 := hband hg3_cont hg3_0
  have hev_h : ∀ᶠ p in 𝓝[T₁] p₀, ∀ m ∈ ρ_fin,
      |h1 m p| < C_dρ ∧ |h2 m p| < C_dρ ∧ |h3 m p| < C_dρ := by
    rw [Filter.eventually_all_finset]
    intro m hm
    obtain ⟨hm1, hm2, hm3⟩ := hh_cont m hm
    have hle := Finset.single_le_sum (f := fun k => |h1 k p₀| + |h2 k p₀| + |h3 k p₀|)
      (fun k _ => by positivity) hm
    have h1_lt : |h1 m p₀| < C_dρ := by
      have := abs_nonneg (h2 m p₀); have := abs_nonneg (h3 m p₀); dsimp only [C_dρ]; linarith
    have h2_lt : |h2 m p₀| < C_dρ := by
      have := abs_nonneg (h1 m p₀); have := abs_nonneg (h3 m p₀); dsimp only [C_dρ]; linarith
    have h3_lt : |h3 m p₀| < C_dρ := by
      have := abs_nonneg (h1 m p₀); have := abs_nonneg (h2 m p₀); dsimp only [C_dρ]; linarith
    filter_upwards [hm1.abs.eventually (Iio_mem_nhds h1_lt),
      hm2.abs.eventually (Iio_mem_nhds h2_lt),
      hm3.abs.eventually (Iio_mem_nhds h3_lt)] with p a1 a2 a3
    exact ⟨a1, a2, a3⟩
  have hall : ∀ᶠ p in 𝓝[T₁] p₀,
      d p ≠ 0 ∧ f0 p₀ / 2 < f0 p ∧
      ((15 / 16 : ℝ) * f0 p < g1 p ∧ g1 p < (17 / 16 : ℝ) * f0 p) ∧
      ((15 / 16 : ℝ) * f0 p < g2 p ∧ g2 p < (17 / 16 : ℝ) * f0 p) ∧
      ((15 / 16 : ℝ) * f0 p < g3 p ∧ g3 p < (17 / 16 : ℝ) * f0 p) ∧
      ∀ m ∈ ρ_fin, |h1 m p| < C_dρ ∧ |h2 m p| < C_dρ ∧ |h3 m p| < C_dρ := by
    filter_upwards [hev_d, hev_f0, hev_g1, hev_g2, hev_g3, hev_h] with p a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hall
  obtain ⟨ε, hε_pos, hε_sub⟩ := hall
  refine ⟨ε, C_dρ, hε_pos, hCdρ_pos, ?_⟩
  intro q hq t ht z hz
  have hq0_le : min (q₁ / 2) (ε / 2) ≤ q₁ / 2 := min_le_left _ _
  have hq0_lt : min (q₁ / 2) (ε / 2) < ε := by have := min_le_right (q₁ / 2) (ε / 2); linarith
  have hp_T1 : (q, t, z) ∈ T₁ := by
    rw [hT₁]
    exact ⟨⟨hq.1, by linarith [hq.2]⟩, ⟨⟨ht.1, by linarith [ht.2]⟩, hz.1⟩⟩
  have hp_ball : (q, t, z) ∈ Metric.ball p₀ ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1]; linarith [hq.2]
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
    · exact Metric.mem_ball.mp hz.2
  obtain ⟨a1, a2, ⟨a3l, a3h⟩, ⟨a4l, a4h⟩, ⟨a5l, a5h⟩, a6⟩ := hε_sub ⟨hp_ball, hp_T1⟩
  refine ⟨a1, le_of_lt a2, le_of_lt a3l, le_of_lt a3h, le_of_lt a4l, le_of_lt a4h,
    le_of_lt a5l, le_of_lt a5h, fun m hm => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a6 m hm
  exact ⟨le_of_lt b1, le_of_lt b2, le_of_lt b3⟩

/-- Local chart estimates around `x₀ ∈ U ∩ ∂M` for the inward push `Φ`, `r₀`, and finitely many
smooth functions `ρ m` (`m ∈ ρ_fin`). -/
lemma exists_local_push_chart_bounds {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    {r₀ : M → ℝ} (hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀)
    {Φ : ℝ → M → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
      (fun a : ℝ × M => Φ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hΦ_zero : ∀ x, Φ 0 x = x)
    {U : Set M} (hU_open : IsOpen U)
    {x₀ : M} (hx₀_U : x₀ ∈ U)
    (hx₀_pos : 0 < derivWithin (fun q : ℝ => r₀ (Φ q x₀)) (Set.Ici 0) 0)
    (ρ_fin : Finset ℕ) (ρ : ℕ → M → ℝ)
    (hρ_sm : ∀ m, ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ (ρ m)) :
    ∃ (W₀ : Set M) (q₀ f₀_lo C_dρ : ℝ) (DΦ : ℝ × E → ((ℝ × E) →L[ℝ] E)),
      IsOpen W₀ ∧ x₀ ∈ W₀ ∧ W₀ ⊆ U ∩ (extChartAt surfaceModel x₀).source ∧
      0 < q₀ ∧ 0 < f₀_lo ∧ 0 < C_dρ ∧
      let c := extChartAt surfaceModel x₀
      let SE : Set E := Set.range surfaceModel
      let Φ_loc : ℝ × E → E := fun a => c (Φ a.1 (c.symm a.2))
      let S_dom : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (c '' W₀)
      let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
      let v : ℝ × E → E := fun a => DΦ a (1, 0)
      let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
      (∀ t ∈ Set.Ico (0 : ℝ) (2 * q₀), ∀ y ∈ W₀, Φ t y ∈ U ∩ c.source) ∧
      ContDiffOn ℝ ∞ Φ_loc S_dom ∧
      (∀ s ∈ Set.Icc (0 : ℝ) q₀, ∀ y ∈ W₀, DΦ (s, c y) = fderivWithin ℝ Φ_loc S_dom (s, c y)) ∧
      ∀ y ∈ W₀, ∀ q ∈ Set.Icc (0 : ℝ) q₀, ∀ t ∈ Set.Icc (0 : ℝ) q₀,
        det2 (A (q, c y)) ≠ 0 ∧
        f₀_lo ≤ fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
        (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
          fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤
          (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
        (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
          fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ∧
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ≤
          (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
        (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
          fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤
          (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
        ∀ m ∈ ρ_fin,
          |fderivWithin ℝ (ρ m ∘ c.symm) SE (c (Φ t y)) (v (t, c y))| ≤ C_dρ ∧
          |fderivWithin ℝ (ρ m ∘ c.symm) SE (c y) (u (q, c y))| ≤ C_dρ ∧
          |fderivWithin ℝ (ρ m ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y)))| ≤ C_dρ := by
  let c := extChartAt surfaceModel x₀
  let SE : Set E := Set.range surfaceModel
  let Uc : Set M := U ∩ c.source
  have hUc_open : IsOpen Uc := hU_open.inter (isOpen_extChartAt_source x₀)
  have hx₀_Uc : x₀ ∈ Uc := ⟨hx₀_U, mem_extChartAt_source x₀⟩
  obtain ⟨W₁, q₁, DΦ₁, hW₁_open, hx₀_W₁, hW₁_sub_Uc, hq₁_pos, hΦ_maps₁, hΦ_loc_sm₁,
    hDΦ1_def, hDΦ1_cont, hA1_0_raw, hf0_x0_raw⟩ :=
    local_push_chart_setup hr₀_sm hΦ_sm hΦ_zero hU_open hx₀_U
  let Φ_loc : ℝ × E → E := fun a => c (Φ a.1 (c.symm a.2))
  let S₁ : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₁) ×ˢ (c '' W₁)
  let A₁ : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ₁ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let v₁ : ℝ × E → E := fun a => DΦ₁ a (1, 0)
  let u₁ : ℝ × E → E := fun a => inv2Apply (A₁ a) (v₁ a)
  have hA1_0 : A₁ (0, c x₀) = ContinuousLinearMap.id ℝ E := hA1_0_raw
  have hf0_x0 : fderivWithin ℝ (r₀ ∘ c.symm) SE (c x₀) (v₁ (0, c x₀)) =
      derivWithin (fun q : ℝ => r₀ (Φ q x₀)) (Set.Ici 0) 0 := hf0_x0_raw
  have hA1_cont : ContinuousOn A₁ S₁ := hDΦ1_cont.clm_comp continuousOn_const
  have hv1_cont : ContinuousOn v₁ S₁ := hDΦ1_cont.clm_apply continuousOn_const
  have h0x0_S1 : ((0 : ℝ), c x₀) ∈ S₁ := ⟨⟨le_rfl, by linarith⟩, ⟨x₀, hx₀_W₁, rfl⟩⟩
  have hdet_0 : det2 (A₁ (0, c x₀)) = 1 := by rw [hA1_0, det2_id]
  have hu1_0 : u₁ (0, c x₀) = v₁ (0, c x₀) := by dsimp only [u₁]; rw [hA1_0, inv2Apply_id]
  let J₁ : Set ℝ := Set.Ico (0 : ℝ) (2 * q₁)
  let T₁ : Set (ℝ × ℝ × E) := J₁ ×ˢ (J₁ ×ˢ (c '' W₁))
  let p₀ : ℝ × ℝ × E := (0, 0, c x₀)
  have hΦ_maps_E : ∀ a ∈ S₁, Φ_loc a ∈ c '' Uc := by
    rintro ⟨t, z⟩ ⟨ht, ⟨y, hyW1, rfl⟩⟩
    change c (Φ t (c.symm (c y))) ∈ c '' Uc
    rw [c.left_inv (hW₁_sub_Uc hyW1).2]
    exact ⟨Φ t y, hΦ_maps₁ t ht y hyW1, rfl⟩
  have hproj_q : ContinuousWithinAt (fun p : ℝ × ℝ × E => (p.1, p.2.2)) T₁ p₀ :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousWithinAt
  have hproj_t : ContinuousWithinAt (fun p : ℝ × ℝ × E => (p.2.1, p.2.2)) T₁ p₀ :=
    ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)).continuousWithinAt
  have hproj_0 : ContinuousWithinAt (fun p : ℝ × ℝ × E => ((0 : ℝ), p.2.2)) T₁ p₀ :=
    (continuous_const.prodMk (continuous_snd.comp continuous_snd)).continuousWithinAt
  have hmaps_q : MapsTo (fun p : ℝ × ℝ × E => (p.1, p.2.2)) T₁ S₁ := fun p hp => ⟨hp.1, hp.2.2⟩
  have hmaps_t : MapsTo (fun p : ℝ × ℝ × E => (p.2.1, p.2.2)) T₁ S₁ := fun p hp => ⟨hp.2.1, hp.2.2⟩
  have hmaps_0 : MapsTo (fun p : ℝ × ℝ × E => ((0 : ℝ), p.2.2)) T₁ S₁ := fun p hp => ⟨⟨le_rfl, by linarith⟩, hp.2.2⟩
  have hA_q_cont : ContinuousWithinAt (fun p : ℝ × ℝ × E => A₁ (p.1, p.2.2)) T₁ p₀ :=
    (hA1_cont (0, c x₀) h0x0_S1).comp_of_eq hproj_q hmaps_q rfl
  have hA_t_cont : ContinuousWithinAt (fun p : ℝ × ℝ × E => A₁ (p.2.1, p.2.2)) T₁ p₀ :=
    (hA1_cont (0, c x₀) h0x0_S1).comp_of_eq hproj_t hmaps_t rfl
  have hv_q_cont : ContinuousWithinAt (fun p : ℝ × ℝ × E => v₁ (p.1, p.2.2)) T₁ p₀ :=
    (hv1_cont (0, c x₀) h0x0_S1).comp_of_eq hproj_q hmaps_q rfl
  have hv_t_cont : ContinuousWithinAt (fun p : ℝ × ℝ × E => v₁ (p.2.1, p.2.2)) T₁ p₀ :=
    (hv1_cont (0, c x₀) h0x0_S1).comp_of_eq hproj_t hmaps_t rfl
  have hv_0_cont : ContinuousWithinAt (fun p : ℝ × ℝ × E => v₁ (0, p.2.2)) T₁ p₀ :=
    (hv1_cont (0, c x₀) h0x0_S1).comp_of_eq hproj_0 hmaps_0 rfl
  have hu_q_cont : ContinuousWithinAt (fun p : ℝ × ℝ × E => u₁ (p.1, p.2.2)) T₁ p₀ := by
    have hinv : ContinuousAt (fun q : (E →L[ℝ] E) × E => inv2Apply q.1 q.2)
        (A₁ (0, c x₀), v₁ (0, c x₀)) :=
      continuousAt_inv2Apply (A₁ (0, c x₀)) (v₁ (0, c x₀)) (by rw [hdet_0]; norm_num)
    exact ContinuousAt.comp_continuousWithinAt
      (g := fun q : (E →L[ℝ] E) × E => inv2Apply q.1 q.2)
      (f := fun p : ℝ × ℝ × E => (A₁ (p.1, p.2.2), v₁ (p.1, p.2.2)))
      hinv (hA_q_cont.prodMk hv_q_cont)
  have hAu_cont : ContinuousWithinAt (fun p : ℝ × ℝ × E => A₁ (p.2.1, p.2.2) (u₁ (p.1, p.2.2))) T₁ p₀ :=
    hA_t_cont.clm_apply hu_q_cont
  have hΦ_t_cont : ContinuousWithinAt (fun p : ℝ × ℝ × E => Φ_loc (p.2.1, p.2.2)) T₁ p₀ :=
    (hΦ_loc_sm₁.continuousOn (0, c x₀) h0x0_S1).comp_of_eq hproj_t hmaps_t rfl
  have hmaps_Φt : MapsTo (fun p : ℝ × ℝ × E => Φ_loc (p.2.1, p.2.2)) T₁ (c '' Uc) :=
    fun p hp => hΦ_maps_E _ (hmaps_t hp)
  have hmaps_z : MapsTo (fun p : ℝ × ℝ × E => p.2.2) T₁ (c '' Uc) :=
    fun p hp => by obtain ⟨y, hy, hyz⟩ := hp.2.2; exact ⟨y, hW₁_sub_Uc hy, hyz⟩
  have hΦ_t_0 : Φ_loc (0, c x₀) = c x₀ := by
    change c (Φ 0 (c.symm (c x₀))) = c x₀
    rw [c.left_inv (mem_extChartAt_source x₀), hΦ_zero x₀]
  have heval_cont : ∀ (f : M → ℝ), ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ f →
      ContinuousWithinAt (fun p : ℝ × ℝ × E =>
        fderivWithin ℝ (f ∘ c.symm) SE (Φ_loc (p.2.1, p.2.2)) (v₁ (p.2.1, p.2.2))) T₁ p₀ ∧
      ContinuousWithinAt (fun p : ℝ × ℝ × E =>
        fderivWithin ℝ (f ∘ c.symm) SE p.2.2 (u₁ (p.1, p.2.2))) T₁ p₀ ∧
      ContinuousWithinAt (fun p : ℝ × ℝ × E =>
        fderivWithin ℝ (f ∘ c.symm) SE (Φ_loc (p.2.1, p.2.2)) (A₁ (p.2.1, p.2.2) (u₁ (p.1, p.2.2)))) T₁ p₀ ∧
      ContinuousWithinAt (fun p : ℝ × ℝ × E =>
        fderivWithin ℝ (f ∘ c.symm) SE p.2.2 (v₁ (0, p.2.2))) T₁ p₀ := by
    intro f hf
    have hfc := continuousOn_fderivWithin_extChart_comp x₀ hUc_open inter_subset_right f hf
      (c x₀) ⟨x₀, hx₀_Uc, rfl⟩
    have h1 : ContinuousWithinAt (fun p : ℝ × ℝ × E =>
        fderivWithin ℝ (f ∘ c.symm) SE (Φ_loc (p.2.1, p.2.2))) T₁ p₀ :=
      hfc.comp_of_eq hΦ_t_cont hmaps_Φt hΦ_t_0
    have h2 : ContinuousWithinAt (fun p : ℝ × ℝ × E =>
        fderivWithin ℝ (f ∘ c.symm) SE p.2.2) T₁ p₀ :=
      hfc.comp_of_eq (continuous_snd.comp continuous_snd).continuousWithinAt hmaps_z rfl
    exact ⟨h1.clm_apply hv_t_cont,
      h2.clm_apply hu_q_cont,
      h1.clm_apply hAu_cont,
      h2.clm_apply hv_0_cont⟩
  obtain ⟨hr0_c1, hr0_c2, hr0_c3, hr0_c0⟩ := heval_cont r₀ hr₀_sm
  have hx0_im : c x₀ ∈ c '' W₁ := ⟨x₀, hx₀_W₁, rfl⟩
  obtain ⟨ε, C_dρ, hε_pos, hCdρ_pos, hshrunk⟩ := exists_shrunk_ball_of_cont hq₁_pos hx0_im
    T₁ rfl
    (continuous_det2.continuousAt.comp_continuousWithinAt hA_q_cont)
    hr0_c0 hr0_c1 hr0_c2 hr0_c3
    (fun m _ => let h := heval_cont (ρ m) (hρ_sm m); ⟨h.1, h.2.1, h.2.2.1⟩)
    hdet_0 (by rwa [hf0_x0])
    (by dsimp only; rw [hΦ_t_0])
    (by dsimp only; rw [hu1_0])
    (by dsimp only; rw [hΦ_t_0, hA1_0, hu1_0, ContinuousLinearMap.id_apply])
  let q₀ : ℝ := min (q₁ / 2) (ε / 2)
  have hq₀_pos : 0 < q₀ := lt_min (half_pos hq₁_pos) (half_pos hε_pos)
  have hq₀_le_q1 : 2 * q₀ ≤ q₁ := by have := min_le_left (q₁ / 2) (ε / 2); linarith
  let W₀ : Set M := W₁ ∩ c ⁻¹' Metric.ball (c x₀) ε
  have hW₀_open : IsOpen W₀ :=
    ((continuousOn_extChartAt x₀).mono (hW₁_sub_Uc.trans inter_subset_right)).isOpen_inter_preimage
      hW₁_open Metric.isOpen_ball
  have hW₀_sub_W1 : W₀ ⊆ W₁ := inter_subset_left
  have hx₀_W₀ : x₀ ∈ W₀ := ⟨hx₀_W₁, Metric.mem_ball_self hε_pos⟩
  let S_dom : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (c '' W₀)
  have hS_dom_sub : S_dom ⊆ S₁ :=
    Set.prod_mono (fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩)
      (Set.image_mono hW₀_sub_W1)
  have hDΦ_eq : ∀ s ∈ Set.Icc (0 : ℝ) q₀, ∀ y ∈ W₀,
      fderivWithin ℝ Φ_loc S_dom (s, c y) = DΦ₁ (s, c y) := by
    intro s hs y hy
    have hnhd_eq : 𝓝[S_dom] (s, c y) = 𝓝[S₁] (s, c y) := by
      refine le_antisymm (nhdsWithin_mono _ hS_dom_sub) (nhdsWithin_le_iff.mpr ?_)
      rw [nhdsWithin_prod_eq]
      have h1 : Set.Ico (0 : ℝ) (2 * q₀) ∈ 𝓝[J₁] s := by
        refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [hs.2, hq₀_pos] : s < 2 * q₀)))) ?_
        intro t ht; exact ⟨ht.1.1, ht.2⟩
      have h2 : c '' W₀ ∈ 𝓝[c '' W₁] (c y) := by
        have hW0_nhd := (uniqueDiffOn_extChart_image x₀ hW₀_open
          (hW₀_sub_W1.trans (hW₁_sub_Uc.trans inter_subset_right))).2 (c y) ⟨y, hy, rfl⟩
        exact nhdsWithin_mono (c y) (fun w hw => by
          obtain ⟨u, hu, huw⟩ := hw
          exact huw ▸ extChartAt_target_subset_range x₀ (c.map_source (hW₁_sub_Uc hu).2)) hW0_nhd
      exact Filter.prod_mem_prod h1 h2
    have hsc_S1 : (s, c y) ∈ S₁ :=
      ⟨show s ∈ Set.Ico (0 : ℝ) (2 * q₁) from ⟨hs.1, by linarith [hs.2, hq₀_le_q1, hq₁_pos]⟩,
       show c y ∈ c '' W₁ from ⟨y, hW₀_sub_W1 hy, rfl⟩⟩
    rw [hDΦ1_def (s, c y) hsc_S1]
    exact fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEq.mp hnhd_eq)
  let f₀_lo : ℝ := fderivWithin ℝ (r₀ ∘ c.symm) SE (c x₀) (v₁ (0, c x₀)) / 2
  have hf₀_lo_pos : 0 < f₀_lo := half_pos (by rwa [hf0_x0])
  have hΦ_maps₀ : ∀ t ∈ Set.Ico (0 : ℝ) (2 * q₀), ∀ y ∈ W₀, Φ t y ∈ U ∩ c.source :=
    fun t ht y hy => hΦ_maps₁ t ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩ y (hW₀_sub_W1 hy)
  have hΦ_sm₀ : ContDiffOn ℝ ∞ Φ_loc S_dom := hΦ_loc_sm₁.mono hS_dom_sub
  refine ⟨W₀, q₀, f₀_lo, C_dρ, DΦ₁, ?_⟩
  refine ⟨hW₀_open, hx₀_W₀, hW₀_sub_W1.trans hW₁_sub_Uc,
    hq₀_pos, hf₀_lo_pos, hCdρ_pos, hΦ_maps₀, hΦ_sm₀,
    fun s hs y hy => (hDΦ_eq s hs y hy).symm, ?_⟩
  intro y hyW0 q hq t ht
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    hshrunk q hq t ht (c y) ⟨⟨y, hW₀_sub_W1 hyW0, rfl⟩, hyW0.2⟩
  have hΦ_eq : Φ_loc (t, c y) = c (Φ t y) := by
    change c (Φ t (c.symm (c y))) = c (Φ t y)
    rw [c.left_inv (hW₁_sub_Uc (hW₀_sub_W1 hyW0)).2]
  rw [hΦ_eq] at a3 a4 a7 a8
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun m hm => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a9 m hm
  rw [hΦ_eq] at b1 b3
  exact ⟨b1, b2, b3⟩

set_option maxHeartbeats 800000 in
/-- Shell-wise positive scaling function `α : M → (0, ∞)` and rescaled defining function
`r = r₀ / α`: every point `x` with `r x ≤ R_cut + 2` falls inside a boundary chart `W₀`
satisfying all quantitative derivative and scaling bounds. -/
lemma exists_shell_scaling_alpha {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M]
    {r₀ : M → ℝ} (hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀)
    (hr₀_nonneg : ∀ x, 0 ≤ r₀ x)
    (hr₀_zero : ∀ x, r₀ x = 0 ↔ x ∈ surfaceModel.boundary M)
    (hr₀_bdry : ∀ x ∈ surfaceModel.boundary M,
      ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr r₀ x u = c_x * u 0)
    {Φ : ℝ → M → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod surfaceModel) surfaceModel ∞
      (fun a : ℝ × M => Φ a.1 a.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_pos : ∀ x ∈ surfaceModel.boundary M,
      0 < derivWithin (fun q : ℝ => r₀ (Φ q x)) (Set.Ici 0) 0)
    (R_cut : ℝ) (hR_cut : 1 < R_cut) :
    ∃ (α : M → ℝ),
      ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ α ∧
      (∀ x, 0 < α x) ∧
      ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => r₀ x / α x) ∧
      (∀ x, 0 ≤ r₀ x / α x) ∧
      (∀ x, r₀ x / α x = 0 ↔ x ∈ surfaceModel.boundary M) ∧
      (∀ x ∈ surfaceModel.boundary M,
        ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr (fun y => r₀ y / α y) x u = c_x * u 0) ∧
      ∀ x : M, r₀ x / α x ≤ R_cut + 2 →
        ∃ (x₀ : M) (W₀ : Set M) (q₀ f₀_lo C_dρ b_val : ℝ) (DΦ : ℝ × E → ((ℝ × E) →L[ℝ] E)),
          IsOpen W₀ ∧ x ∈ W₀ ∧ W₀ ⊆ (extChartAt surfaceModel x₀).source ∧
          0 < q₀ ∧ 0 < f₀_lo ∧ 0 < C_dρ ∧ 0 < b_val ∧
          b_val ≤ q₀ * f₀_lo ∧
          5 * b_val * C_dρ * (3 / 4 : ℝ) / f₀_lo ≤ 1 / 32 ∧
          2 * (R_cut + 3) * (5 * b_val * C_dρ) ≤ (1 / 64 : ℝ) * f₀_lo ∧
          let c := extChartAt surfaceModel x₀
          let SE : Set E := Set.range surfaceModel
          let Φ_loc : ℝ × E → E := fun a => c (Φ a.1 (c.symm a.2))
          let S_dom : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (c '' W₀)
          let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
          let v : ℝ × E → E := fun a => DΦ a (1, 0)
          let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
          (∀ t ∈ Set.Ico (0 : ℝ) (2 * q₀), ∀ y ∈ W₀, Φ t y ∈ c.source) ∧
          ContDiffOn ℝ ∞ Φ_loc S_dom ∧
          (∀ s ∈ Set.Icc (0 : ℝ) q₀, ∀ y ∈ W₀, DΦ (s, c y) = fderivWithin ℝ Φ_loc S_dom (s, c y)) ∧
          ∀ y ∈ W₀, ∀ q ∈ Set.Icc (0 : ℝ) q₀, ∀ t ∈ Set.Icc (0 : ℝ) q₀,
            α (Φ t y) ≤ b_val ∧
            |fderivWithin ℝ (α ∘ c.symm) SE (c (Φ t y)) (v (t, c y))| ≤ 5 * b_val * C_dρ ∧
            |fderivWithin ℝ (α ∘ c.symm) SE (c y) (u (q, c y))| ≤ 5 * b_val * C_dρ ∧
            |fderivWithin ℝ (α ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y)))| ≤ 5 * b_val * C_dρ ∧
            det2 (A (q, c y)) ≠ 0 ∧
            f₀_lo ≤ fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
            (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
            fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤
              (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
            (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ∧
            fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ≤
              (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
            (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
            fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤
              (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) := by
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := surfaceModel.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  let KE : CompactExhaustion M := CompactExhaustion.choice M
  let C : ℕ → Set M := fun n => match n with | 0 => ∅ | n + 1 => KE n
  have hC_comp : ∀ n, IsCompact (C n) := fun n => by
    cases n with | zero => exact isCompact_empty | succ k => exact KE.isCompact k
  have hC_sub_int : ∀ n, C n ⊆ interior (C (n + 1)) := fun n => by
    cases n with | zero => exact empty_subset _ | succ k => exact KE.subset_interior_succ k
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun n =>
    (hC_sub_int n).trans interior_subset
  have hC_union : ⋃ n, C n = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (KE.iUnion_eq.symm ▸ mem_univ x)
    exact ⟨k + 1, hk⟩
  let S : ℕ → Set M := fun n => C (n + 1) \ interior (C n)
  let O : ℕ → Set M := fun n => interior (C (n + 2)) \ C (n - 1)
  have hS_comp : ∀ n, IsCompact (S n) := fun n => (hC_comp (n + 1)).diff isOpen_interior
  have hO_open : ∀ n, IsOpen (O n) := fun n => isOpen_interior.sdiff (hC_comp (n - 1)).isClosed
  have hS_sub_O : ∀ n, S n ⊆ O n := by
    intro n x ⟨hx1, hx2⟩
    refine ⟨hC_sub_int (n + 1) hx1, ?_⟩
    cases n with
    | zero => exact notMem_empty x
    | succ k => exact fun h => hx2 (hC_sub_int k h)
  have hS_cover : ∀ x : M, ∃ n : ℕ, x ∈ S n := by
    intro x
    have hex : ∃ n, x ∈ C (n + 1) := by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hC_union.symm ▸ mem_univ x)
      cases k with | zero => exact False.elim hk | succ n => exact ⟨n, hk⟩
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hn : Nat.find hex with
    | zero => simp [C]
    | succ k =>
      intro hmem
      have hlt : k < Nat.find hex := by omega
      exact Nat.find_min hex hlt (interior_subset hmem)
  have hO_cover : ⋃ n : ℕ, O n = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := hS_cover x
    exact ⟨n, hS_sub_O n hn⟩
  -- Smooth partition of unity `ρ : ℕ → M → ℝ` subordinate to `{O n}`
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := surfaceModel)
    isClosed_univ O hO_open (by rw [hO_cover])
  -- Key index overlap bound: for any `n` and `y ∈ O n`, `y ∈ O m` implies `m ∈ Finset.Ico (n - 2) (n + 3)`.
  have hO_overlap : ∀ n m : ℕ, ∀ y ∈ O n, y ∈ O m → m ∈ Finset.Ico (n - 2) (n + 3) := by
    intro n m y hyn hym
    rw [Finset.mem_Ico]
    constructor
    · by_contra hlt
      have hle : m + 2 ≤ n - 1 := by omega
      exact hyn.2 (hC_mono hle (interior_subset hym.1))
    · by_contra hge
      have hle : n + 2 ≤ m - 1 := by omega
      exact hym.2 (hC_mono hle (interior_subset hyn.1))
  have hbdry_closed : IsClosed (surfaceModel.boundary M) := by
    have heq : surfaceModel.boundary M = r₀ ⁻¹' {0} := by
      ext x; simp [hr₀_zero]
    rw [heq]
    exact isClosed_singleton.preimage hr₀_sm.continuous
  -- For each `n : ℕ`, cover compact `S n ∩ ∂M` by finitely many `exists_local_push_chart_bounds` charts
  -- with `ρ_fin = Finset.Ico (n - 2) (n + 3)`, and pick `b n > 0` small enough for all of them + `S n \ V_n`!
  have hshell_data : ∀ n : ℕ,
      ∃ (b_n : ℝ) (V_n : Set M),
        0 < b_n ∧ IsOpen V_n ∧
        (∀ x ∈ S n \ V_n, (R_cut + 3) * b_n < r₀ x) ∧
        ∀ x ∈ S n ∩ V_n,
          ∃ (x₀ : M) (W₀ : Set M) (q₀ f₀_lo C_dρ : ℝ) (DΦ : ℝ × E → ((ℝ × E) →L[ℝ] E)),
            IsOpen W₀ ∧ x ∈ W₀ ∧ W₀ ⊆ O n ∩ (extChartAt surfaceModel x₀).source ∧
            0 < q₀ ∧ 0 < f₀_lo ∧ 0 < C_dρ ∧
            b_n ≤ q₀ * f₀_lo ∧
            5 * b_n * C_dρ * (3 / 4 : ℝ) / f₀_lo ≤ 1 / 32 ∧
            2 * (R_cut + 3) * (5 * b_n * C_dρ) ≤ (1 / 64 : ℝ) * f₀_lo ∧
            let c := extChartAt surfaceModel x₀
            let SE : Set E := Set.range surfaceModel
            let Φ_loc : ℝ × E → E := fun a => c (Φ a.1 (c.symm a.2))
            let S_dom : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (c '' W₀)
            let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
            let v : ℝ × E → E := fun a => DΦ a (1, 0)
            let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
            (∀ t ∈ Set.Ico (0 : ℝ) (2 * q₀), ∀ y ∈ W₀, Φ t y ∈ O n ∩ c.source) ∧
            ContDiffOn ℝ ∞ Φ_loc S_dom ∧
            (∀ s ∈ Set.Icc (0 : ℝ) q₀, ∀ y ∈ W₀, DΦ (s, c y) = fderivWithin ℝ Φ_loc S_dom (s, c y)) ∧
            ∀ y ∈ W₀, ∀ q ∈ Set.Icc (0 : ℝ) q₀, ∀ t ∈ Set.Icc (0 : ℝ) q₀,
              det2 (A (q, c y)) ≠ 0 ∧
              f₀_lo ≤ fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
              (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
                fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤
                (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
              (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
                fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ∧
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ≤
                (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
              (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
                fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤
                (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
              ∀ m ∈ Finset.Ico (n - 2) (n + 3),
                |fderivWithin ℝ (ρ m ∘ c.symm) SE (c (Φ t y)) (v (t, c y))| ≤ C_dρ ∧
                |fderivWithin ℝ (ρ m ∘ c.symm) SE (c y) (u (q, c y))| ≤ C_dρ ∧
                |fderivWithin ℝ (ρ m ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y)))| ≤ C_dρ := by
    intro n
    let ρ_fin : Finset ℕ := Finset.Ico (n - 2) (n + 3)
    let idx := { x₀ : M // x₀ ∈ S n ∩ surfaceModel.boundary M }
    have hloc : ∀ p : idx,
        ∃ (W₀ : Set M) (q₀ f₀_lo C_dρ : ℝ) (DΦ : ℝ × E → ((ℝ × E) →L[ℝ] E)),
          IsOpen W₀ ∧ p.1 ∈ W₀ ∧ W₀ ⊆ O n ∩ (extChartAt surfaceModel p.1).source ∧
          0 < q₀ ∧ 0 < f₀_lo ∧ 0 < C_dρ ∧
          let c := extChartAt surfaceModel p.1
          let SE : Set E := Set.range surfaceModel
          let Φ_loc : ℝ × E → E := fun a => c (Φ a.1 (c.symm a.2))
          let S_dom : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (c '' W₀)
          let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
          let v : ℝ × E → E := fun a => DΦ a (1, 0)
          let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
          (∀ t ∈ Set.Ico (0 : ℝ) (2 * q₀), ∀ y ∈ W₀, Φ t y ∈ O n ∩ c.source) ∧
          ContDiffOn ℝ ∞ Φ_loc S_dom ∧
          (∀ s ∈ Set.Icc (0 : ℝ) q₀, ∀ y ∈ W₀, DΦ (s, c y) = fderivWithin ℝ Φ_loc S_dom (s, c y)) ∧
          ∀ y ∈ W₀, ∀ q ∈ Set.Icc (0 : ℝ) q₀, ∀ t ∈ Set.Icc (0 : ℝ) q₀,
            det2 (A (q, c y)) ≠ 0 ∧
            f₀_lo ≤ fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
            (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
            fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤
              (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
            (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ∧
            fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ≤
              (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
            (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
              fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
            fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤
              (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
            ∀ m ∈ ρ_fin,
              |fderivWithin ℝ (ρ m ∘ c.symm) SE (c (Φ t y)) (v (t, c y))| ≤ C_dρ ∧
              |fderivWithin ℝ (ρ m ∘ c.symm) SE (c y) (u (q, c y))| ≤ C_dρ ∧
              |fderivWithin ℝ (ρ m ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y)))| ≤ C_dρ :=
      fun p => exists_local_push_chart_bounds hr₀_sm hΦ_sm hΦ_zero (hO_open n)
        (hS_sub_O n p.2.1) (hΦ_pos p.1 p.2.2) ρ_fin (fun m x => ρ m x) (fun m => (ρ m).contMDiff)
    choose W_p q_p f_p C_p DΦ_p hWp_open hpWp hWp_sub hqp_pos hfp_pos hCp_pos
      hΦp_maps hΦp_sm hDΦp_eq hbp using hloc
    have hSnB_comp : IsCompact (S n ∩ surfaceModel.boundary M) :=
      (hS_comp n).inter_right hbdry_closed
    obtain ⟨F, hF_cov⟩ := hSnB_comp.elim_finite_subcover W_p hWp_open
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hpWp ⟨x, hx⟩⟩)
    let V_n : Set M := ⋃ p ∈ F, W_p p
    have hVn_open : IsOpen V_n := isOpen_biUnion fun p _ => hWp_open p
    -- Positive upper bound `b_ext` from `S n \ V_n` (compact and disjoint from `∂M`)
    have hb_ext_ex : ∃ b_ext : ℝ, 0 < b_ext ∧ ∀ x ∈ S n \ V_n, (R_cut + 3) * b_ext < r₀ x := by
      by_cases hne : (S n \ V_n).Nonempty
      · have hcomp : IsCompact (S n \ V_n) := (hS_comp n).diff hVn_open
        obtain ⟨x_min, hxm_mem, hxm_min⟩ := hcomp.exists_isMinOn hne hr₀_sm.continuous.continuousOn
        have hxm_pos : 0 < r₀ x_min := by
          have hge := hr₀_nonneg x_min
          have hne0 : r₀ x_min ≠ 0 := fun h0 =>
            hxm_mem.2 (hF_cov ⟨hxm_mem.1, (hr₀_zero x_min).mp h0⟩)
          exact lt_of_le_of_ne hge (Ne.symm hne0)
        refine ⟨r₀ x_min / (2 * (R_cut + 3)), by positivity, fun x hx => ?_⟩
        have hle : r₀ x_min ≤ r₀ x := hxm_min hx
        have hmul : (R_cut + 3) * (r₀ x_min / (2 * (R_cut + 3))) = r₀ x_min / 2 := by
          have hne' : R_cut + 3 ≠ 0 := by linarith
          field_simp [hne']
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun x hx => by rw [hne] at hx; exact False.elim hx⟩
    obtain ⟨b_ext, hb_ext_pos, hb_ext⟩ := hb_ext_ex
    -- Per-chart bound `b_chart p` for `p ∈ F`
    let b_chart : idx → ℝ := fun p =>
      min (q_p p * f_p p)
        (min (f_p p / (120 * C_p p)) (f_p p / (640 * (R_cut + 3) * C_p p)))
    have hb_chart_pos : ∀ p : idx, 0 < b_chart p := fun p => by
      have h1 := hqp_pos p; have h2 := hfp_pos p; have h3 := hCp_pos p
      exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
    -- Take finite min of `b_ext` and `{b_chart p | p ∈ F}` via `Finset.cons_induction`!
    have hfin_min : ∀ G : Finset idx, ∃ b_G : ℝ, 0 < b_G ∧ b_G ≤ b_ext ∧
        ∀ p ∈ G, b_G ≤ b_chart p := by
      intro G
      refine Finset.cons_induction ?_ ?_ G
      · exact ⟨b_ext, hb_ext_pos, le_rfl, fun p hp => by simp at hp⟩
      · intro a s ha ⟨b_s, hbs_pos, hbs_ext, hbs_le⟩
        refine ⟨min b_s (b_chart a), lt_min hbs_pos (hb_chart_pos a),
          (min_le_left _ _).trans hbs_ext, fun p hp => ?_⟩
        rcases Finset.mem_cons.mp hp with rfl | hps
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hbs_le p hps)
    obtain ⟨b_n, hbn_pos, hbn_ext, hbn_F⟩ := hfin_min F
    refine ⟨b_n, V_n, hbn_pos, hVn_open, ?_, ?_⟩
    · intro x hx
      have h1 : (R_cut + 3) * b_n ≤ (R_cut + 3) * b_ext := by nlinarith
      linarith [hb_ext x hx]
    · intro x ⟨_, hxV⟩
      simp only [V_n, mem_iUnion, exists_prop] at hxV
      obtain ⟨p, hpF, hxWp⟩ := hxV
      have hle_p : b_n ≤ b_chart p := hbn_F p hpF
      have h1 : b_n ≤ q_p p * f_p p := hle_p.trans (min_le_left _ _)
      have h2_raw : b_n ≤ f_p p / (120 * C_p p) :=
        hle_p.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h3_raw : b_n ≤ f_p p / (640 * (R_cut + 3) * C_p p) :=
        hle_p.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hfp : 0 < f_p p := hfp_pos p
      have hCp : 0 < C_p p := hCp_pos p
      have h2 : 5 * b_n * C_p p * (3 / 4 : ℝ) / f_p p ≤ 1 / 32 := by
        rw [div_le_iff₀ hfp]
        have hb2 : b_n * (120 * C_p p) ≤ f_p p := (le_div_iff₀ (by positivity)).mp h2_raw
        linarith
      have h3 : 2 * (R_cut + 3) * (5 * b_n * C_p p) ≤ (1 / 64 : ℝ) * f_p p := by
        have hb3 : b_n * (640 * (R_cut + 3) * C_p p) ≤ f_p p :=
          (le_div_iff₀ (by positivity)).mp h3_raw
        linarith
      exact ⟨p.1, W_p p, q_p p, f_p p, C_p p, DΦ_p p, hWp_open p, hxWp, hWp_sub p,
        hqp_pos p, hfp, hCp, h1, h2, h3, hΦp_maps p, hΦp_sm p, hDΦp_eq p, hbp p⟩
  choose b_n V_n hbn_pos hVn_open hbn_ext hbn_in using hshell_data
  -- Define positive antitone sequence `c_seq m := min_{k ≤ m + 2} b_n k`!
  let c_seq : ℕ → ℝ := fun m =>
    (Finset.range (m + 3)).inf' (Finset.nonempty_range_iff.mpr (by omega)) b_n
  have hc_pos : ∀ m, 0 < c_seq m := fun m => by
    rw [Finset.lt_inf'_iff]
    intro k _; exact hbn_pos k
  have hc_le : ∀ m k, k ≤ m + 2 → c_seq m ≤ b_n k := fun m k hk =>
    Finset.inf'_le b_n (Finset.mem_range.mpr (by omega))
  -- Define global `α : M → ℝ := fun x => ∑ᶠ m : ℕ, c_seq m * ρ m x`
  let α : M → ℝ := fun x => ∑ᶠ m : ℕ, c_seq m * ρ m x
  have hα_eq_fin : ∀ n : ℕ, ∀ y ∈ O n,
      α y = ∑ m ∈ Finset.Ico (n - 2) (n + 3), c_seq m * ρ m y := by
    intro n y hyn
    have h1 : α y = ∑ m ∈ ρ.finsupport y, c_seq m * ρ m y := by
      simpa [α, smul_eq_mul, mul_comm] using (ρ.sum_finsupport_smul_eq_finsum y (fun m _ => c_seq m)).symm
    rw [h1]
    have hsub : ρ.finsupport y ⊆ Finset.Ico (n - 2) (n + 3) := by
      intro m hm
      have hym : y ∈ O m := hρ_sub m (subset_closure ((ρ.mem_finsupport y).mp hm))
      exact hO_overlap n m y hyn hym
    refine Finset.sum_subset hsub fun m _ hm => ?_
    have h0 : ρ m y = 0 := by
      rw [ρ.mem_finsupport] at hm
      simpa [Function.mem_support] using hm
    rw [h0, mul_zero]
  have hα_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ α := by
    intro x
    obtain ⟨n, hn⟩ := hS_cover x
    have hxn : x ∈ O n := hS_sub_O n hn
    have hfin_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞
        (fun y => ∑ m ∈ Finset.Ico (n - 2) (n + 3), c_seq m * ρ m y) := by
      have hsum : ∀ G : Finset ℕ, ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞
          (fun y => ∑ m ∈ G, c_seq m * ρ m y) := by
        intro G
        refine Finset.cons_induction ?_ ?_ G
        · simpa using contMDiff_const
        · intro a s ha ih
          simp only [Finset.sum_cons]
          exact (contMDiff_const.mul (ρ a).contMDiff).add ih
      exact hsum _
    refine (hfin_sm x).congr_of_eventuallyEq ?_
    filter_upwards [(hO_open n).mem_nhds hxn] with y hy
    exact hα_eq_fin n y hy
  have hα_pos : ∀ x, 0 < α x := by
    intro x
    obtain ⟨n, hn⟩ := hS_cover x
    have hxn : x ∈ O n := hS_sub_O n hn
    rw [hα_eq_fin n x hxn]
    have hsum1 : ∑ m ∈ Finset.Ico (n - 2) (n + 3), ρ m x = 1 := by
      have hsub : ρ.finsupport x ⊆ Finset.Ico (n - 2) (n + 3) := fun m hm =>
        hO_overlap n m x hxn (hρ_sub m (subset_closure ((ρ.mem_finsupport x).mp hm)))
      exact ρ.sum_finsupport' x (mem_univ x) hsub
    have hex : ∃ m ∈ Finset.Ico (n - 2) (n + 3), 0 < ρ m x := by
      by_contra hall; push Not at hall
      have hle : ∑ m ∈ Finset.Ico (n - 2) (n + 3), ρ m x ≤ 0 :=
        Finset.sum_nonpos fun m hm => hall m hm
      linarith
    obtain ⟨m₀, hm₀, hρm₀⟩ := hex
    have hle := Finset.single_le_sum (f := fun m => c_seq m * ρ m x)
      (fun m _ => mul_nonneg (le_of_lt (hc_pos m)) (ρ.nonneg m x)) hm₀
    exact lt_of_lt_of_le (mul_pos (hc_pos m₀) hρm₀) hle
  have hα_le_bn : ∀ n : ℕ, ∀ y ∈ O n, α y ≤ b_n n := by
    intro n y hyn
    rw [hα_eq_fin n y hyn]
    have hsum1 : ∑ m ∈ Finset.Ico (n - 2) (n + 3), ρ m y = 1 := by
      have hsub : ρ.finsupport y ⊆ Finset.Ico (n - 2) (n + 3) := fun m hm =>
        hO_overlap n m y hyn (hρ_sub m (subset_closure ((ρ.mem_finsupport y).mp hm)))
      exact ρ.sum_finsupport' y (mem_univ y) hsub
    calc ∑ m ∈ Finset.Ico (n - 2) (n + 3), c_seq m * ρ m y
        ≤ ∑ m ∈ Finset.Ico (n - 2) (n + 3), b_n n * ρ m y := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Ico] at hm
          exact mul_le_mul_of_nonneg_right (hc_le m n (by omega)) (ρ.nonneg m y)
      _ = b_n n * ∑ m ∈ Finset.Ico (n - 2) (n + 3), ρ m y := (Finset.mul_sum _ _ _).symm
      _ = b_n n := by rw [hsum1, mul_one]
  -- Smoothness and boundary derivative of `r := fun x => r₀ x / α x`
  have hr_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => r₀ x / α x) := by
    intro x
    have hinv : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞ (fun y => (α y)⁻¹) x :=
      (contDiffAt_inv ℝ (ne_of_gt (hα_pos x))).contMDiffAt.comp x (hα_sm x)
    have hmul := (hr₀_sm x).mul hinv
    have heq : (r₀ * fun y => (α y)⁻¹) = fun y => r₀ y / α y := funext fun y => (div_eq_mul_inv _ _).symm
    rwa [heq] at hmul
  have hr_nonneg : ∀ x, 0 ≤ r₀ x / α x := fun x =>
    div_nonneg (hr₀_nonneg x) (le_of_lt (hα_pos x))
  have hr_zero : ∀ x, r₀ x / α x = 0 ↔ x ∈ surfaceModel.boundary M := fun x => by
    rw [div_eq_zero_iff]
    simp [ne_of_gt (hα_pos x), hr₀_zero x]
  have hr_bdry : ∀ x ∈ surfaceModel.boundary M,
      ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr (fun y => r₀ y / α y) x u = c_x * u 0 := by
    intro x hx
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := hr₀_bdry x hx
    let cx := extChartAt surfaceModel x
    let SE : Set E := Set.range surfaceModel
    have hcx_mem : cx x ∈ SE := extChartAt_target_subset_range x (mem_extChartAt_target x)
    have hr0_fd : HasFDerivWithinAt (fun z : E => r₀ (cx.symm z))
        (c₀ • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ)) SE (cx x) := by
      have h1 : HasFDerivWithinAt (fun z : E => r₀ (cx.symm z))
          (fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x)) SE (cx x) :=
        ((contMDiffAt_iff.mp (hr₀_sm x)).2.differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hclm : fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x) =
          c₀ • (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) := by
        apply ContinuousLinearMap.ext; intro u
        have hmd_r0 : MDifferentiableAt surfaceModel 𝓘(ℝ, ℝ) r₀ x := hr₀_sm.mdifferentiable (by simp) x
        have hdef : mfderiv surfaceModel 𝓘(ℝ, ℝ) r₀ x = fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x) := by
          simp only [mfderiv, hmd_r0, ↓reduceIte]; rfl
        have h2 : dr r₀ x u = fderivWithin ℝ (r₀ ∘ cx.symm) SE (cx x) u := by
          change lineForm (r₀ x) (mfderiv surfaceModel 𝓘(ℝ, ℝ) r₀ x u) = _
          rw [congr_arg (fun L => L u) hdef]
          exact lineForm_apply (r₀ x) _
        rw [← h2, hc₀ u]; simp
      rwa [hclm] at h1
    have hinv_sm : ContMDiffAt surfaceModel 𝓘(ℝ, ℝ) ∞ (fun y => (α y)⁻¹) x :=
      (contDiffAt_inv ℝ (ne_of_gt (hα_pos x))).contMDiffAt.comp x (hα_sm x)
    have hinv_fd : DifferentiableWithinAt ℝ (fun z : E => (α (cx.symm z))⁻¹) SE (cx x) :=
      ((contMDiffAt_iff.mp hinv_sm).2).differentiableWithinAt (by simp)
    have hmul := hr0_fd.fun_mul hinv_fd.hasFDerivWithinAt
    have hr0_x : r₀ (cx.symm (cx x)) = 0 := by
      rw [cx.left_inv (mem_extChartAt_source x)]; exact (hr₀_zero x).mpr hx
    have hα_x : (α (cx.symm (cx x)))⁻¹ = (α x)⁻¹ := by rw [cx.left_inv (mem_extChartAt_source x)]
    rw [hr0_x, hα_x, zero_smul, zero_add, smul_smul] at hmul
    refine ⟨(α x)⁻¹ * c₀, mul_pos (inv_pos.mpr (hα_pos x)) hc₀_pos, fun u => ?_⟩
    have hmd_r : MDifferentiableAt surfaceModel 𝓘(ℝ, ℝ) (fun y => r₀ y / α y) x :=
      hr_sm.mdifferentiable (by simp) x
    have hdef : mfderiv surfaceModel 𝓘(ℝ, ℝ) (fun y => r₀ y / α y) x =
        fderivWithin ℝ ((fun y => r₀ y / α y) ∘ cx.symm) SE (cx x) := by
      simp only [mfderiv, hmd_r, ↓reduceIte]; rfl
    have heq_fn : ((fun y => r₀ y / α y) ∘ cx.symm) = fun z : E => r₀ (cx.symm z) * (α (cx.symm z))⁻¹ := by
      funext z; simp [div_eq_mul_inv]
    have hstep1 : dr (fun y => r₀ y / α y) x u =
        fderivWithin ℝ ((fun y => r₀ y / α y) ∘ cx.symm) SE (cx x) u := by
      change lineForm (r₀ x / α x) (mfderiv surfaceModel 𝓘(ℝ, ℝ) (fun y => r₀ y / α y) x u) = _
      rw [congr_arg (fun L => L u) hdef]
      exact lineForm_apply (r₀ x / α x) _
    rw [hstep1, heq_fn, hmul.fderivWithin (surfaceModel.uniqueDiffOn (cx x) hcx_mem)]
    simp [smul_eq_mul]
  refine ⟨α, hα_sm, hα_pos, hr_sm, hr_nonneg, hr_zero, hr_bdry, ?_⟩
  -- For any `x` with `r₀ x / α x ≤ R_cut + 2`: `x ∈ S n`, so `x ∈ V_n`, giving the chart package!
  intro x hx_le
  obtain ⟨n, hxS⟩ := hS_cover x
  have hxV : x ∈ V_n n := by
    by_contra hx_nV
    have hlt := hbn_ext n x ⟨hxS, hx_nV⟩
    have hαx_le : α x ≤ b_n n := hα_le_bn n x (hS_sub_O n hxS)
    have hr_gt : R_cut + 3 < r₀ x / α x := by
      rw [lt_div_iff₀ (hα_pos x)]
      have h1 : (R_cut + 3) * α x ≤ (R_cut + 3) * b_n n := by nlinarith
      linarith
    linarith
  obtain ⟨x₀, W₀, q₀, f₀_lo, C_dρ, DΦ, hW₀_open, hxW₀, hW₀_sub, hq₀_pos, hf₀_pos, hC_pos,
    hb1, hb2, hb3, hΦ_maps, hΦ_sm_loc, hDΦ_eq, hbounds⟩ := hbn_in n x ⟨hxS, hxV⟩
  refine ⟨x₀, W₀, q₀, f₀_lo, C_dρ, b_n n, DΦ, hW₀_open, hxW₀, hW₀_sub.trans inter_subset_right,
    hq₀_pos, hf₀_pos, hC_pos, hbn_pos n, hb1, hb2, hb3,
    fun t ht y hy => (hΦ_maps t ht y hy).2, hΦ_sm_loc, hDΦ_eq, ?_⟩
  intro y hyW0 q hq t ht
  let c := extChartAt surfaceModel x₀
  let SE : Set E := Set.range surfaceModel
  have hΦty_O : Φ t y ∈ O n := (hΦ_maps t ⟨ht.1, by linarith [ht.2, hq₀_pos]⟩ y hyW0).1
  have hΦty_c : Φ t y ∈ c.source := (hΦ_maps t ⟨ht.1, by linarith [ht.2, hq₀_pos]⟩ y hyW0).2
  have hy_O : y ∈ O n := (hW₀_sub hyW0).1
  have hy_c : y ∈ c.source := (hW₀_sub hyW0).2
  obtain ⟨hdet, hf0, hr1l, hr1h, hr2l, hr2h, hr3l, hr3h, hρb⟩ := hbounds y hyW0 q hq t ht
  -- Helper: bound `|fderivWithin (α ∘ c.symm) SE (c z) w|` for `z ∈ O n ∩ c.source`!
  have hdα_bound : ∀ z ∈ O n ∩ c.source, ∀ w : E,
      (∀ m ∈ Finset.Ico (n - 2) (n + 3), |fderivWithin ℝ (ρ m ∘ c.symm) SE (c z) w| ≤ C_dρ) →
      |fderivWithin ℝ (α ∘ c.symm) SE (c z) w| ≤ 5 * b_n n * C_dρ := by
    intro z ⟨hzO, hzc⟩ w hw
    have hev : (α ∘ c.symm) =ᶠ[𝓝[SE] (c z)]
        (fun u : E => ∑ m ∈ Finset.Ico (n - 2) (n + 3), c_seq m * ρ m (c.symm u)) := by
      have h1 : c.target ∈ 𝓝[SE] (c z) := extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hzc
      have hc_cont : ContinuousWithinAt c.symm SE (c z) :=
        ((continuousOn_extChartAt_symm x₀).continuousWithinAt (c.map_source hzc)).mono_of_mem_nhdsWithin h1
      have h2 : c.symm ⁻¹' O n ∈ 𝓝[SE] (c z) := by
        refine hc_cont.preimage_mem_nhdsWithin ?_
        rw [c.left_inv hzc]
        exact (hO_open n).mem_nhds hzO
      filter_upwards [h2] with u hu
      exact hα_eq_fin n (c.symm u) hu
    have hsum_fd : ∀ G : Finset ℕ,
        HasFDerivWithinAt (fun u : E => ∑ m ∈ G, c_seq m * ρ m (c.symm u))
          (∑ m ∈ G, c_seq m • fderivWithin ℝ (ρ m ∘ c.symm) SE (c z)) SE (c z) := by
      intro G
      refine Finset.cons_induction ?_ ?_ G
      · simpa using hasFDerivWithinAt_const (0 : ℝ) (c z) SE
      · intro a s ha ih
        simp only [Finset.sum_cons]
        have ha_diff : DifferentiableWithinAt ℝ (ρ a ∘ c.symm) SE (c z) := by
          have hcs : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm SE (c z) :=
            (contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c z) (c.map_source hzc)).mono_of_mem_nhdsWithin
              (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hzc)
          have hcomp := ((ρ a).contMDiff (c.symm (c z))).comp_contMDiffWithinAt (c z) hcs
          exact ((contMDiffWithinAt_iff_contDiffWithinAt.mp hcomp).differentiableWithinAt (by simp))
        exact (ha_diff.hasFDerivWithinAt.const_mul (c_seq a)).fun_add ih
    have hcz_SE : c z ∈ SE := extChartAt_target_subset_range x₀ (c.map_source hzc)
    have hfd_eq : fderivWithin ℝ (α ∘ c.symm) SE (c z) =
        ∑ m ∈ Finset.Ico (n - 2) (n + 3), c_seq m • fderivWithin ℝ (ρ m ∘ c.symm) SE (c z) := by
      rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hcz_SE),
        (hsum_fd _).fderivWithin (surfaceModel.uniqueDiffOn (c z) hcz_SE)]
    rw [hfd_eq, FunLike.coe_sum, Finset.sum_apply]
    calc |∑ m ∈ Finset.Ico (n - 2) (n + 3), (c_seq m • fderivWithin ℝ (ρ m ∘ c.symm) SE (c z)) w|
        ≤ ∑ m ∈ Finset.Ico (n - 2) (n + 3), |(c_seq m • fderivWithin ℝ (ρ m ∘ c.symm) SE (c z)) w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico (n - 2) (n + 3), b_n n * C_dρ := by
          refine Finset.sum_le_sum fun m hm => ?_
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hc_pos m)]
          rw [Finset.mem_Ico] at hm
          exact mul_le_mul (hc_le m n (by omega)) (hw m (Finset.mem_Ico.mpr hm)) (abs_nonneg _) (le_of_lt (hbn_pos n))
      _ = ((Finset.Ico (n - 2) (n + 3)).card : ℝ) * (b_n n * C_dρ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (b_n n * C_dρ) := by
          have hcard : (Finset.Ico (n - 2) (n + 3)).card ≤ 5 := by
            rw [Nat.card_Ico]; omega
          have hcard_r : ((Finset.Ico (n - 2) (n + 3)).card : ℝ) ≤ 5 := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcard_r (mul_nonneg (le_of_lt (hbn_pos n)) (le_of_lt hC_pos))
      _ = 5 * b_n n * C_dρ := by ring
  refine ⟨hα_le_bn n (Φ t y) hΦty_O,
    hdα_bound (Φ t y) ⟨hΦty_O, hΦty_c⟩ _ (fun m hm => (hρb m hm).1),
    hdα_bound y ⟨hy_O, hy_c⟩ _ (fun m hm => (hρb m hm).2.1),
    hdα_bound (Φ t y) ⟨hΦty_O, hΦty_c⟩ _ (fun m hm => (hρb m hm).2.2),
    hdet, hf0, hr1l, hr1h, hr2l, hr2h, hr3l, hr3h⟩

/-- Helper: differentiate `t ↦ f (Φ t y)` inside chart `c = extChartAt surfaceModel x₀` using `DΦ`. -/
lemma hasDerivAt_comp_chart_push {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    {x₀ : M} {W₀ : Set M} (_hW₀_open : IsOpen W₀) (hW₀_sub : W₀ ⊆ (extChartAt surfaceModel x₀).source)
    {q₀ : ℝ} (hq₀_pos : 0 < q₀)
    {Φ : ℝ → M → M} {DΦ : ℝ × E → ((ℝ × E) →L[ℝ] E)}
    (hΦ_maps : ∀ t ∈ Set.Ico (0 : ℝ) (2 * q₀), ∀ y ∈ W₀, Φ t y ∈ (extChartAt surfaceModel x₀).source)
    (hΦ_sm : ContDiffOn ℝ ∞ (fun a : ℝ × E => extChartAt surfaceModel x₀ (Φ a.1 ((extChartAt surfaceModel x₀).symm a.2)))
      (Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (extChartAt surfaceModel x₀ '' W₀)))
    (hDΦ_eq : ∀ s ∈ Set.Icc (0 : ℝ) q₀, ∀ y ∈ W₀,
      DΦ (s, extChartAt surfaceModel x₀ y) =
        fderivWithin ℝ (fun a : ℝ × E => extChartAt surfaceModel x₀ (Φ a.1 ((extChartAt surfaceModel x₀).symm a.2)))
          (Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (extChartAt surfaceModel x₀ '' W₀)) (s, extChartAt surfaceModel x₀ y))
    {f : M → ℝ} (hf_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ f)
    {y : M} (hyW0 : y ∈ W₀) :
    let c := extChartAt surfaceModel x₀
    let SE : Set E := Set.range surfaceModel
    ContinuousOn (fun t : ℝ => f (Φ t y)) (Set.Icc 0 q₀) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) q₀,
      HasDerivAt (fun s : ℝ => f (Φ s y))
        (fderivWithin ℝ (f ∘ c.symm) SE (c (Φ t y)) (DΦ (t, c y) (1, 0))) t := by
  let c := extChartAt surfaceModel x₀
  let SE : Set E := Set.range surfaceModel
  let Φ_loc : ℝ × E → E := fun a => c (Φ a.1 (c.symm a.2))
  let S_dom : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (c '' W₀)
  have hy_src : y ∈ c.source := hW₀_sub hyW0
  have hΦ_eq : ∀ s ∈ Set.Ico (0 : ℝ) (2 * q₀), f (Φ s y) = (f ∘ c.symm) (Φ_loc (s, c y)) := by
    intro s hs
    change f (Φ s y) = f (c.symm (c (Φ s (c.symm (c y)))))
    rw [c.left_inv hy_src, c.left_inv (hΦ_maps s hs y hyW0)]
  have hmaps_Icc : MapsTo (fun s : ℝ => (s, c y)) (Set.Icc 0 q₀) S_dom :=
    fun s hs => ⟨⟨hs.1, by linarith [hs.2, hq₀_pos]⟩, ⟨y, hyW0, rfl⟩⟩
  have hcont : ContinuousOn (fun s : ℝ => f (Φ s y)) (Set.Icc 0 q₀) := by
    intro s hs
    have hs_Ico : s ∈ Set.Ico (0 : ℝ) (2 * q₀) := ⟨hs.1, by linarith [hs.2, hq₀_pos]⟩
    have h1 : ContinuousWithinAt (fun u : ℝ => Φ_loc (u, c y)) (Set.Icc 0 q₀) s :=
      (hΦ_sm.continuousOn (s, c y) (hmaps_Icc hs)).comp_of_eq
        (continuousWithinAt_id.prodMk continuousWithinAt_const) hmaps_Icc rfl
    have hcs : ContinuousWithinAt (f ∘ c.symm) SE (c (Φ s y)) := by
      have hsc : Φ s y ∈ c.source := hΦ_maps s hs_Ico y hyW0
      have h1' : ContinuousWithinAt c.symm SE (c (Φ s y)) :=
        ((continuousOn_extChartAt_symm x₀).continuousWithinAt (c.map_source hsc)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hsc)
      exact (hf_sm.continuous.continuousAt).comp_continuousWithinAt h1'
    have hΦ_s : Φ_loc (s, c y) = c (Φ s y) := by
      change c (Φ s (c.symm (c y))) = c (Φ s y); rw [c.left_inv hy_src]
    have h2 : ContinuousWithinAt (fun u : ℝ => (f ∘ c.symm) (Φ_loc (u, c y))) (Set.Icc 0 q₀) s :=
      hcs.comp_of_eq h1 (fun u hu => by
        change c (Φ u (c.symm (c y))) ∈ SE
        rw [c.left_inv hy_src]
        exact extChartAt_target_subset_range x₀ (c.map_source (hΦ_maps u ⟨hu.1, by linarith [hu.2, hq₀_pos]⟩ y hyW0))) hΦ_s
    refine h2.congr (fun u hu => hΦ_eq u ⟨hu.1, by linarith [hu.2, hq₀_pos]⟩) (hΦ_eq s hs_Ico)
  refine ⟨hcont, fun t ht => ?_⟩
  have ht_Ico : t ∈ Set.Ico (0 : ℝ) (2 * q₀) := ⟨le_of_lt ht.1, by linarith [ht.2]⟩
  have hΦ_t : Φ_loc (t, c y) = c (Φ t y) := by
    change c (Φ t (c.symm (c y))) = c (Φ t y); rw [c.left_inv hy_src]
  have hΦ_fd : HasFDerivWithinAt Φ_loc (DΦ (t, c y)) S_dom (t, c y) := by
    rw [hDΦ_eq t ⟨le_of_lt ht.1, le_of_lt ht.2⟩ y hyW0]
    exact ((hΦ_sm (t, c y) ⟨ht_Ico, ⟨y, hyW0, rfl⟩⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hinl : HasFDerivAt (fun s : ℝ => (s, c y)) (ContinuousLinearMap.inl ℝ ℝ E) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const (c y) t)
  have hcurve : HasFDerivWithinAt (Φ_loc ∘ fun s : ℝ => (s, c y))
      ((DΦ (t, c y)).comp (ContinuousLinearMap.inl ℝ ℝ E)) (Set.Ioo 0 q₀) t :=
    HasFDerivWithinAt.comp (f := fun s : ℝ => (s, c y)) t hΦ_fd
      (hinl.hasFDerivWithinAt (s := Set.Ioo 0 q₀))
      (fun s hs => ⟨⟨le_of_lt hs.1, by linarith [hs.2]⟩, ⟨y, hyW0, rfl⟩⟩)
  have hf_fd : HasFDerivWithinAt (f ∘ c.symm)
      (fderivWithin ℝ (f ∘ c.symm) SE (c (Φ t y))) SE (c (Φ t y)) := by
    have hsc : Φ t y ∈ c.source := hΦ_maps t ht_Ico y hyW0
    have hcs_m : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm SE (c (Φ t y)) :=
      (contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c (Φ t y)) (c.map_source hsc)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hsc)
    have hcomp := (hf_sm (c.symm (c (Φ t y)))).comp_contMDiffWithinAt (c (Φ t y)) hcs_m
    exact ((contMDiffWithinAt_iff_contDiffWithinAt.mp hcomp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hf_fd' : HasFDerivWithinAt (f ∘ c.symm)
      (fderivWithin ℝ (f ∘ c.symm) SE (c (Φ t y))) SE ((Φ_loc ∘ fun s : ℝ => (s, c y)) t) := by
    simpa only [Function.comp_apply, hΦ_t] using hf_fd
  have hmaps_SE : MapsTo (Φ_loc ∘ fun s : ℝ => (s, c y)) (Set.Ioo 0 q₀) SE := by
    intro s hs
    change c (Φ s (c.symm (c y))) ∈ SE
    rw [c.left_inv hy_src]
    exact extChartAt_target_subset_range x₀ (c.map_source (hΦ_maps s ⟨le_of_lt hs.1, by linarith [hs.2]⟩ y hyW0))
  have htot := HasFDerivWithinAt.comp t hf_fd' hcurve hmaps_SE
  have htot_at : HasDerivAt ((f ∘ c.symm) ∘ (Φ_loc ∘ fun s : ℝ => (s, c y)))
      (fderivWithin ℝ (f ∘ c.symm) SE (c (Φ t y)) (DΦ (t, c y) (1, 0))) t := by
    simpa [ContinuousLinearMap.comp_apply] using (htot.hasFDerivAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  refine htot_at.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact hΦ_eq s ⟨le_of_lt hs.1, by linarith [hs.2]⟩

/-- Quantitative chart MVT bounds for `α`, `r = r₀ / α`, `L_r`, and the canonical implicit travel
time `τ y s := sInf { t | 0 ≤ t ∧ s ≤ r (Φ t y) - r y }` on a chart neighborhood `W₀`. -/
lemma chart_push_r_bounds {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    {r₀ α : M → ℝ}
    (hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀)
    (hr₀_nonneg : ∀ x, 0 ≤ r₀ x)
    (hα_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ α)
    (hα_pos : ∀ x, 0 < α x)
    (hr_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => r₀ x / α x))
    {Φ : ℝ → M → M} (hΦ_zero : ∀ x, Φ 0 x = x)
    {R_cut : ℝ} (hR_cut : 1 < R_cut)
    {x₀ : M} {W₀ : Set M} (hW₀_open : IsOpen W₀) (hW₀_sub : W₀ ⊆ (extChartAt surfaceModel x₀).source)
    {q₀ f₀_lo C_dρ b_val : ℝ} (hq₀_pos : 0 < q₀) (hf₀_pos : 0 < f₀_lo) (hC_pos : 0 < C_dρ) (hb_pos : 0 < b_val)
    (hb1 : b_val ≤ q₀ * f₀_lo)
    (hb2 : 5 * b_val * C_dρ * (3 / 4 : ℝ) / f₀_lo ≤ 1 / 32)
    (hb3 : 2 * (R_cut + 3) * (5 * b_val * C_dρ) ≤ (1 / 64 : ℝ) * f₀_lo)
    {DΦ : ℝ × E → ((ℝ × E) →L[ℝ] E)}
    (hΦ_maps : ∀ t ∈ Set.Ico (0 : ℝ) (2 * q₀), ∀ y ∈ W₀, Φ t y ∈ (extChartAt surfaceModel x₀).source)
    (hΦ_sm : ContDiffOn ℝ ∞ (fun a : ℝ × E => extChartAt surfaceModel x₀ (Φ a.1 ((extChartAt surfaceModel x₀).symm a.2)))
      (Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (extChartAt surfaceModel x₀ '' W₀)))
    (hDΦ_eq : ∀ s ∈ Set.Icc (0 : ℝ) q₀, ∀ y ∈ W₀,
      DΦ (s, extChartAt surfaceModel x₀ y) =
        fderivWithin ℝ (fun a : ℝ × E => extChartAt surfaceModel x₀ (Φ a.1 ((extChartAt surfaceModel x₀).symm a.2)))
          (Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (extChartAt surfaceModel x₀ '' W₀)) (s, extChartAt surfaceModel x₀ y))
    (hbounds : ∀ y ∈ W₀, ∀ q ∈ Set.Icc (0 : ℝ) q₀, ∀ t ∈ Set.Icc (0 : ℝ) q₀,
      let c := extChartAt surfaceModel x₀
      let SE : Set E := Set.range surfaceModel
      let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
      let v : ℝ × E → E := fun a => DΦ a (1, 0)
      let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
      α (Φ t y) ≤ b_val ∧
      |fderivWithin ℝ (α ∘ c.symm) SE (c (Φ t y)) (v (t, c y))| ≤ 5 * b_val * C_dρ ∧
      |fderivWithin ℝ (α ∘ c.symm) SE (c y) (u (q, c y))| ≤ 5 * b_val * C_dρ ∧
      |fderivWithin ℝ (α ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y)))| ≤ 5 * b_val * C_dρ ∧
      det2 (A (q, c y)) ≠ 0 ∧
      f₀_lo ≤ fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
      (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
      fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤
        (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
      (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ∧
      fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ≤
        (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
      (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
      fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤
        (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)))
    {y : M} (hyW0 : y ∈ W₀) (hy_le : r₀ y / α y ≤ R_cut + 2) :
    let c := extChartAt surfaceModel x₀
    let SE : Set E := Set.range surfaceModel
    let r : M → ℝ := fun z => r₀ z / α z
    let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
    let v : ℝ × E → E := fun a => DΦ a (1, 0)
    let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
    let f0 : ℝ := fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y))
    let t_hi : ℝ := (3 / 4 : ℝ) * α y / f0
    let τ : M → ℝ → ℝ := fun z s => sInf { t : ℝ | 0 ≤ t ∧ s ≤ r (Φ t z) - r z }
    0 < f0 ∧ 0 < t_hi ∧ t_hi ≤ (3 / 4 : ℝ) * q₀ ∧
    dr r y ≠ 0 ∧
    (∀ q ∈ Set.Icc (0 : ℝ) t_hi, ∀ t ∈ Set.Icc (0 : ℝ) t_hi,
      (7 / 8 : ℝ) * (α y)⁻¹ * f0 ≤ fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
      fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0 ∧
      (7 / 8 : ℝ) * (α y)⁻¹ * f0 ≤ fderivWithin ℝ (r ∘ c.symm) SE (c y) (u (q, c y)) ∧
      fderivWithin ℝ (r ∘ c.symm) SE (c y) (u (q, c y)) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0 ∧
      (7 / 8 : ℝ) * (α y)⁻¹ * f0 ≤ fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
      fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0) ∧
    ∀ s ∈ Set.Ioo (1 / 16 : ℝ) (7 / 16 : ℝ),
      0 < τ y s ∧ τ y s < (4 / 7 : ℝ) * α y / f0 ∧ r (Φ (τ y s) y) - r y = s := by
  let c := extChartAt surfaceModel x₀
  let SE : Set E := Set.range surfaceModel
  let r : M → ℝ := fun z => r₀ z / α z
  let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let v : ℝ × E → E := fun a => DΦ a (1, 0)
  let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
  let f0 : ℝ := fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y))
  let t_hi : ℝ := (3 / 4 : ℝ) * α y / f0
  let τ : M → ℝ → ℝ := fun z s => sInf { t : ℝ | 0 ≤ t ∧ s ≤ r (Φ t z) - r z }
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) q₀ := ⟨le_rfl, le_of_lt hq₀_pos⟩
  have hb0 := hbounds y hyW0 0 h0_mem 0 h0_mem
  have hαy_le : α y ≤ b_val := by simpa [hΦ_zero] using hb0.1
  have hf0_ge : f₀_lo ≤ f0 := hb0.2.2.2.2.2.1
  have hf0_pos' : 0 < f0 := lt_of_lt_of_le hf₀_pos hf0_ge
  have hαy_pos : 0 < α y := hα_pos y
  have ht_hi_pos : 0 < t_hi := by positivity
  have ht_hi_le : t_hi ≤ (3 / 4 : ℝ) * q₀ := by
    dsimp only [t_hi]
    rw [div_le_iff₀ hf0_pos']
    have h1 : α y ≤ q₀ * f0 := by nlinarith
    linarith
  have ht_hi_lt_q0 : t_hi < q₀ := by linarith
  -- Derivative formula for `r ∘ c.symm` at any `p ∈ c.source`
  have hLr_eq : ∀ p ∈ c.source, ∀ w : E,
      fderivWithin ℝ (r ∘ c.symm) SE (c p) w =
        (α p)⁻¹ * (fderivWithin ℝ (r₀ ∘ c.symm) SE (c p) w -
          r p * fderivWithin ℝ (α ∘ c.symm) SE (c p) w) := by
    intro p hp w
    have hcs_m : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm SE (c p) :=
      (contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c p) (c.map_source hp)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hp)
    have hr0_fd : HasFDerivWithinAt (r₀ ∘ c.symm) (fderivWithin ℝ (r₀ ∘ c.symm) SE (c p)) SE (c p) :=
      ((contMDiffWithinAt_iff_contDiffWithinAt.mp
        ((hr₀_sm (c.symm (c p))).comp_contMDiffWithinAt (c p) hcs_m)).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hα_fd : HasFDerivWithinAt (α ∘ c.symm) (fderivWithin ℝ (α ∘ c.symm) SE (c p)) SE (c p) :=
      ((contMDiffWithinAt_iff_contDiffWithinAt.mp
        ((hα_sm (c.symm (c p))).comp_contMDiffWithinAt (c p) hcs_m)).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hα_cp : (α ∘ c.symm) (c p) = α p := by change α (c.symm (c p)) = α p; rw [c.left_inv hp]
    have hr0_cp : (r₀ ∘ c.symm) (c p) = r₀ p := by change r₀ (c.symm (c p)) = r₀ p; rw [c.left_inv hp]
    have hinv_fd : HasFDerivWithinAt (fun z : E => ((α ∘ c.symm) z)⁻¹)
        ((-((α p) ^ 2)⁻¹) • fderivWithin ℝ (α ∘ c.symm) SE (c p)) SE (c p) := by
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-((α p) ^ 2)⁻¹) ((α ∘ c.symm) (c p)) := by
        rw [hα_cp]; exact hasDerivAt_inv (ne_of_gt (hα_pos p))
      exact h1.comp_hasFDerivWithinAt (c p) hα_fd
    have hprod := hr0_fd.fun_mul hinv_fd
    have heq_r : (r ∘ c.symm) = fun z : E => (r₀ ∘ c.symm) z * ((α ∘ c.symm) z)⁻¹ := by
      funext z; exact div_eq_mul_inv _ _
    have hcp_SE : c p ∈ SE := extChartAt_target_subset_range x₀ (c.map_source hp)
    rw [heq_r, hprod.fderivWithin (surfaceModel.uniqueDiffOn (c p) hcp_SE)]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hr0_cp, hα_cp]
    dsimp only [r]
    have hne : α p ≠ 0 := ne_of_gt (hα_pos p)
    field_simp [hne]
    ring
  -- Curves along `Φ · y` for `α`, `r₀`, and `r`
  obtain ⟨hα_cont, hα_deriv⟩ := hasDerivAt_comp_chart_push hW₀_open hW₀_sub hq₀_pos hΦ_maps hΦ_sm hDΦ_eq hα_sm hyW0
  obtain ⟨hr0_cont, hr0_deriv⟩ := hasDerivAt_comp_chart_push hW₀_open hW₀_sub hq₀_pos hΦ_maps hΦ_sm hDΦ_eq hr₀_sm hyW0
  obtain ⟨hr_cont, hr_deriv⟩ := hasDerivAt_comp_chart_push hW₀_open hW₀_sub hq₀_pos hΦ_maps hΦ_sm hDΦ_eq hr_sm hyW0
  -- MVT bounds on `[0, t_hi]` for `α (Φ t y)` and `r (Φ t y)`!
  have hα_band : ∀ t ∈ Set.Icc (0 : ℝ) t_hi,
      (31 / 32 : ℝ) * α y ≤ α (Φ t y) ∧ α (Φ t y) ≤ (33 / 32 : ℝ) * α y := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0, hΦ_zero]; constructor <;> linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hsub : Set.Icc 0 t ⊆ Set.Icc 0 q₀ := fun ξ hξ => ⟨hξ.1, by linarith [hξ.2, ht.2]⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => α (Φ s y))
        (fun s => fderivWithin ℝ (α ∘ c.symm) SE (c (Φ s y)) (v (s, c y)))
        ht_pos (hα_cont.mono hsub)
        (fun s hs => hα_deriv s ⟨hs.1, by linarith [hs.2, ht.2]⟩)
      have hdiff : α (Φ t y) - α y = t * fderivWithin ℝ (α ∘ c.symm) SE (c (Φ ξ y)) (v (ξ, c y)) := by
        rw [hΦ_zero, sub_zero] at hslope
        field_simp [ne_of_gt ht_pos] at hslope; linarith
      have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) q₀ := ⟨le_of_lt hξ.1, by linarith [hξ.2, ht.2]⟩
      have hd_le : |fderivWithin ℝ (α ∘ c.symm) SE (c (Φ ξ y)) (v (ξ, c y))| ≤ 5 * b_val * C_dρ :=
        (hbounds y hyW0 0 h0_mem ξ hξ_mem).2.1
      have hprod_le : t * (5 * b_val * C_dρ) ≤ (1 / 32 : ℝ) * α y := by
        have h1 : t * (5 * b_val * C_dρ) ≤ t_hi * (5 * b_val * C_dρ) :=
          mul_le_mul_of_nonneg_right ht.2 (by positivity)
        have h2 : 5 * b_val * C_dρ * (3 / 4 : ℝ) ≤ (1 / 32 : ℝ) * f₀_lo :=
          (div_le_iff₀ hf₀_pos).mp hb2
        have h3 : t_hi * (5 * b_val * C_dρ) = α y * (5 * b_val * C_dρ * (3 / 4 : ℝ) / f0) := by
          dsimp only [t_hi]; ring
        have h4 : 5 * b_val * C_dρ * (3 / 4 : ℝ) / f0 ≤ 1 / 32 := by
          rw [div_le_iff₀ hf0_pos']; nlinarith
        rw [h3] at h1
        have h5 : α y * (5 * b_val * C_dρ * (3 / 4 : ℝ) / f0) ≤ α y * (1 / 32) :=
          mul_le_mul_of_nonneg_left h4 (le_of_lt hαy_pos)
        linarith
      have habs : |α (Φ t y) - α y| ≤ (1 / 32 : ℝ) * α y := by
        rw [hdiff, abs_mul, abs_of_pos ht_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hd_le (le_of_lt ht_pos)) hprod_le
      rw [abs_le] at habs
      constructor <;> linarith
  have hr_upper : ∀ t ∈ Set.Icc (0 : ℝ) t_hi, r (Φ t y) ≤ 2 * (R_cut + 3) := by
    intro t ht
    have hr0_le : r₀ (Φ t y) ≤ r₀ y + (51 / 64 : ℝ) * α y := by
      by_cases ht0 : t = 0
      · rw [ht0, hΦ_zero]; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hsub : Set.Icc 0 t ⊆ Set.Icc 0 q₀ := fun ξ hξ => ⟨hξ.1, by linarith [hξ.2, ht.2]⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => r₀ (Φ s y))
          (fun s => fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ s y)) (v (s, c y)))
          ht_pos (hr0_cont.mono hsub)
          (fun s hs => hr0_deriv s ⟨hs.1, by linarith [hs.2, ht.2]⟩)
        have hdiff : r₀ (Φ t y) - r₀ y = t * fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ ξ y)) (v (ξ, c y)) := by
          rw [hΦ_zero, sub_zero] at hslope
          field_simp [ne_of_gt ht_pos] at hslope; linarith
        have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) q₀ := ⟨le_of_lt hξ.1, by linarith [hξ.2, ht.2]⟩
        have hdrv_le : fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ ξ y)) (v (ξ, c y)) ≤ (17 / 16 : ℝ) * f0 :=
          (hbounds y hyW0 0 h0_mem ξ hξ_mem).2.2.2.2.2.2.2.1
        have hmul : t * ((17 / 16 : ℝ) * f0) ≤ (51 / 64 : ℝ) * α y := by
          have h1 : t * ((17 / 16 : ℝ) * f0) ≤ t_hi * ((17 / 16 : ℝ) * f0) :=
            mul_le_mul_of_nonneg_right ht.2 (by positivity)
          have h2 : t_hi * ((17 / 16 : ℝ) * f0) = (51 / 64 : ℝ) * α y := by
            dsimp only [t_hi]; field_simp [ne_of_gt hf0_pos']; ring
          linarith
        nlinarith
    have hα_lo : (31 / 32 : ℝ) * α y ≤ α (Φ t y) := (hα_band t ht).1
    dsimp only [r]
    rw [div_le_iff₀ (hα_pos (Φ t y))]
    have hr0y_le : r₀ y ≤ (R_cut + 2) * α y := (div_le_iff₀ hαy_pos).mp hy_le
    nlinarith
  -- Now prove the `[7/8, 9/8]` bounds on all 3 `L_r` evaluations!
  have hLr_bounds : ∀ q ∈ Set.Icc (0 : ℝ) t_hi, ∀ t ∈ Set.Icc (0 : ℝ) t_hi,
      (7 / 8 : ℝ) * (α y)⁻¹ * f0 ≤ fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
      fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0 ∧
      (7 / 8 : ℝ) * (α y)⁻¹ * f0 ≤ fderivWithin ℝ (r ∘ c.symm) SE (c y) (u (q, c y)) ∧
      fderivWithin ℝ (r ∘ c.symm) SE (c y) (u (q, c y)) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0 ∧
      (7 / 8 : ℝ) * (α y)⁻¹ * f0 ≤ fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
      fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0 := by
    intro q hq t ht
    have hq_q0 : q ∈ Set.Icc (0 : ℝ) q₀ := ⟨hq.1, by linarith [hq.2]⟩
    have ht_q0 : t ∈ Set.Icc (0 : ℝ) q₀ := ⟨ht.1, by linarith [ht.2]⟩
    have hb := hbounds y hyW0 q hq_q0 t ht_q0
    have hΦty_c : Φ t y ∈ c.source := hΦ_maps t ⟨ht.1, by linarith [ht.2, hq₀_pos]⟩ y hyW0
    have hy_c : y ∈ c.source := hW₀_sub hyW0
    have hα_b := hα_band t ht
    have hr_b := hr_upper t ht
    have hr_nn_ty : 0 ≤ r (Φ t y) := div_nonneg (hr₀_nonneg _) (le_of_lt (hα_pos _))
    have hr_nn_y : 0 ≤ r y := div_nonneg (hr₀_nonneg _) (le_of_lt hαy_pos)
    have hpert : ∀ (p : M) (w : E),
        0 ≤ r p → r p ≤ 2 * (R_cut + 3) →
        |fderivWithin ℝ (α ∘ c.symm) SE (c p) w| ≤ 5 * b_val * C_dρ →
        |r p * fderivWithin ℝ (α ∘ c.symm) SE (c p) w| ≤ (1 / 64 : ℝ) * f0 := by
      intro p w hp_nn hp_le hw_le
      rw [abs_mul, abs_of_nonneg hp_nn]
      calc r p * |fderivWithin ℝ (α ∘ c.symm) SE (c p) w|
          ≤ 2 * (R_cut + 3) * (5 * b_val * C_dρ) :=
            mul_le_mul hp_le hw_le (abs_nonneg _) (by linarith)
        _ ≤ (1 / 64 : ℝ) * f₀_lo := hb3
        _ ≤ (1 / 64 : ℝ) * f0 := by linarith
    have hscale_band : ∀ (val a_val : ℝ),
        (59 / 64 : ℝ) * f0 ≤ val → val ≤ (69 / 64 : ℝ) * f0 →
        (31 / 32 : ℝ) * α y ≤ a_val → a_val ≤ (33 / 32 : ℝ) * α y →
        (7 / 8 : ℝ) * (α y)⁻¹ * f0 ≤ a_val⁻¹ * val ∧ a_val⁻¹ * val ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0 := by
      intro val a_val hvl hvh hal hah
      have ha_pos : 0 < a_val := by linarith
      constructor
      · rw [show (7 / 8 : ℝ) * (α y)⁻¹ * f0 = ((7 / 8 : ℝ) * f0) / α y by ring,
            show a_val⁻¹ * val = val / a_val by ring,
            div_le_div_iff₀ hαy_pos ha_pos]
        nlinarith
      · rw [show (9 / 8 : ℝ) * (α y)⁻¹ * f0 = ((9 / 8 : ℝ) * f0) / α y by ring,
            show a_val⁻¹ * val = val / a_val by ring,
            div_le_div_iff₀ ha_pos hαy_pos]
        nlinarith
    have h1 := hscale_band
      (fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) -
        r (Φ t y) * fderivWithin ℝ (α ∘ c.symm) SE (c (Φ t y)) (v (t, c y)))
      (α (Φ t y))
      (by have := abs_le.mp (hpert (Φ t y) (v (t, c y)) hr_nn_ty hr_b hb.2.1); linarith [hb.2.2.2.2.2.2.1])
      (by have := abs_le.mp (hpert (Φ t y) (v (t, c y)) hr_nn_ty hr_b hb.2.1); linarith [hb.2.2.2.2.2.2.2.1])
      hα_b.1 hα_b.2
    have h2 := hscale_band
      (fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) -
        r y * fderivWithin ℝ (α ∘ c.symm) SE (c y) (u (q, c y)))
      (α y)
      (by have := abs_le.mp (hpert y (u (q, c y)) hr_nn_y (by linarith) hb.2.2.1); linarith [hb.2.2.2.2.2.2.2.2.1])
      (by have := abs_le.mp (hpert y (u (q, c y)) hr_nn_y (by linarith) hb.2.2.1); linarith [hb.2.2.2.2.2.2.2.2.2.1])
      (by linarith) (by linarith)
    have h3 := hscale_band
      (fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) -
        r (Φ t y) * fderivWithin ℝ (α ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))))
      (α (Φ t y))
      (by have := abs_le.mp (hpert (Φ t y) (A (t, c y) (u (q, c y))) hr_nn_ty hr_b hb.2.2.2.1); linarith [hb.2.2.2.2.2.2.2.2.2.2.1])
      (by have := abs_le.mp (hpert (Φ t y) (A (t, c y) (u (q, c y))) hr_nn_ty hr_b hb.2.2.2.1); linarith [hb.2.2.2.2.2.2.2.2.2.2.2])
      hα_b.1 hα_b.2
    rw [hLr_eq (Φ t y) hΦty_c (v (t, c y)), hLr_eq y hy_c (u (q, c y)),
      hLr_eq (Φ t y) hΦty_c (A (t, c y) (u (q, c y)))]
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  -- Deduce `dr r y ≠ 0` from `fderivWithin (r ∘ c.symm) SE (c y) (v (0, c y)) > 0`
  have hdr_ne : dr r y ≠ 0 := by
    intro h0
    have hpos_v0 : 0 < fderivWithin ℝ (r ∘ c.symm) SE (c y) (v (0, c y)) := by
      have h1 := (hLr_bounds 0 ⟨le_rfl, le_of_lt ht_hi_pos⟩ 0 ⟨le_rfl, le_of_lt ht_hi_pos⟩).1
      rw [hΦ_zero] at h1
      have hpos_rhs : 0 < (7 / 8 : ℝ) * (α y)⁻¹ * f0 := by positivity
      linarith
    have hy_src : y ∈ c.source := hW₀_sub hyW0
    have hmf_zero : mfderiv surfaceModel 𝓘(ℝ, ℝ) r y = 0 := by
      apply ContinuousLinearMap.ext; intro w
      have hw : dr r y w = 0 := by rw [h0]; rfl
      change (trivializationAt ℝ (TangentSpace lineModel) (r y)).continuousLinearMapAt ℝ (r y)
        (mfderiv surfaceModel 𝓘(ℝ, ℝ) r y w) = 0 at hw
      have hsym := congr_arg ((trivializationAt ℝ (TangentSpace lineModel) (r y)).symmL ℝ (r y)) hw
      rw [(trivializationAt ℝ (TangentSpace lineModel) (r y)).symmL_continuousLinearMapAt
        (mem_baseSet_trivializationAt ℝ (TangentSpace lineModel) (r y)), map_zero] at hsym
      exact hsym
    have hcs_md : MDifferentiableWithinAt 𝓘(ℝ, E) surfaceModel c.symm SE (c y) :=
      ((contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c y) (c.map_source hy_src)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hy_src)).mdifferentiableWithinAt (by simp)
    have hr_md : MDifferentiableAt surfaceModel 𝓘(ℝ, ℝ) r (c.symm (c y)) := by
      rw [c.left_inv hy_src]; exact hr_sm.mdifferentiable (by simp) y
    have huniq : UniqueMDiffWithinAt 𝓘(ℝ, E) SE (c y) :=
      (surfaceModel.uniqueDiffOn (c y) (extChartAt_target_subset_range x₀ (c.map_source hy_src))).uniqueMDiffWithinAt
    have hcomp := mfderiv_comp_mfderivWithin (c y) hr_md hcs_md huniq
    have hmf_zero' : mfderiv surfaceModel 𝓘(ℝ, ℝ) r (c.symm (c y)) = 0 := by
      rw [c.left_inv hy_src]; exact hmf_zero
    rw [hmf_zero', ContinuousLinearMap.zero_comp] at hcomp
    have hfd_zero : fderivWithin ℝ (r ∘ c.symm) SE (c y) = 0 := by
      have h1 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (r ∘ c.symm) SE (c y) =
          fderivWithin ℝ (r ∘ c.symm) SE (c y) := mfderivWithin_eq_fderivWithin
      rw [← h1]; exact hcomp
    rw [hfd_zero] at hpos_v0
    simp at hpos_v0
  -- Strict monotonicity & IVT for `g t := r (Φ t y) - r y` on `[0, t_hi]`!
  let g : ℝ → ℝ := fun t => r (Φ t y) - r y
  have hg_cont : ContinuousOn g (Set.Icc 0 t_hi) :=
    (hr_cont.mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)).sub continuousOn_const
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) t_hi,
      HasDerivAt g (fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (v (t, c y))) t := fun t ht =>
    (hr_deriv t ⟨ht.1, by linarith [ht.2]⟩).sub_const (r y)
  have hg_slope_lo : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) t_hi → b ∈ Set.Icc (0 : ℝ) t_hi → a < b →
      ((7 / 8 : ℝ) * (α y)⁻¹ * f0) * (b - a) ≤ g b - g a := by
    intro a b ha hb hab
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t => fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (v (t, c y)))
      hab (hg_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
      (fun t ht => hg_deriv t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩)
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) t_hi := ⟨le_trans ha.1 (le_of_lt hξ.1), le_trans (le_of_lt hξ.2) hb.2⟩
    have hlo := (hLr_bounds 0 ⟨le_rfl, le_of_lt ht_hi_pos⟩ ξ hξ_mem).1
    have hdiff : g b - g a = (b - a) * fderivWithin ℝ (r ∘ c.symm) SE (c (Φ ξ y)) (v (ξ, c y)) := by
      have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
      field_simp [hne] at hslope; linarith
    rw [hdiff]
    nlinarith [sub_pos.mpr hab]
  have hg_strict : StrictMonoOn g (Set.Icc 0 t_hi) := fun a ha b hb hab => by
    have h1 := hg_slope_lo a b ha hb hab
    have hpos : 0 < ((7 / 8 : ℝ) * (α y)⁻¹ * f0) * (b - a) :=
      mul_pos (by positivity) (sub_pos.mpr hab)
    linarith
  have hg0 : g 0 = 0 := by simp [g, hΦ_zero]
  have hg_hi : (21 / 32 : ℝ) ≤ g t_hi := by
    have h1 := hg_slope_lo 0 t_hi ⟨le_rfl, le_of_lt ht_hi_pos⟩ ⟨le_of_lt ht_hi_pos, le_rfl⟩ ht_hi_pos
    rw [hg0, sub_zero, sub_zero] at h1
    have h2 : ((7 / 8 : ℝ) * (α y)⁻¹ * f0) * t_hi = 21 / 32 := by
      dsimp only [t_hi]; field_simp [ne_of_gt hαy_pos, ne_of_gt hf0_pos']; ring
    linarith
  refine ⟨hf0_pos', ht_hi_pos, ht_hi_le, hdr_ne, hLr_bounds, fun s hs => ?_⟩
  have hs_mem : s ∈ Set.Icc (g 0) (g t_hi) := ⟨by rw [hg0]; linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨t₀, ht₀_Icc, ht₀_eq⟩ := intermediate_value_Icc (le_of_lt ht_hi_pos) hg_cont hs_mem
  have ht₀_pos : 0 < t₀ := by
    by_contra hle; push Not at hle
    have h0 : t₀ = 0 := le_antisymm hle ht₀_Icc.1
    rw [h0, hg0] at ht₀_eq; linarith [hs.1]
  have ht₀_lt_hi : t₀ < t_hi := by
    by_contra hge; push Not at hge
    have h1 : t₀ = t_hi := le_antisymm ht₀_Icc.2 hge
    rw [h1] at ht₀_eq; linarith [hs.2]
  -- Canonical `sInf` equals `t₀`!
  have hτ_eq : τ y s = t₀ := by
    let Tset : Set ℝ := { t : ℝ | 0 ≤ t ∧ s ≤ r (Φ t y) - r y }
    have ht₀_T : t₀ ∈ Tset := ⟨le_of_lt ht₀_pos, le_of_eq ht₀_eq.symm⟩
    have hlb : ∀ t ∈ Tset, t₀ ≤ t := by
      intro t ht
      by_contra hlt; push Not at hlt
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) t_hi := ⟨ht.1, le_of_lt (lt_trans hlt ht₀_lt_hi)⟩
      have hgt := hg_strict ht_Icc ht₀_Icc hlt
      change r (Φ t y) - r y < r (Φ t₀ y) - r y at hgt
      rw [show r (Φ t₀ y) - r y = s from ht₀_eq] at hgt
      linarith [ht.2]
    exact le_antisymm (csInf_le ⟨t₀, hlb⟩ ht₀_T) (le_csInf ⟨t₀, ht₀_T⟩ hlb)
  have ht₀_ub : t₀ < (4 / 7 : ℝ) * α y / f0 := by
    have h1 := hg_slope_lo 0 t₀ ⟨le_rfl, le_of_lt ht_hi_pos⟩ ht₀_Icc ht₀_pos
    rw [hg0, sub_zero, sub_zero, ht₀_eq] at h1
    have hlt_half : s < 1 / 2 := by linarith [hs.2]
    have h2 : ((7 / 8 : ℝ) * (α y)⁻¹ * f0) * t₀ < 1 / 2 := lt_of_le_of_lt h1 hlt_half
    rw [lt_div_iff₀ hf0_pos']
    have h3 : (7 / 8 : ℝ) * f0 * t₀ < (1 / 2 : ℝ) * α y := by
      have hmul := mul_lt_mul_of_pos_left h2 hαy_pos
      have hsimp : α y * ((7 / 8 : ℝ) * (α y)⁻¹ * f0 * t₀) = (7 / 8 : ℝ) * f0 * t₀ := by
        field_simp [ne_of_gt hαy_pos]
      linarith
    linarith
  change 0 < τ y s ∧ τ y s < (4 / 7 : ℝ) * α y / f0 ∧ r (Φ (τ y s) y) - r y = s
  rw [hτ_eq]
  exact ⟨ht₀_pos, ht₀_ub, ht₀_eq⟩

set_option maxHeartbeats 800000 in
/-- Smoothness and immersion of `F_core (y, s) := Φ (χ₀ (r y) * τ y s) y` at `(x, s₀)`
whenever `r x < R_cut + 1` and `s₀ ∈ (1/16, 7/16)`, via `contDiffOn_implicit1D` in chart `x₀`. -/
lemma local_tau_and_immersion_at_point {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    {r₀ α : M → ℝ}
    (hr₀_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r₀)
    (hr₀_nonneg : ∀ x, 0 ≤ r₀ x)
    (hα_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ α)
    (hα_pos : ∀ x, 0 < α x)
    (hr_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ (fun x => r₀ x / α x))
    {Φ : ℝ → M → M} (hΦ_zero : ∀ x, Φ 0 x = x)
    {R_cut : ℝ} (hR_cut : 1 < R_cut)
    {χ₀ : ℝ → ℝ} (hχ₀_sm : ContDiff ℝ ∞ χ₀)
    (hχ₀_bounds : ∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1)
    (hχ₀_deriv : ∀ t, |deriv χ₀ t| ≤ 1 / 4)
    {x₀ : M} {W₀ : Set M} (hW₀_open : IsOpen W₀) (hW₀_sub : W₀ ⊆ (extChartAt surfaceModel x₀).source)
    {q₀ f₀_lo C_dρ b_val : ℝ} (hq₀_pos : 0 < q₀) (hf₀_pos : 0 < f₀_lo) (hC_pos : 0 < C_dρ) (hb_pos : 0 < b_val)
    (hb1 : b_val ≤ q₀ * f₀_lo)
    (hb2 : 5 * b_val * C_dρ * (3 / 4 : ℝ) / f₀_lo ≤ 1 / 32)
    (hb3 : 2 * (R_cut + 3) * (5 * b_val * C_dρ) ≤ (1 / 64 : ℝ) * f₀_lo)
    {DΦ : ℝ × E → ((ℝ × E) →L[ℝ] E)}
    (hΦ_maps : ∀ t ∈ Set.Ico (0 : ℝ) (2 * q₀), ∀ y ∈ W₀, Φ t y ∈ (extChartAt surfaceModel x₀).source)
    (hΦ_sm : ContDiffOn ℝ ∞ (fun a : ℝ × E => extChartAt surfaceModel x₀ (Φ a.1 ((extChartAt surfaceModel x₀).symm a.2)))
      (Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (extChartAt surfaceModel x₀ '' W₀)))
    (hDΦ_eq : ∀ s ∈ Set.Icc (0 : ℝ) q₀, ∀ y ∈ W₀,
      DΦ (s, extChartAt surfaceModel x₀ y) =
        fderivWithin ℝ (fun a : ℝ × E => extChartAt surfaceModel x₀ (Φ a.1 ((extChartAt surfaceModel x₀).symm a.2)))
          (Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (extChartAt surfaceModel x₀ '' W₀)) (s, extChartAt surfaceModel x₀ y))
    (hbounds : ∀ y ∈ W₀, ∀ q ∈ Set.Icc (0 : ℝ) q₀, ∀ t ∈ Set.Icc (0 : ℝ) q₀,
      let c := extChartAt surfaceModel x₀
      let SE : Set E := Set.range surfaceModel
      let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
      let v : ℝ × E → E := fun a => DΦ a (1, 0)
      let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
      α (Φ t y) ≤ b_val ∧
      |fderivWithin ℝ (α ∘ c.symm) SE (c (Φ t y)) (v (t, c y))| ≤ 5 * b_val * C_dρ ∧
      |fderivWithin ℝ (α ∘ c.symm) SE (c y) (u (q, c y))| ≤ 5 * b_val * C_dρ ∧
      |fderivWithin ℝ (α ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y)))| ≤ 5 * b_val * C_dρ ∧
      det2 (A (q, c y)) ≠ 0 ∧
      f₀_lo ≤ fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
      (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
      fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤
        (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
      (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ∧
      fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (u (q, c y)) ≤
        (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ∧
      (15 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)) ≤
        fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
      fderivWithin ℝ (r₀ ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤
        (17 / 16 : ℝ) * fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y)))
    {x : M} (hxW0 : x ∈ W₀) (hx_lt : r₀ x / α x < R_cut + 1)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (1 / 16 : ℝ) (7 / 16 : ℝ)) :
    let r : M → ℝ := fun z => r₀ z / α z
    let τ : M → ℝ → ℝ := fun z s => sInf { t : ℝ | 0 ≤ t ∧ s ≤ r (Φ t z) - r z }
    let F_core : M × ℝ → M := fun p => Φ (χ₀ (r p.1) * τ p.1 p.2) p.1
    r (Φ (τ x s₀) x) = r x + s₀ ∧
    ContMDiffAt productModel surfaceModel ∞ F_core (x, s₀) ∧
    Function.Injective (mfderiv surfaceModel surfaceModel (fun y => F_core (y, s₀)) x) := by
  let c := extChartAt surfaceModel x₀
  let SE : Set E := Set.range surfaceModel
  let r : M → ℝ := fun z => r₀ z / α z
  let Φ_loc : ℝ × E → E := fun a => c (Φ a.1 (c.symm a.2))
  let S_dom : Set (ℝ × E) := Set.Ico (0 : ℝ) (2 * q₀) ×ˢ (c '' W₀)
  let A : ℝ × E → (E →L[ℝ] E) := fun a => (DΦ a).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let v : ℝ × E → E := fun a => DΦ a (1, 0)
  let u : ℝ × E → E := fun a => inv2Apply (A a) (v a)
  let τ : M → ℝ → ℝ := fun z s => sInf { t : ℝ | 0 ≤ t ∧ s ≤ r (Φ t z) - r z }
  let F_core : M × ℝ → M := fun p => Φ (χ₀ (r p.1) * τ p.1 p.2) p.1
  let f0_fn : M → ℝ := fun y => fderivWithin ℝ (r₀ ∘ c.symm) SE (c y) (v (0, c y))
  have hchart_all : ∀ y ∈ W₀, r y ≤ R_cut + 2 →
      0 < f0_fn y ∧ 0 < (3 / 4 : ℝ) * α y / f0_fn y ∧ (3 / 4 : ℝ) * α y / f0_fn y ≤ (3 / 4 : ℝ) * q₀ ∧
      dr r y ≠ 0 ∧
      (∀ q ∈ Set.Icc (0 : ℝ) ((3 / 4 : ℝ) * α y / f0_fn y),
        ∀ t ∈ Set.Icc (0 : ℝ) ((3 / 4 : ℝ) * α y / f0_fn y),
        (7 / 8 : ℝ) * (α y)⁻¹ * f0_fn y ≤ fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ∧
        fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (v (t, c y)) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0_fn y ∧
        (7 / 8 : ℝ) * (α y)⁻¹ * f0_fn y ≤ fderivWithin ℝ (r ∘ c.symm) SE (c y) (u (q, c y)) ∧
        fderivWithin ℝ (r ∘ c.symm) SE (c y) (u (q, c y)) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0_fn y ∧
        (7 / 8 : ℝ) * (α y)⁻¹ * f0_fn y ≤ fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ∧
        fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (A (t, c y) (u (q, c y))) ≤ (9 / 8 : ℝ) * (α y)⁻¹ * f0_fn y) ∧
      ∀ s ∈ Set.Ioo (1 / 16 : ℝ) (7 / 16 : ℝ),
        0 < τ y s ∧ τ y s < (4 / 7 : ℝ) * α y / f0_fn y ∧ r (Φ (τ y s) y) - r y = s :=
    fun y hyW0 hyle => chart_push_r_bounds hr₀_sm hr₀_nonneg hα_sm hα_pos hr_sm hΦ_zero hR_cut
      hW₀_open hW₀_sub hq₀_pos hf₀_pos hC_pos hb_pos hb1 hb2 hb3 hΦ_maps hΦ_sm hDΦ_eq hbounds hyW0 hyle
  obtain ⟨hf0x_pos, hthix_pos, hthix_le, _, hLrx_b, hτx_b⟩ :=
    hchart_all x hxW0 (by change r₀ x / α x ≤ R_cut + 2; linarith)
  -- Pick `t_max := (5 / 6) * t_hi x` and shrink `W_x ⊆ W₀` around `x` by continuity of `y ↦ α y / f0_fn y` and `r`!
  let t_max : ℝ := (5 / 6 : ℝ) * ((3 / 4 : ℝ) * α x / f0_fn x)
  have ht_max_pos : 0 < t_max := by positivity
  have ht_max_lt_q0 : t_max < q₀ := by dsimp only [t_max]; linarith
  have hf0_cont : ContinuousOn f0_fn W₀ := by
    have hW0_uniq := (uniqueDiffOn_extChart_image x₀ hW₀_open hW₀_sub).1
    have hS_uniq : UniqueDiffOn ℝ S_dom := (uniqueDiffOn_Ico (0 : ℝ) (2 * q₀)).prod hW0_uniq
    have hDΦ_cont : ContinuousOn (fderivWithin ℝ Φ_loc S_dom) S_dom :=
      (hΦ_sm.fderivWithin hS_uniq (m := ∞) (by simp)).continuousOn
    have hv0_cont : ContinuousOn (fun y : M => v (0, c y)) W₀ := by
      have h1 : ContinuousOn (fun y : M => fderivWithin ℝ Φ_loc S_dom (0, c y) (1, 0)) W₀ := by
        have hc_cont : ContinuousOn (fun y : M => ((0 : ℝ), c y)) W₀ :=
          continuousOn_const.prodMk ((continuousOn_extChartAt x₀).mono hW₀_sub)
        have hcomp := hDΦ_cont.comp hc_cont (fun y hy => ⟨⟨le_rfl, by linarith⟩, ⟨y, hy, rfl⟩⟩)
        exact hcomp.clm_apply continuousOn_const
      refine h1.congr fun y hy => ?_
      dsimp only [v]
      rw [hDΦ_eq 0 ⟨le_rfl, le_of_lt hq₀_pos⟩ y hy]
    have hdr0_cont : ContinuousOn (fun y : M => fderivWithin ℝ (r₀ ∘ c.symm) SE (c y)) W₀ :=
      (continuousOn_fderivWithin_extChart_comp x₀ hW₀_open hW₀_sub r₀ hr₀_sm).comp
        ((continuousOn_extChartAt x₀).mono hW₀_sub) (fun y hy => ⟨y, hy, rfl⟩)
    exact hdr0_cont.clm_apply hv0_cont
  have hratio_cont : ContinuousAt (fun y : M => α y / f0_fn y) x :=
    (hα_sm.continuous.continuousAt).div
      ((hf0_cont x hxW0).continuousAt (hW₀_open.mem_nhds hxW0)) (ne_of_gt hf0x_pos)
  have hev_r : ∀ᶠ y in 𝓝 x, r y < R_cut + 2 :=
    hr_sm.continuous.continuousAt.eventually (Iio_mem_nhds (by linarith : r x < R_cut + 2))
  have hev_lo : ∀ᶠ y in 𝓝 x, (4 / 7 : ℝ) * (α y / f0_fn y) < t_max :=
    (continuousAt_const.mul hratio_cont).eventually (Iio_mem_nhds (by
      change (4 / 7 : ℝ) * (α x / f0_fn x) < (5 / 6 : ℝ) * ((3 / 4 : ℝ) * α x / f0_fn x)
      rw [mul_div_assoc]
      have hpos : 0 < α x / f0_fn x := div_pos (hα_pos x) hf0x_pos; nlinarith))
  have hev_hi : ∀ᶠ y in 𝓝 x, t_max < (3 / 4 : ℝ) * (α y / f0_fn y) :=
    (continuousAt_const.mul hratio_cont).eventually (Ioi_mem_nhds (by
      change (5 / 6 : ℝ) * ((3 / 4 : ℝ) * α x / f0_fn x) < (3 / 4 : ℝ) * (α x / f0_fn x)
      rw [mul_div_assoc]
      have hpos : 0 < α x / f0_fn x := div_pos (hα_pos x) hf0x_pos; nlinarith))
  have hev_all : ∀ᶠ y in 𝓝 x, y ∈ W₀ ∧ r y < R_cut + 2 ∧
      (4 / 7 : ℝ) * (α y / f0_fn y) < t_max ∧ t_max < (3 / 4 : ℝ) * (α y / f0_fn y) := by
    filter_upwards [hW₀_open.mem_nhds hxW0, hev_r, hev_lo, hev_hi] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_iff, mem_nhds_iff] at hev_all
  obtain ⟨W_x, hWx_sub_all, hWx_open, hxWx⟩ := hev_all
  have hWx_sub_W0 : W_x ⊆ W₀ := fun y hy => (hWx_sub_all hy).1
  have hWx_sub_c : W_x ⊆ c.source := hWx_sub_W0.trans hW₀_sub
  -- Set up `contDiffOn_implicit1D` on `U := (c '' W_x) ×ˢ Ioo (1/16) (7/16)` with `a = 0`, `b = t_max`!
  let U : Set (E × ℝ) := (c '' W_x) ×ˢ Set.Ioo (1 / 16 : ℝ) (7 / 16 : ℝ)
  let W_dom : Set (ℝ × (E × ℝ)) := Set.Ioo (0 : ℝ) t_max ×ˢ U
  obtain ⟨hWx_uniq, hWx_nhd⟩ := uniqueDiffOn_extChart_image x₀ hWx_open hWx_sub_c
  have hU_uniq : UniqueDiffOn ℝ U := hWx_uniq.prod isOpen_Ioo.uniqueDiffOn
  let G : ℝ × (E × ℝ) → ℝ := fun p => r (c.symm (Φ_loc (p.1, p.2.1))) - r (c.symm p.2.1) - p.2.2
  let τ_loc : E × ℝ → ℝ := fun p => τ (c.symm p.1) p.2
  -- Show `ContDiffOn ℝ ∞ G W_dom`
  have hG_sm : ContDiffOn ℝ ∞ G W_dom := by
    have hΦ_p : ContDiffOn ℝ ∞ (fun p : ℝ × (E × ℝ) => Φ_loc (p.1, p.2.1)) W_dom := by
      have harg : ContDiffOn ℝ ∞ (fun p : ℝ × (E × ℝ) => (p.1, p.2.1)) W_dom :=
        contDiffOn_fst.prodMk (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))
      exact hΦ_sm.comp harg fun p hp =>
        ⟨⟨le_of_lt hp.1.1, by linarith [hp.1.2, ht_max_lt_q0]⟩,
         Set.image_mono hWx_sub_W0 hp.2.1⟩
    have hr_cs_sm : ∀ p ∈ W_dom, ContDiffWithinAt ℝ ∞ (r ∘ c.symm) SE (Φ_loc (p.1, p.2.1)) := by
      intro p hp
      obtain ⟨y, hyWx, hyz⟩ := hp.2.1
      have hsc : Φ p.1 y ∈ c.source :=
        hΦ_maps p.1 ⟨le_of_lt hp.1.1, by linarith [hp.1.2, ht_max_lt_q0]⟩ y (hWx_sub_W0 hyWx)
      have hΦ_eq : Φ_loc (p.1, p.2.1) = c (Φ p.1 y) := by
        rw [← hyz]; change c (Φ p.1 (c.symm (c y))) = c (Φ p.1 y); rw [c.left_inv (hWx_sub_c hyWx)]
      rw [hΦ_eq]
      have hcs_m : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm SE (c (Φ p.1 y)) :=
        (contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c (Φ p.1 y)) (c.map_source hsc)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hsc)
      exact contMDiffWithinAt_iff_contDiffWithinAt.mp
        ((hr_sm (c.symm (c (Φ p.1 y)))).comp_contMDiffWithinAt (c (Φ p.1 y)) hcs_m)
    have hterm1 : ContDiffOn ℝ ∞ (fun p : ℝ × (E × ℝ) => r (c.symm (Φ_loc (p.1, p.2.1)))) W_dom := by
      intro p hp
      have hmaps : MapsTo (fun q : ℝ × (E × ℝ) => Φ_loc (q.1, q.2.1)) W_dom SE := by
        intro q hq
        obtain ⟨y, hyWx, hyz⟩ := hq.2.1
        have hsc : Φ q.1 y ∈ c.source :=
          hΦ_maps q.1 ⟨le_of_lt hq.1.1, by linarith [hq.1.2, ht_max_lt_q0]⟩ y (hWx_sub_W0 hyWx)
        change Φ_loc (q.1, q.2.1) ∈ SE
        rw [← hyz]; change c (Φ q.1 (c.symm (c y))) ∈ SE
        rw [c.left_inv (hWx_sub_c hyWx)]
        exact extChartAt_target_subset_range x₀ (c.map_source hsc)
      exact (hr_cs_sm p hp).comp p (hΦ_p p hp) hmaps
    have hterm2 : ContDiffOn ℝ ∞ (fun p : ℝ × (E × ℝ) => r (c.symm p.2.1)) W_dom := by
      intro p hp
      obtain ⟨y, hyWx, hyz⟩ := hp.2.1
      have hcs_m : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm SE (c y) :=
        (contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c y) (c.map_source (hWx_sub_c hyWx))).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) (hWx_sub_c hyWx))
      have hrc : ContDiffWithinAt ℝ ∞ (r ∘ c.symm) SE p.2.1 := by
        rw [← hyz]
        exact contMDiffWithinAt_iff_contDiffWithinAt.mp
          ((hr_sm (c.symm (c y))).comp_contMDiffWithinAt (c y) hcs_m)
      have hproj : ContDiffWithinAt ℝ ∞ (fun q : ℝ × (E × ℝ) => q.2.1) W_dom p :=
        (contDiff_fst.comp contDiff_snd).contDiffWithinAt
      exact hrc.comp p hproj fun q hq => by
        obtain ⟨u', hu', huz⟩ := hq.2.1
        change q.2.1 ∈ SE
        rw [← huz]
        exact extChartAt_target_subset_range x₀ (c.map_source (hWx_sub_c hu'))
    have hterm3 : ContDiffOn ℝ ∞ (fun p : ℝ × (E × ℝ) => p.2.2) W_dom :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    exact (hterm1.sub hterm2).sub hterm3
  -- Compute `fderivWithin ℝ G W_dom (t, (c y, s))` explicitly for any `y ∈ W_x`, `t ∈ (0, t_max)`, `s ∈ (1/16, 7/16)`!
  have hG_fderiv : ∀ y ∈ W_x, ∀ s ∈ Set.Ioo (1 / 16 : ℝ) (7 / 16 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) t_max,
      ∀ (dt : ℝ) (dz : E) (ds : ℝ),
        fderivWithin ℝ G W_dom (t, (c y, s)) (dt, (dz, ds)) =
          fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (dt • v (t, c y) + A (t, c y) dz) -
          fderivWithin ℝ (r ∘ c.symm) SE (c y) dz - ds := by
    intro y hyWx s hs t ht dt dz ds
    have hyW0 : y ∈ W₀ := hWx_sub_W0 hyWx
    have hy_c : y ∈ c.source := hWx_sub_c hyWx
    have hΦty_c : Φ t y ∈ c.source :=
      hΦ_maps t ⟨le_of_lt ht.1, by linarith [ht.2, ht_max_lt_q0]⟩ y hyW0
    have hΦ_eq : Φ_loc (t, c y) = c (Φ t y) := by
      change c (Φ t (c.symm (c y))) = c (Φ t y); rw [c.left_inv hy_c]
    have hΦ_fd : HasFDerivWithinAt Φ_loc (DΦ (t, c y)) S_dom (t, c y) := by
      rw [hDΦ_eq t ⟨le_of_lt ht.1, le_of_lt (lt_trans ht.2 ht_max_lt_q0)⟩ y hyW0]
      exact ((hΦ_sm (t, c y) ⟨⟨le_of_lt ht.1, by linarith [ht.2, ht_max_lt_q0, hq₀_pos]⟩, ⟨y, hyW0, rfl⟩⟩).differentiableWithinAt
        (by simp)).hasFDerivWithinAt
    let proj1 : (ℝ × (E × ℝ)) →L[ℝ] (ℝ × E) :=
      (ContinuousLinearMap.fst ℝ ℝ (E × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ)))
    have hΦ_comp_fd : HasFDerivWithinAt (fun p : ℝ × (E × ℝ) => Φ_loc (p.1, p.2.1))
        ((DΦ (t, c y)).comp proj1) W_dom (t, (c y, s)) :=
      HasFDerivWithinAt.comp (f := (proj1 : ℝ × (E × ℝ) → ℝ × E)) (t, (c y, s)) hΦ_fd
        (proj1.hasFDerivAt.hasFDerivWithinAt (s := W_dom))
        (fun p hp => ⟨⟨le_of_lt hp.1.1, by change p.1 < 2 * q₀; linarith [hp.1.2, ht_max_lt_q0, hq₀_pos]⟩,
          Set.image_mono hWx_sub_W0 hp.2.1⟩)
    have hr_fd_at : ∀ z_pt ∈ c.source,
        HasFDerivWithinAt (r ∘ c.symm) (fderivWithin ℝ (r ∘ c.symm) SE (c z_pt)) SE (c z_pt) := by
      intro z_pt hz_c
      have hcs_m : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm SE (c z_pt) :=
        (contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c z_pt) (c.map_source hz_c)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hz_c)
      exact ((contMDiffWithinAt_iff_contDiffWithinAt.mp
        ((hr_sm (c.symm (c z_pt))).comp_contMDiffWithinAt (c z_pt) hcs_m)).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hr1_fd : HasFDerivWithinAt (r ∘ c.symm) (fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y))) SE
        (Φ_loc (t, c y)) := by rw [hΦ_eq]; exact hr_fd_at (Φ t y) hΦty_c
    have hmaps1 : MapsTo (fun p : ℝ × (E × ℝ) => Φ_loc (p.1, p.2.1)) W_dom SE := by
      intro p hp
      obtain ⟨u', hu', huz⟩ := hp.2.1
      change Φ_loc (p.1, p.2.1) ∈ SE
      rw [← huz]; change c (Φ p.1 (c.symm (c u'))) ∈ SE
      rw [c.left_inv (hWx_sub_c hu')]
      exact extChartAt_target_subset_range x₀ (c.map_source
        (hΦ_maps p.1 ⟨le_of_lt hp.1.1, by linarith [hp.1.2, ht_max_lt_q0, hq₀_pos]⟩ u' (hWx_sub_W0 hu')))
    have ht1 := HasFDerivWithinAt.comp (t, (c y, s)) hr1_fd hΦ_comp_fd hmaps1
    let proj2 : (ℝ × (E × ℝ)) →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))
    have ht2 := HasFDerivWithinAt.comp (f := (proj2 : ℝ × (E × ℝ) → E)) (t, (c y, s))
      (hr_fd_at y hy_c) (proj2.hasFDerivAt.hasFDerivWithinAt (s := W_dom))
      (fun p hp => by
        obtain ⟨u', hu', huz⟩ := hp.2.1
        change p.2.1 ∈ SE
        rw [← huz]
        exact extChartAt_target_subset_range x₀ (c.map_source (hWx_sub_c hu')))
    let proj3 : (ℝ × (E × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))
    have htot := (ht1.fun_sub ht2).fun_sub (proj3.hasFDerivAt.hasFDerivWithinAt (s := W_dom))
    have hW_uniq : UniqueDiffOn ℝ W_dom := isOpen_Ioo.uniqueDiffOn.prod hU_uniq
    have hpt_W : (t, (c y, s)) ∈ W_dom := ⟨ht, ⟨⟨y, hyWx, rfl⟩, hs⟩⟩
    have hG_eq_tot : G = fun i => ((r ∘ c.symm) ∘ fun p => Φ_loc (p.1, p.2.1)) i - ((r ∘ c.symm) ∘ proj2) i - proj3 i := rfl
    rw [hG_eq_tot, htot.fderivWithin (hW_uniq _ hpt_W)]
    change fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t y)) (DΦ (t, c y) (dt, dz)) -
        fderivWithin ℝ (r ∘ c.symm) SE (c y) dz - ds = _
    have hsplit : (dt, dz) = dt • ((1 : ℝ), (0 : E)) + ((0 : ℝ), dz) := by ext <;> simp
    rw [hsplit, map_add, map_smul]
    rfl
  -- Verify hypotheses of `contDiffOn_implicit1D`!
  have hτ_mem : ∀ p ∈ U, τ_loc p ∈ Set.Ioo (0 : ℝ) t_max := by
    rintro ⟨z, s⟩ ⟨⟨y, hyWx, rfl⟩, hs⟩
    have hy_all := hWx_sub_all hyWx
    have hτb := (hchart_all y hy_all.1 (le_of_lt hy_all.2.1)).2.2.2.2.2 s hs
    have hEq : τ_loc (c y, s) = τ y s := by dsimp only [τ_loc]; rw [c.left_inv (hWx_sub_c hyWx)]
    rw [hEq]
    refine ⟨hτb.1, lt_trans hτb.2.1 ?_⟩
    simpa [mul_div_assoc] using hy_all.2.2.1
  have hG_eq : ∀ p ∈ U, G (τ_loc p, p) = 0 := by
    rintro ⟨z, s⟩ ⟨⟨y, hyWx, rfl⟩, hs⟩
    have hy_all := hWx_sub_all hyWx
    have hτb := (hchart_all y hy_all.1 (le_of_lt hy_all.2.1)).2.2.2.2.2 s hs
    have hEq : τ_loc (c y, s) = τ y s := by dsimp only [τ_loc]; rw [c.left_inv (hWx_sub_c hyWx)]
    have hτ_lt_q0 : τ y s < q₀ := by
      have : τ y s < t_max := lt_trans hτb.2.1 (by simpa [mul_div_assoc] using hy_all.2.2.1)
      linarith
    have hΦ_src : Φ (τ y s) y ∈ c.source :=
      hΦ_maps (τ y s) ⟨le_of_lt hτb.1, by linarith⟩ y hy_all.1
    dsimp only [G, Φ_loc]
    rw [hEq, c.left_inv (hWx_sub_c hyWx), c.left_inv hΦ_src, hτb.2.2, sub_self]
  have hG_pos : ∀ p ∈ U, ∀ t ∈ Set.Ioo (0 : ℝ) t_max,
      0 < fderivWithin ℝ G W_dom (t, p) (1, 0) := by
    rintro ⟨z, s⟩ ⟨⟨y, hyWx, rfl⟩, hs⟩ t ht
    have hy_all := hWx_sub_all hyWx
    obtain ⟨hf0_p, hthi_p, _, _, hLry, _⟩ := hchart_all y hy_all.1 (le_of_lt hy_all.2.1)
    have ht_le_thi : t ≤ (3 / 4 : ℝ) * α y / f0_fn y := by
      have : t_max < (3 / 4 : ℝ) * α y / f0_fn y := by simpa [mul_div_assoc] using hy_all.2.2.2
      linarith [ht.2]
    have hval := hG_fderiv y hyWx s hs t ht 1 0 0
    simp only [one_smul, map_zero, add_zero, sub_zero] at hval
    change 0 < fderivWithin ℝ G W_dom (t, (c y, s)) (1, (0, 0))
    rw [hval]
    have hlo := (hLry 0 ⟨le_rfl, le_of_lt hthi_p⟩ t ⟨le_of_lt ht.1, ht_le_thi⟩).1
    have hpos_rhs : 0 < (7 / 8 : ℝ) * (α y)⁻¹ * f0_fn y := by
      have := hα_pos y; positivity
    linarith
  obtain ⟨hτ_sm, hτ_fd⟩ := contDiffOn_implicit1D hU_uniq hG_sm hτ_mem hG_eq hG_pos
  -- Part 1: `r (Φ (τ x s₀) x) = r x + s₀`
  have hτx_eq : r (Φ (τ x s₀) x) = r x + s₀ := by linarith [(hτx_b s₀ hs₀).2.2]
  -- Part 2: Smoothness of `F_core` at `(x, s₀)` via `c.symm ∘ Φ_loc ∘ (q_loc, id)`!
  let q_loc : E × ℝ → ℝ := fun p => χ₀ (r (c.symm p.1)) * τ_loc p
  have hq_loc_sm : ContDiffOn ℝ ∞ q_loc U := by
    have hr_u : ContDiffOn ℝ ∞ (fun p : E × ℝ => r (c.symm p.1)) U := by
      intro p hp
      obtain ⟨y, hyWx, hyz⟩ := hp.1
      have hcs_m : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm SE (c y) :=
        (contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c y) (c.map_source (hWx_sub_c hyWx))).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) (hWx_sub_c hyWx))
      have hrc : ContDiffWithinAt ℝ ∞ (r ∘ c.symm) SE p.1 := by
        rw [← hyz]
        exact contMDiffWithinAt_iff_contDiffWithinAt.mp
          ((hr_sm (c.symm (c y))).comp_contMDiffWithinAt (c y) hcs_m)
      exact hrc.comp p contDiffWithinAt_fst fun q hq => by
        obtain ⟨u', hu', huz⟩ := hq.1; rw [← huz]
        exact extChartAt_target_subset_range x₀ (c.map_source (hWx_sub_c hu'))
    exact (hχ₀_sm.comp_contDiffOn hr_u).mul hτ_sm
  have hq_maps : ∀ p ∈ U, (q_loc p, p.1) ∈ S_dom := by
    rintro ⟨z, s⟩ ⟨⟨y, hyWx, rfl⟩, hs⟩
    have hτm := hτ_mem (c y, s) ⟨⟨y, hyWx, rfl⟩, hs⟩
    have hχb := hχ₀_bounds (r (c.symm (c y)))
    refine ⟨⟨mul_nonneg hχb.1 (le_of_lt hτm.1), ?_⟩, ⟨y, hWx_sub_W0 hyWx, rfl⟩⟩
    have hle : χ₀ (r (c.symm (c y))) * τ_loc (c y, s) ≤ 1 * t_max :=
      mul_le_mul hχb.2 (le_of_lt hτm.2) (le_of_lt hτm.1) zero_le_one
    linarith [ht_max_lt_q0, hq₀_pos]
  let F_loc : E × ℝ → E := fun p => Φ_loc (q_loc p, p.1)
  have hF_loc_sm : ContDiffOn ℝ ∞ F_loc U :=
    hΦ_sm.comp (hq_loc_sm.prodMk contDiffOn_fst) hq_maps
  have hF_sm_at : ContMDiffAt productModel surfaceModel ∞ F_core (x, s₀) := by
    let V_prod : Set (M × ℝ) := W_x ×ˢ Set.Ioo (1 / 16 : ℝ) (7 / 16 : ℝ)
    have hV_open : IsOpen V_prod := hWx_open.prod isOpen_Ioo
    have hpt_V : (x, s₀) ∈ V_prod := ⟨hxWx, hs₀⟩
    have hchart_map : ContMDiffWithinAt productModel 𝓘(ℝ, E × ℝ) ∞
        (fun p : M × ℝ => (c p.1, p.2)) V_prod (x, s₀) := by
      have hx_ch : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
        simpa [c, extChartAt_source] using hWx_sub_c hxWx
      have h1 : ContMDiffAt productModel 𝓘(ℝ, E) ∞ (fun p : M × ℝ => c p.1) (x, s₀) :=
        (contMDiffAt_extChartAt' (I := surfaceModel) (n := ∞) hx_ch).comp (x, s₀) contMDiffAt_fst
      have h2 : ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => p.2) (x, s₀) := contMDiffAt_snd
      exact (h1.prodMk_space h2).contMDiffWithinAt
    have hF_loc_m : ContMDiffWithinAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ F_loc U (c x, s₀) :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr (hF_loc_sm (c x, s₀) ⟨⟨x, hxWx, rfl⟩, hs₀⟩)
    have hcomp1 : ContMDiffWithinAt productModel 𝓘(ℝ, E) ∞ (fun p : M × ℝ => F_loc (c p.1, p.2))
        V_prod (x, s₀) :=
      ContMDiffWithinAt.comp (f := fun p : M × ℝ => (c p.1, p.2)) (x, s₀) hF_loc_m hchart_map
        (fun p hp => show (c p.1, p.2) ∈ U from ⟨⟨p.1, hp.1, rfl⟩, hp.2⟩)
    have hFx_src : F_core (x, s₀) ∈ c.source := by
      have hqm := (hq_maps (c x, s₀) ⟨⟨x, hxWx, rfl⟩, hs₀⟩).1
      have hq_eq : q_loc (c x, s₀) = χ₀ (r x) * τ x s₀ := by
        dsimp only [q_loc, τ_loc]; rw [c.left_inv (hWx_sub_c hxWx)]
      rw [hq_eq] at hqm
      exact hΦ_maps _ hqm x (hWx_sub_W0 hxWx)
    have hF_loc_eq : ∀ p ∈ V_prod, c.symm (F_loc (c p.1, p.2)) = F_core p := by
      intro p hp
      have hqm := (hq_maps (c p.1, p.2) ⟨⟨p.1, hp.1, rfl⟩, hp.2⟩).1
      have hq_eq : q_loc (c p.1, p.2) = χ₀ (r p.1) * τ p.1 p.2 := by
        dsimp only [q_loc, τ_loc]; rw [c.left_inv (hWx_sub_c hp.1)]
      have hsc : Φ (χ₀ (r p.1) * τ p.1 p.2) p.1 ∈ c.source := by
        rw [hq_eq] at hqm; exact hΦ_maps _ hqm p.1 (hWx_sub_W0 hp.1)
      dsimp only [F_loc, Φ_loc, F_core]
      rw [hq_eq, c.left_inv (hWx_sub_c hp.1), c.left_inv hsc]
    have hcs_m : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm c.target (F_loc (c x, s₀)) := by
      have h1 : F_loc (c x, s₀) = c (F_core (x, s₀)) := by
        have hq_eq : q_loc (c x, s₀) = χ₀ (r x) * τ x s₀ := by
          dsimp only [q_loc, τ_loc]; rw [c.left_inv (hWx_sub_c hxWx)]
        dsimp only [F_loc, Φ_loc, F_core]; rw [hq_eq, c.left_inv (hWx_sub_c hxWx)]
      rw [h1]
      exact contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ _ (c.map_source hFx_src)
    have hcomp2 : ContMDiffWithinAt productModel surfaceModel ∞
        (fun p : M × ℝ => c.symm (F_loc (c p.1, p.2))) V_prod (x, s₀) := by
      refine hcs_m.comp (x, s₀) hcomp1 fun p hp => ?_
      have hqm := (hq_maps (c p.1, p.2) ⟨⟨p.1, hp.1, rfl⟩, hp.2⟩).1
      have hq_eq : q_loc (c p.1, p.2) = χ₀ (r p.1) * τ p.1 p.2 := by
        dsimp only [q_loc, τ_loc]; rw [c.left_inv (hWx_sub_c hp.1)]
      dsimp only [F_loc, Φ_loc]
      rw [hq_eq, c.left_inv (hWx_sub_c hp.1)]
      rw [hq_eq] at hqm
      exact c.map_source (hΦ_maps _ hqm p.1 (hWx_sub_W0 hp.1))
    exact (hcomp2.congr (fun p hp => (hF_loc_eq p hp).symm) (hF_loc_eq (x, s₀) hpt_V).symm).contMDiffAt
      (hV_open.mem_nhds hpt_V)
  -- Part 3: Immersion of `y ↦ F_core (y, s₀)` at `x` via `1 + dq (u_q) ≥ 31 / 56 > 0`!
  have hF_imm_at : Function.Injective (mfderiv surfaceModel surfaceModel (fun y => F_core (y, s₀)) x) := by
    let F_s : E → E := fun z => F_loc (z, s₀)
    let q_s : E → ℝ := fun z => q_loc (z, s₀)
    let q_val : ℝ := χ₀ (r x) * τ x s₀
    let t_val : ℝ := τ x s₀
    have hcx_Wx : c x ∈ c '' W_x := ⟨x, hxWx, rfl⟩
    have ht_b := hτx_b s₀ hs₀
    have hχ_b := hχ₀_bounds (r x)
    have ht_le_thi : t_val ≤ (3 / 4 : ℝ) * α x / f0_fn x := by
      have : (4 / 7 : ℝ) * α x / f0_fn x < (3 / 4 : ℝ) * α x / f0_fn x := by
        have hpos : 0 < α x / f0_fn x := div_pos (hα_pos x) hf0x_pos
        rw [mul_div_assoc, mul_div_assoc]; nlinarith
      exact le_of_lt (lt_trans ht_b.2.1 this)
    have hq_nonneg : 0 ≤ q_val := mul_nonneg hχ_b.1 (le_of_lt ht_b.1)
    have hq_le_t : q_val ≤ t_val := by nlinarith [ht_b.1, hχ_b.2]
    have hq_le_thi : q_val ≤ (3 / 4 : ℝ) * α x / f0_fn x := le_trans hq_le_t ht_le_thi
    have hq_le_q0 : q_val ≤ q₀ := by linarith
    have ht_le_q0 : t_val ≤ q₀ := by linarith
    have hq_eq_cx : q_s (c x) = q_val := by
      dsimp only [q_s, q_loc, τ_loc]; rw [c.left_inv (hWx_sub_c hxWx)]
    have hτ_eq_cx : τ_loc (c x, s₀) = t_val := by
      dsimp only [τ_loc]; rw [c.left_inv (hWx_sub_c hxWx)]
    -- Compute `dq_s : E →L[ℝ] ℝ := fderivWithin ℝ q_s (c '' W_x) (c x)`
    let dq_s : E →L[ℝ] ℝ := fderivWithin ℝ q_s (c '' W_x) (c x)
    have hqs_fd : HasFDerivWithinAt q_s dq_s (c '' W_x) (c x) := by
      have hqs_sm : ContDiffOn ℝ ∞ q_s (c '' W_x) :=
        hq_loc_sm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, hs₀⟩)
      exact ((hqs_sm (c x) hcx_Wx).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hdq_formula : ∀ dz : E,
        dq_s dz = deriv χ₀ (r x) * fderivWithin ℝ (r ∘ c.symm) SE (c x) dz * t_val +
          χ₀ (r x) * (-(fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t_val x)) (v (t_val, c x)))⁻¹ *
            (fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t_val x)) (A (t_val, c x) dz) -
             fderivWithin ℝ (r ∘ c.symm) SE (c x) dz)) := by
      intro dz
      -- Differentiate `z ↦ χ₀ (r (c.symm z))` on `c '' W_x` at `c x`
      have hcs_m : ContMDiffWithinAt 𝓘(ℝ, E) surfaceModel ∞ c.symm SE (c x) :=
        (contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c x) (c.map_source (hWx_sub_c hxWx))).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) (hWx_sub_c hxWx))
      have hr_fd : HasFDerivWithinAt (r ∘ c.symm) (fderivWithin ℝ (r ∘ c.symm) SE (c x)) (c '' W_x) (c x) :=
        (((contMDiffWithinAt_iff_contDiffWithinAt.mp
          ((hr_sm (c.symm (c x))).comp_contMDiffWithinAt (c x) hcs_m)).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono
          (fun z ⟨y, hy, hyz⟩ => hyz ▸ extChartAt_target_subset_range x₀ (c.map_source (hWx_sub_c hy)))
      have hχr_fd : HasFDerivWithinAt (fun z : E => χ₀ (r (c.symm z)))
          (deriv χ₀ (r x) • fderivWithin ℝ (r ∘ c.symm) SE (c x)) (c '' W_x) (c x) := by
        have h1 : HasDerivAt χ₀ (deriv χ₀ (r x)) ((r ∘ c.symm) (c x)) := by
          change HasDerivAt χ₀ (deriv χ₀ (r x)) (r (c.symm (c x)))
          rw [c.left_inv (hWx_sub_c hxWx)]
          exact (hχ₀_sm.differentiable (by simp) (r x)).hasDerivAt
        exact h1.comp_hasFDerivWithinAt (c x) hr_fd
      -- Differentiate `z ↦ τ_loc (z, s₀)` on `c '' W_x` at `c x` using `hτ_fd`!
      have hτ_at : HasFDerivWithinAt τ_loc (fderivWithin ℝ τ_loc U (c x, s₀)) U (c x, s₀) :=
        ((hτ_sm (c x, s₀) ⟨hcx_Wx, hs₀⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hinl_s0 : HasFDerivAt (fun z : E => (z, s₀)) (ContinuousLinearMap.inl ℝ E ℝ) (c x) :=
        (hasFDerivAt_id (c x)).prodMk (hasFDerivAt_const s₀ (c x))
      have hτs_fd : HasFDerivWithinAt (fun z : E => τ_loc (z, s₀))
          ((fderivWithin ℝ τ_loc U (c x, s₀)).comp (ContinuousLinearMap.inl ℝ E ℝ)) (c '' W_x) (c x) :=
        HasFDerivWithinAt.comp (f := fun z : E => (z, s₀)) (c x) hτ_at
          (hinl_s0.hasFDerivWithinAt (s := c '' W_x)) (fun z hz => ⟨hz, hs₀⟩)
      have hprod := hχr_fd.fun_mul hτs_fd
      have hdq_eq : dq_s = χ₀ (r (c.symm (c x))) • ((fderivWithin ℝ τ_loc U (c x, s₀)).comp (ContinuousLinearMap.inl ℝ E ℝ)) +
          τ_loc (c x, s₀) • (deriv χ₀ (r x) • fderivWithin ℝ (r ∘ c.symm) SE (c x)) :=
        hprod.fderivWithin (hWx_uniq (c x) hcx_Wx)
      rw [hdq_eq, c.left_inv (hWx_sub_c hxWx), hτ_eq_cx]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, smul_eq_mul]
      rw [hτ_fd (c x, s₀) ⟨hcx_Wx, hs₀⟩]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, smul_eq_mul, hτ_eq_cx]
      have ht_Ioo : t_val ∈ Set.Ioo (0 : ℝ) t_max := by
        refine ⟨ht_b.1, lt_trans ht_b.2.1 ?_⟩
        simpa [mul_div_assoc] using (hWx_sub_all hxWx).2.2.1
      have hG1 := hG_fderiv x hxWx s₀ hs₀ t_val ht_Ioo 1 0 0
      have hG2 := hG_fderiv x hxWx s₀ hs₀ t_val ht_Ioo 0 dz 0
      simp only [one_smul, zero_smul, map_zero, add_zero, zero_add, sub_zero] at hG1 hG2
      change χ₀ (r x) * (-(fderivWithin ℝ G W_dom (t_val, (c x, s₀)) (1, (0, 0)))⁻¹ *
          fderivWithin ℝ G W_dom (t_val, (c x, s₀)) (0, (dz, 0))) +
        t_val * (deriv χ₀ (r x) * fderivWithin ℝ (r ∘ c.symm) SE (c x) dz) = _
      rw [hG1, hG2]
      ring
    -- Evaluate `1 + dq_s (u (q_val, c x)) > 0`!
    have h1_plus_dq_pos : 0 < 1 + dq_s (u (q_val, c x)) := by
      have hL := hLrx_b q_val ⟨hq_nonneg, hq_le_thi⟩ t_val ⟨le_of_lt ht_b.1, ht_le_thi⟩
      set D_inv : ℝ := (α x)⁻¹ * f0_fn x
      have hD_pos : 0 < D_inv := mul_pos (inv_pos.mpr (hα_pos x)) hf0x_pos
      have hterm1 : |deriv χ₀ (r x) * fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x)) * t_val| ≤ 9 / 56 := by
        have hLr_pos : 0 ≤ fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x)) := by linarith [hL.2.2.1]
        have hprod_t : fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x)) * t_val ≤ 9 / 14 := by
          have h1 : fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x)) ≤ (9 / 8 : ℝ) * D_inv := by
            simpa [D_inv, mul_assoc] using hL.2.2.2.1
          have h2 : t_val ≤ (4 / 7 : ℝ) * α x / f0_fn x := le_of_lt ht_b.2.1
          have h3 : ((9 / 8 : ℝ) * D_inv) * ((4 / 7 : ℝ) * α x / f0_fn x) = 9 / 14 := by
            dsimp only [D_inv]; field_simp [ne_of_gt (hα_pos x), ne_of_gt hf0x_pos]; ring
          calc fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x)) * t_val
              ≤ ((9 / 8 : ℝ) * D_inv) * ((4 / 7 : ℝ) * α x / f0_fn x) :=
                mul_le_mul h1 h2 (le_of_lt ht_b.1) (by positivity)
            _ = 9 / 14 := h3
        rw [abs_mul, abs_mul, abs_of_nonneg hLr_pos, abs_of_pos ht_b.1, mul_assoc]
        calc |deriv χ₀ (r x)| * (fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x)) * t_val)
            ≤ (1 / 4 : ℝ) * (9 / 14) := mul_le_mul (hχ₀_deriv (r x)) hprod_t (mul_nonneg hLr_pos (le_of_lt ht_b.1)) (by norm_num)
          _ = 9 / 56 := by norm_num
      have hterm2 : |χ₀ (r x) * (-(fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t_val x)) (v (t_val, c x)))⁻¹ *
          (fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t_val x)) (A (t_val, c x) (u (q_val, c x))) -
           fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x))))| ≤ 2 / 7 := by
        have hden_pos : 0 < fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t_val x)) (v (t_val, c x)) := by linarith [hL.1]
        have hnum_abs : |fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t_val x)) (A (t_val, c x) (u (q_val, c x))) -
            fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x))| ≤ (1 / 4 : ℝ) * D_inv := by
          rw [abs_le]; constructor <;> linarith [hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2]
        rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_nonneg hχ_b.1, abs_of_pos hden_pos]
        have hfrac : (fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t_val x)) (v (t_val, c x)))⁻¹ *
            |fderivWithin ℝ (r ∘ c.symm) SE (c (Φ t_val x)) (A (t_val, c x) (u (q_val, c x))) -
             fderivWithin ℝ (r ∘ c.symm) SE (c x) (u (q_val, c x))| ≤ 2 / 7 := by
          rw [inv_mul_eq_div, div_le_iff₀ hden_pos]
          nlinarith [hL.1]
        calc χ₀ (r x) * _ ≤ 1 * (2 / 7) := mul_le_mul hχ_b.2 hfrac (by positivity) zero_le_one
          _ = 2 / 7 := one_mul _
      have htot_abs : |dq_s (u (q_val, c x))| ≤ 25 / 56 := by
        rw [hdq_formula (u (q_val, c x))]
        calc |_+_| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ 9 / 56 + 2 / 7 := add_le_add hterm1 hterm2
          _ = 25 / 56 := by norm_num
      linarith [(abs_le.mp htot_abs).1]
    -- Show `fderivWithin ℝ F_s (c '' W_x) (c x)` is injective!
    have hFs_fd : HasFDerivWithinAt F_s
        ((DΦ (q_val, c x)).comp (dq_s.prod (ContinuousLinearMap.id ℝ E))) (c '' W_x) (c x) := by
      have hΦ_fd : HasFDerivWithinAt Φ_loc (DΦ (q_val, c x)) S_dom (q_val, c x) := by
        rw [hDΦ_eq q_val ⟨hq_nonneg, hq_le_q0⟩ x hxW0]
        exact ((hΦ_sm (q_val, c x) ⟨⟨hq_nonneg, by linarith⟩, ⟨x, hxW0, rfl⟩⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hΦ_fd' : HasFDerivWithinAt Φ_loc (DΦ (q_val, c x)) S_dom (q_s (c x), c x) := by
        rwa [hq_eq_cx]
      exact HasFDerivWithinAt.comp (f := fun z : E => (q_s z, z)) (c x) hΦ_fd'
        (hqs_fd.prodMk (hasFDerivWithinAt_id (c x) (c '' W_x)))
        (fun z hz => hq_maps (z, s₀) ⟨hz, hs₀⟩)
    have hFs_inj : Function.Injective ((DΦ (q_val, c x)).comp (dq_s.prod (ContinuousLinearMap.id ℝ E))) := by
      have hdet_ne : det2 (A (q_val, c x)) ≠ 0 :=
        (hbounds x hxW0 q_val ⟨hq_nonneg, hq_le_q0⟩ 0 ⟨le_rfl, le_of_lt hq₀_pos⟩).2.2.2.2.1
      have hA_inj : Function.Injective (A (q_val, c x)) := by
        intro w₁ w₂ hw
        have hsub : A (q_val, c x) (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
        -- `w = inv2Apply A (A w)`! Actually `apply_inv2Apply` is right inverse, so prove injectivity directly on `Fin 2`:
        let w : E := w₁ - w₂
        have h0 : (A (q_val, c x) w) 0 = 0 := by rw [hsub]; rfl
        have h1 : (A (q_val, c x) w) 1 = 0 := by rw [hsub]; rfl
        have hdecomp : w = w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          ext i; fin_cases i <;> simp
        rw [hdecomp, map_add, map_smul, map_smul] at h0 h1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
        have hw0 : w 0 = 0 := by
          have hcomb : (A (q_val, c x) (EuclideanSpace.single 1 1)) 1 *
              (w 0 * (A (q_val, c x) (EuclideanSpace.single 0 1)) 0 +
               w 1 * (A (q_val, c x) (EuclideanSpace.single 1 1)) 0) -
              (A (q_val, c x) (EuclideanSpace.single 1 1)) 0 *
              (w 0 * (A (q_val, c x) (EuclideanSpace.single 0 1)) 1 +
               w 1 * (A (q_val, c x) (EuclideanSpace.single 1 1)) 1) = 0 := by
            rw [h0, h1]; ring
          have : det2 (A (q_val, c x)) * w 0 = 0 := by dsimp only [det2]; linarith
          exact (mul_eq_zero.mp this).resolve_left hdet_ne
        have hw1 : w 1 = 0 := by
          have hcomb : (A (q_val, c x) (EuclideanSpace.single 0 1)) 0 *
              (w 0 * (A (q_val, c x) (EuclideanSpace.single 0 1)) 1 +
               w 1 * (A (q_val, c x) (EuclideanSpace.single 1 1)) 1) -
              (A (q_val, c x) (EuclideanSpace.single 0 1)) 1 *
              (w 0 * (A (q_val, c x) (EuclideanSpace.single 0 1)) 0 +
               w 1 * (A (q_val, c x) (EuclideanSpace.single 1 1)) 0) = 0 := by
            rw [h0, h1]; ring
          have : det2 (A (q_val, c x)) * w 1 = 0 := by dsimp only [det2]; linarith
          exact (mul_eq_zero.mp this).resolve_left hdet_ne
        have hw_zero : w = 0 := by ext i; fin_cases i <;> simp [hw0, hw1]
        exact sub_eq_zero.mp hw_zero
      have hAu_eq : A (q_val, c x) (u (q_val, c x)) = v (q_val, c x) :=
        apply_inv2Apply (A (q_val, c x)) (v (q_val, c x)) hdet_ne
      intro w₁ w₂ hw
      set w : E := w₁ - w₂
      have hzero : DΦ (q_val, c x) (dq_s w, w) = 0 := by
        have hsub := congr_arg₂ (· - ·) hw (rfl : ((DΦ (q_val, c x)).comp (dq_s.prod (ContinuousLinearMap.id ℝ E))) w₂ = _)
        rw [sub_self, ← map_sub] at hsub
        exact hsub
      have hsplit : (dq_s w, w) = dq_s w • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) := by ext <;> simp
      rw [hsplit, map_add, map_smul] at hzero
      have hA0 : A (q_val, c x) (w + dq_s w • u (q_val, c x)) = 0 := by
        rw [map_add, map_smul, hAu_eq]
        change DΦ (q_val, c x) (0, w) + dq_s w • DΦ (q_val, c x) (1, 0) = 0
        rw [add_comm]; exact hzero
      have hw_rel : w + dq_s w • u (q_val, c x) = 0 := hA_inj (by rw [hA0, map_zero])
      have hscalar : dq_s w * (1 + dq_s (u (q_val, c x))) = 0 := by
        have h1 := congr_arg dq_s hw_rel
        rw [map_add, map_smul, smul_eq_mul, map_zero] at h1
        linarith
      have hdqw : dq_s w = 0 := (mul_eq_zero.mp hscalar).resolve_right (ne_of_gt h1_plus_dq_pos)
      rw [hdqw, zero_smul, add_zero] at hw_rel
      exact sub_eq_zero.mp hw_rel
    -- Transfer injectivity from `F_s` in chart `c` to `mfderiv (fun y => F_core (y, s₀)) x`!
    have hFy_md : MDifferentiableAt surfaceModel surfaceModel (fun y => F_core (y, s₀)) x :=
      (hF_sm_at.comp x (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have hFx_src : F_core (x, s₀) ∈ c.source := by
      have hqm := (hq_maps (c x, s₀) ⟨hcx_Wx, hs₀⟩).1
      have hq_eq : q_loc (c x, s₀) = q_val := hq_eq_cx
      rw [hq_eq] at hqm
      exact hΦ_maps _ hqm x hxW0
    have hFx_ch : F_core (x, s₀) ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
      simpa [c, extChartAt_source] using hFx_src
    have hx_ch : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
      simpa [c, extChartAt_source] using hWx_sub_c hxWx
    have hc_md1 : MDifferentiableAt surfaceModel 𝓘(ℝ, E) c (F_core (x, s₀)) :=
      (contMDiffAt_extChartAt' (I := surfaceModel) (n := ∞) hFx_ch).mdifferentiableAt (by simp)
    have hc_md2 : MDifferentiableAt surfaceModel 𝓘(ℝ, E) c x :=
      (contMDiffAt_extChartAt' (I := surfaceModel) (n := ∞) hx_ch).mdifferentiableAt (by simp)
    have hev_chart : (c ∘ fun y => F_core (y, s₀)) =ᶠ[𝓝 x] (F_s ∘ c) := by
      filter_upwards [hWx_open.mem_nhds hxWx] with y hy
      have hqm := (hq_maps (c y, s₀) ⟨⟨y, hy, rfl⟩, hs₀⟩).1
      have hq_eq : q_loc (c y, s₀) = χ₀ (r y) * τ y s₀ := by
        dsimp only [q_loc, τ_loc]; rw [c.left_inv (hWx_sub_c hy)]
      dsimp only [Function.comp, F_s, F_loc, Φ_loc, F_core]
      rw [hq_eq, c.left_inv (hWx_sub_c hy)]
    have hFs_md : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) F_s (c '' W_x) (c x) :=
      hFs_fd.differentiableWithinAt.mdifferentiableWithinAt
    have hmf_comp1 : mfderiv surfaceModel 𝓘(ℝ, E) (c ∘ fun y => F_core (y, s₀)) x =
        (mfderiv surfaceModel 𝓘(ℝ, E) c (F_core (x, s₀))).comp
          (mfderiv surfaceModel surfaceModel (fun y => F_core (y, s₀)) x) :=
      mfderiv_comp x hc_md1 hFy_md
    have hmf_comp2 : mfderiv surfaceModel 𝓘(ℝ, E) (F_s ∘ c) x =
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) F_s (c '' W_x) (c x)).comp
          (mfderiv surfaceModel 𝓘(ℝ, E) c x) := by
      have h1 : mfderivWithin surfaceModel 𝓘(ℝ, E) (F_s ∘ c) W_x x =
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) F_s (c '' W_x) (c x)).comp
            (mfderivWithin surfaceModel 𝓘(ℝ, E) c W_x x) :=
        mfderivWithin_comp x hFs_md hc_md2.mdifferentiableWithinAt
          (fun y hy => ⟨y, hy, rfl⟩) (hWx_open.uniqueMDiffOn x hxWx)
      rw [mfderivWithin_eq_mfderiv (hWx_open.uniqueMDiffOn x hxWx) hc_md2,
          mfderivWithin_eq_mfderiv (hWx_open.uniqueMDiffOn x hxWx)
            ((MDifferentiableAt.comp (g := c) (f := fun y => F_core (y, s₀)) x hc_md1 hFy_md).congr_of_eventuallyEq hev_chart.symm)] at h1
      exact h1
    have hmf_Fs : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) F_s (c '' W_x) (c x) =
        (DΦ (q_val, c x)).comp (dq_s.prod (ContinuousLinearMap.id ℝ E)) := by
      rw [mfderivWithin_eq_fderivWithin]
      exact hFs_fd.fderivWithin (hWx_uniq (c x) hcx_Wx)
    -- `mfderiv c x` is injective (left inverse is `mfderivWithin c.symm SE (c x)`)
    have hc_inj : Function.Injective (mfderiv surfaceModel 𝓘(ℝ, E) c x) := by
      have hx_src := hWx_sub_c hxWx
      have hcs_md : MDifferentiableWithinAt 𝓘(ℝ, E) surfaceModel c.symm SE (c x) :=
        ((contMDiffOn_extChartAt_symm (I := surfaceModel) (n := ∞) x₀ (c x) (c.map_source hx_src)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin' (I := surfaceModel) hx_src)).mdifferentiableWithinAt (by simp)
      have hcomp_id : (c.symm ∘ c) =ᶠ[𝓝 x] id := by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx_src] with y hy
        exact c.left_inv hy
      have hcomp_mf : (mfderivWithin 𝓘(ℝ, E) surfaceModel c.symm SE (c x)).comp
          (mfderiv surfaceModel 𝓘(ℝ, E) c x) = ContinuousLinearMap.id ℝ (TangentSpace surfaceModel x) := by
        have h1 : mfderivWithin surfaceModel surfaceModel (c.symm ∘ c) c.source x =
            (mfderivWithin 𝓘(ℝ, E) surfaceModel c.symm SE (c x)).comp
              (mfderivWithin surfaceModel 𝓘(ℝ, E) c c.source x) :=
          mfderivWithin_comp x hcs_md hc_md2.mdifferentiableWithinAt
            (fun y hy => extChartAt_target_subset_range x₀ (c.map_source hy))
            ((isOpen_extChartAt_source x₀).uniqueMDiffOn x hx_src)
        rw [mfderivWithin_eq_mfderiv ((isOpen_extChartAt_source x₀).uniqueMDiffOn x hx_src) hc_md2] at h1
        have h2 : mfderivWithin surfaceModel surfaceModel (c.symm ∘ c) c.source x =
            mfderiv surfaceModel surfaceModel id x := by
          rw [mfderivWithin_eq_mfderiv ((isOpen_extChartAt_source x₀).uniqueMDiffOn x hx_src)
            ((mdifferentiableAt_id (I := surfaceModel)).congr_of_eventuallyEq hcomp_id)]
          exact hcomp_id.mfderiv_eq
        rw [h2, mfderiv_id] at h1
        exact h1.symm
      intro v₁ v₂ hv
      have h1 := congr_arg (fun L : TangentSpace surfaceModel x →L[ℝ] TangentSpace surfaceModel x =>
        L v₁ = L v₂) hcomp_mf
      simp only [ContinuousLinearMap.id_apply] at h1
      exact h1.mp (congr_arg (mfderivWithin 𝓘(ℝ, E) surfaceModel c.symm SE (c x)) hv)
    intro v₁ v₂ hv
    have h1 : ((mfderiv surfaceModel 𝓘(ℝ, E) c (F_core (x, s₀))).comp
        (mfderiv surfaceModel surfaceModel (fun y => F_core (y, s₀)) x)) v₁ =
        ((mfderiv surfaceModel 𝓘(ℝ, E) c (F_core (x, s₀))).comp
        (mfderiv surfaceModel surfaceModel (fun y => F_core (y, s₀)) x)) v₂ := by
      simp [hv]
    rw [← hmf_comp1, hev_chart.mfderiv_eq, hmf_comp2, hmf_Fs] at h1
    exact hc_inj (hFs_inj h1)
  exact ⟨hτx_eq, hF_sm_at, hF_imm_at⟩

/-- Global rescaled defining function `r` and smooth immersion family `F : M × ℝ → M` such that
`dr r ≠ 0` on `{r < R_cut + 2}`, `r (F (x, s)) = r x + s` on `{r < 1/2} × [1/8, 3/8]`, and
`y ↦ F (y, s)` is an immersion everywhere on `M` for every `s ∈ ℝ`. -/
lemma exists_rescaled_r_and_F {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold surfaceModel ∞ M] :
    ∃ (r : M → ℝ) (R_cut : ℝ) (F : M × ℝ → M),
      1 < R_cut ∧
      ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r ∧
      (∀ x, 0 ≤ r x) ∧
      (∀ x, r x = 0 ↔ x ∈ surfaceModel.boundary M) ∧
      (∀ x ∈ surfaceModel.boundary M, ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr r x u = c_x * u 0) ∧
      (∀ x, r x < R_cut + 2 → dr r x ≠ 0) ∧
      ContMDiff productModel surfaceModel ∞ F ∧
      (∀ x : M, ∀ s : ℝ, r x < 1 / 2 → s ∈ Set.Icc (1 / 8 : ℝ) (3 / 8 : ℝ) →
        r (F (x, s)) = r x + s) ∧
      (∀ s : ℝ, ∀ x : M, Function.Injective (mfderiv surfaceModel surfaceModel (fun y => F (y, s)) x)) := by
  obtain ⟨r₀, hr₀_sm, hr₀_nonneg, hr₀_zero, hr₀_bdry⟩ := exists_boundary_defining_function (M := M)
  obtain ⟨Φ, hΦ_sm, hΦ_zero, _, hΦ_pos⟩ := exists_global_inward_push hr₀_sm hr₀_bdry
  obtain ⟨R_cut, χ₀, hR_cut, hχ₀_sm, hχ₀_bounds, hχ₀_one, hχ₀_zero, hχ₀_deriv⟩ := exists_slow_cutoff
  obtain ⟨κ, hκ_sm, hκ_mem, hκ_id⟩ := exists_clamp_map
  obtain ⟨α, hα_sm, hα_pos, hr_sm, hr_nonneg, hr_zero, hr_bdry, hchart⟩ :=
    exists_shell_scaling_alpha hr₀_sm hr₀_nonneg hr₀_zero hr₀_bdry hΦ_sm hΦ_zero hΦ_pos R_cut hR_cut
  let r : M → ℝ := fun x => r₀ x / α x
  let τ : M → ℝ → ℝ := fun z s => sInf { t : ℝ | 0 ≤ t ∧ s ≤ r (Φ t z) - r z }
  let F_core : M × ℝ → M := fun p => Φ (χ₀ (r p.1) * τ p.1 p.2) p.1
  let F : M × ℝ → M := fun p =>
    @ite _ (r p.1 < R_cut + 1) (Classical.propDecidable _) (F_core (p.1, κ p.2)) p.1
  have hF_eq_core : ∀ p : M × ℝ, r p.1 < R_cut + 1 → F p = F_core (p.1, κ p.2) := fun p hp =>
    if_pos hp
  have hF_eq_fst : ∀ p : M × ℝ, R_cut < r p.1 → F p = p.1 := by
    intro p hp
    dsimp only [F]
    rcases Classical.em (r p.1 < R_cut + 1) with hlt | hlt
    · rw [if_pos hlt]
      dsimp only [F_core]
      rw [hχ₀_zero (r p.1) (le_of_lt hp), zero_mul, hΦ_zero]
    · rw [if_neg hlt]
  refine ⟨r, R_cut, F, hR_cut, hr_sm, hr_nonneg, hr_zero, hr_bdry, ?_, ?_, ?_, ?_⟩
  · -- `dr r x ≠ 0` on `{r < R_cut + 2}`
    intro x hx
    obtain ⟨x₀, W₀, q₀, f₀_lo, C_dρ, b_val, DΦ, hW₀_open, hxW0, hW₀_sub,
      hq₀_pos, hf₀_pos, hC_pos, hb_pos, hb1, hb2, hb3, hΦ_maps, hΦ_sm_loc, hDΦ_eq, hbounds⟩ :=
      hchart x (le_of_lt hx)
    exact (chart_push_r_bounds hr₀_sm hr₀_nonneg hα_sm hα_pos hr_sm hΦ_zero hR_cut
      hW₀_open hW₀_sub hq₀_pos hf₀_pos hC_pos hb_pos hb1 hb2 hb3 hΦ_maps hΦ_sm_loc hDΦ_eq hbounds
      hxW0 (le_of_lt hx)).2.2.2.1
  · -- `ContMDiff productModel surfaceModel ∞ F`
    intro ⟨x, s⟩
    by_cases hlt : r x < R_cut + 1
    · obtain ⟨x₀, W₀, q₀, f₀_lo, C_dρ, b_val, DΦ, hW₀_open, hxW0, hW₀_sub,
        hq₀_pos, hf₀_pos, hC_pos, hb_pos, hb1, hb2, hb3, hΦ_maps, hΦ_sm_loc, hDΦ_eq, hbounds⟩ :=
        hchart x (by linarith)
      obtain ⟨_, hFc_sm, _⟩ := local_tau_and_immersion_at_point hr₀_sm hr₀_nonneg hα_sm hα_pos hr_sm
        hΦ_zero hR_cut hχ₀_sm hχ₀_bounds hχ₀_deriv hW₀_open hW₀_sub hq₀_pos hf₀_pos hC_pos hb_pos
        hb1 hb2 hb3 hΦ_maps hΦ_sm_loc hDΦ_eq hbounds hxW0 hlt (hκ_mem s)
      have harg_sm : ContMDiffAt productModel productModel ∞ (fun p : M × ℝ => (p.1, κ p.2)) (x, s) :=
        contMDiffAt_fst.prodMk (hκ_sm.contMDiff.contMDiffAt.comp (x, s) contMDiffAt_snd)
      have hcomp := hFc_sm.comp (x, s) harg_sm
      refine hcomp.congr_of_eventuallyEq ?_
      have hopen : IsOpen ((r ⁻¹' Set.Iio (R_cut + 1)) ×ˢ (Set.univ : Set ℝ)) :=
        (isOpen_Iio.preimage hr_sm.continuous).prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨hlt, mem_univ s⟩] with p hp
      exact hF_eq_core p hp.1
    · push Not at hlt
      have hgt : R_cut < r x := by linarith
      refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      have hopen : IsOpen ((r ⁻¹' Set.Ioi R_cut) ×ˢ (Set.univ : Set ℝ)) :=
        (isOpen_Ioi.preimage hr_sm.continuous).prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨hgt, mem_univ s⟩] with p hp
      exact hF_eq_fst p hp.1
  · -- `r (F (x, s)) = r x + s` on `{r < 1/2} × [1/8, 3/8]`
    intro x s hrx hs
    have hlt : r x < R_cut + 1 := by linarith
    obtain ⟨x₀, W₀, q₀, f₀_lo, C_dρ, b_val, DΦ, hW₀_open, hxW0, hW₀_sub,
      hq₀_pos, hf₀_pos, hC_pos, hb_pos, hb1, hb2, hb3, hΦ_maps, hΦ_sm_loc, hDΦ_eq, hbounds⟩ :=
      hchart x (by linarith)
    obtain ⟨hτx_eq, _, _⟩ := local_tau_and_immersion_at_point hr₀_sm hr₀_nonneg hα_sm hα_pos hr_sm
      hΦ_zero hR_cut hχ₀_sm hχ₀_bounds hχ₀_deriv hW₀_open hW₀_sub hq₀_pos hf₀_pos hC_pos hb_pos
      hb1 hb2 hb3 hΦ_maps hΦ_sm_loc hDΦ_eq hbounds hxW0 hlt (hκ_mem s)
    rw [hF_eq_core (x, s) hlt]
    dsimp only [F_core]
    rw [hχ₀_one (r x) (le_of_lt hrx), one_mul, hκ_id s hs]
    rw [hκ_id s hs] at hτx_eq
    exact hτx_eq
  · -- Immersion `Function.Injective (mfderiv (fun y => F (y, s)) x)` everywhere!
    intro s x
    by_cases hlt : r x < R_cut + 1
    · obtain ⟨x₀, W₀, q₀, f₀_lo, C_dρ, b_val, DΦ, hW₀_open, hxW0, hW₀_sub,
        hq₀_pos, hf₀_pos, hC_pos, hb_pos, hb1, hb2, hb3, hΦ_maps, hΦ_sm_loc, hDΦ_eq, hbounds⟩ :=
        hchart x (by linarith)
      obtain ⟨_, _, hFc_imm⟩ := local_tau_and_immersion_at_point hr₀_sm hr₀_nonneg hα_sm hα_pos hr_sm
        hΦ_zero hR_cut hχ₀_sm hχ₀_bounds hχ₀_deriv hW₀_open hW₀_sub hq₀_pos hf₀_pos hC_pos hb_pos
        hb1 hb2 hb3 hΦ_maps hΦ_sm_loc hDΦ_eq hbounds hxW0 hlt (hκ_mem s)
      have hev : (fun y => F (y, s)) =ᶠ[𝓝 x] (fun y => F_core (y, κ s)) := by
        filter_upwards [(isOpen_Iio.preimage hr_sm.continuous).mem_nhds hlt] with y hy
        exact hF_eq_core (y, s) hy
      rw [hev.mfderiv_eq]
      exact hFc_imm
    · push Not at hlt
      have hgt : R_cut < r x := by linarith
      have hev : (fun y => F (y, s)) =ᶠ[𝓝 x] id := by
        filter_upwards [(isOpen_Ioi.preimage hr_sm.continuous).mem_nhds hgt] with y hy
        exact hF_eq_fst (y, s) hy
      rw [hev.mfderiv_eq, mfderiv_id]
      exact Function.injective_id

/-! ### Section 5: Final metric family and solution to `OMA.S_mo_333343.main` -/

/-- For any `θ ∈ (0, π)`, construct the pullback metric `Ψ_θ^* (h + dσ_θ^2)` with
`q_θ t = 1/4 + (cos θ / (4π)) arctan t` and `σ_θ t = (sin θ / (4π)) arctan t`. -/
lemma exists_angled_metric {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold surfaceModel ∞ M]
    (h : OMA.S_mo_333343.SurfaceMetric (M := M))
    (r : M → ℝ) (R_cut : ℝ) (F : M × ℝ → M)
    (hR_cut : 1 < R_cut)
    (hr_sm : ContMDiff surfaceModel 𝓘(ℝ, ℝ) ∞ r)
    (hr_zero : ∀ x, r x = 0 ↔ x ∈ surfaceModel.boundary M)
    (hr_bdry : ∀ x ∈ surfaceModel.boundary M, ∃ c_x : ℝ, 0 < c_x ∧ ∀ u : E, dr r x u = c_x * u 0)
    (hF_sm : ContMDiff productModel surfaceModel ∞ F)
    (hF_r : ∀ x : M, ∀ s : ℝ, r x < 1 / 2 → s ∈ Set.Icc (1 / 8 : ℝ) (3 / 8 : ℝ) →
      r (F (x, s)) = r x + s)
    (hF_imm : ∀ s : ℝ, ∀ x : M, Function.Injective (mfderiv surfaceModel surfaceModel (fun y => F (y, s)) x))
    (hν_K0 : ∀ y : M, r y ≤ R_cut + 1 →
      ∃ ν : TangentSpace surfaceModel y,
        h.inner y ν ν = 1 ∧ ∀ u : TangentSpace surfaceModel y, h.inner y ν u = -(dr r y u))
    (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    ∃ gθ : OMA.S_mo_333343.ProductMetric (M := M),
      OMA.S_mo_333343.HasTotallyGeodesicSlices gθ ∧
      OMA.S_mo_333343.HasConstantBoundaryAngle gθ θ := by
  let q : ℝ → ℝ := fun t => 1 / 4 + (Real.cos θ / (4 * Real.pi)) * Real.arctan t
  let σ : ℝ → ℝ := fun t => (Real.sin θ / (4 * Real.pi)) * Real.arctan t
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hq_sm : ContDiff ℝ ∞ q :=
    contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have hσ_sm : ContDiff ℝ ∞ σ :=
    contDiff_const.mul Real.contDiff_arctan
  have hq_deriv : ∀ t : ℝ, deriv q t = (Real.cos θ / (4 * Real.pi)) * (1 + t ^ 2)⁻¹ := by
    intro t
    have h1 : HasDerivAt q ((Real.cos θ / (4 * Real.pi)) * (1 + t ^ 2)⁻¹) t := by
      have h0 := ((Real.hasDerivAt_arctan t).const_mul (Real.cos θ / (4 * Real.pi))).const_add (1 / 4 : ℝ)
      simpa [q, one_div] using h0
    exact h1.deriv
  have hσ_deriv : ∀ t : ℝ, deriv σ t = (Real.sin θ / (4 * Real.pi)) * (1 + t ^ 2)⁻¹ := by
    intro t
    have h1 : HasDerivAt σ ((Real.sin θ / (4 * Real.pi)) * (1 + t ^ 2)⁻¹) t := by
      have h0 := (Real.hasDerivAt_arctan t).const_mul (Real.sin θ / (4 * Real.pi))
      simpa [σ, one_div] using h0
    exact h1.deriv
  have hσ_pos : ∀ t : ℝ, 0 < deriv σ t := fun t => by
    rw [hσ_deriv t]; positivity
  have hslope : ∀ t : ℝ, Real.sin θ * deriv q t = Real.cos θ * deriv σ t := fun t => by
    rw [hq_deriv t, hσ_deriv t]; ring
  have hq_range : ∀ t : ℝ, q t ∈ Set.Icc (1 / 8 : ℝ) (3 / 8 : ℝ) := by
    intro t
    have hcos_abs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hatan_abs : |Real.arctan t| ≤ Real.pi / 2 := by
      rw [abs_le]
      exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan t), le_of_lt (Real.arctan_lt_pi_div_two t)⟩
    have hprod : |(Real.cos θ / (4 * Real.pi)) * Real.arctan t| ≤ 1 / 8 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
      calc |Real.cos θ| / (4 * Real.pi) * |Real.arctan t|
          ≤ (1 / (4 * Real.pi)) * (Real.pi / 2) :=
            mul_le_mul (div_le_div_of_nonneg_right hcos_abs (by positivity)) hatan_abs (abs_nonneg _) (by positivity)
        _ = 1 / 8 := by field_simp [ne_of_gt hpi_pos]; ring
    rw [abs_le] at hprod
    exact ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩
  let Ψ : M × ℝ → M × ℝ := fun p => (F (p.1, q p.2), σ p.2)
  have hΨ_sm : ContMDiff productModel productModel ∞ Ψ :=
    (hF_sm.comp (contMDiff_fst.prodMk (hq_sm.contMDiff.comp contMDiff_snd))).prodMk
      (hσ_sm.contMDiff.comp contMDiff_snd)
  have hΨ_inj : ∀ p : M × ℝ, Function.Injective (mfderiv productModel productModel Ψ p) := by
    intro ⟨x, t⟩ v₁ v₂ hv
    have hsub : mfderiv productModel productModel Ψ (x, t) (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    let aT : TangentSpace productModel (x, t) := v₁ - v₂
    let a : Q := aT
    -- Second component: `deriv σ t * a.2 = 0` ⇒ `a.2 = 0`
    have ha2 : a.2 = 0 := by
      have hcomp1 : mfderiv productModel lineModel (Prod.snd ∘ Ψ) (x, t) =
          (mfderiv productModel lineModel Prod.snd (Ψ (x, t))).comp
            (mfderiv productModel productModel Ψ (x, t)) :=
        mfderiv_comp (x, t) (mdifferentiable_snd (Ψ (x, t))) (hΨ_sm.mdifferentiable (by simp) (x, t))
      have hcomp2 : mfderiv productModel lineModel (Prod.snd ∘ Ψ) (x, t) =
          (mfderiv lineModel lineModel σ t).comp (mfderiv productModel lineModel Prod.snd (x, t)) :=
        mfderiv_comp (x, t) (hσ_sm.contMDiff.mdifferentiable (by simp) t) (mdifferentiable_snd (x, t))
      have h0 : mfderiv lineModel lineModel σ t (mfderiv productModel lineModel Prod.snd (x, t) aT) = 0 := by
        have h1 := congr_arg (fun L => L aT) (hcomp2.symm.trans hcomp1)
        change mfderiv lineModel lineModel σ t (mfderiv productModel lineModel Prod.snd (x, t) aT) =
          mfderiv productModel lineModel Prod.snd (Ψ (x, t)) (mfderiv productModel productModel Ψ (x, t) aT) at h1
        rw [h1, hsub, map_zero]
      have h2 : mfderiv productModel lineModel Prod.snd (x, t) aT = a.2 := by rw [mfderiv_snd]; rfl
      have h3 : mfderiv lineModel lineModel σ t a.2 = deriv σ t * a.2 := by
        have hfd : mfderiv lineModel lineModel σ t = fderiv ℝ σ t := mfderiv_eq_fderiv
        change (mfderiv lineModel lineModel σ t) a.2 = _
        rw [hfd]
        exact fderiv_real_apply (hσ_sm.differentiable (by simp) t) a.2
      rw [h2] at h0
      have h4 : deriv σ t * a.2 = 0 := h3.symm.trans h0
      exact (mul_eq_zero.mp h4).resolve_left (ne_of_gt (hσ_pos t))
    -- First component with `a = (a.1, 0)`: `mfderiv (fun y => F (y, q t)) x a.1 = 0` ⇒ `a.1 = 0`
    have ha1 : a.1 = 0 := by
      let ι : M → M × ℝ := fun y => (y, t)
      let a1T : TangentSpace surfaceModel x := a.1
      have hι_sm : ContMDiff surfaceModel productModel ∞ ι := contMDiff_id.prodMk contMDiff_const
      have hι_a1 : mfderiv surfaceModel productModel ι x a1T = aT := by
        have h1 : mfderiv surfaceModel productModel ι x =
            (mfderiv surfaceModel surfaceModel id x).prod (mfderiv surfaceModel lineModel (fun _ => t) x) :=
          mfderiv_prodMk (mdifferentiableAt_id (I := surfaceModel)) (mdifferentiableAt_const)
        have h2 := congr_arg (fun L => L a1T) h1
        rw [mfderiv_id, mfderiv_const] at h2
        change mfderiv surfaceModel productModel ι x a1T = (a.1, a.2)
        rw [ha2]; exact h2
      have hcomp_F : mfderiv surfaceModel surfaceModel (fun y => F (y, q t)) x =
          (mfderiv productModel surfaceModel Prod.fst (Ψ (x, t))).comp
            ((mfderiv productModel productModel Ψ (x, t)).comp
              (mfderiv surfaceModel productModel ι x)) := by
        have hA := mfderiv_comp x (mdifferentiable_fst (Ψ (x, t)))
          (((hΨ_sm.mdifferentiable (by simp) (x, t)).comp x (hι_sm.mdifferentiable (by simp) x)))
        have hB := mfderiv_comp x (hΨ_sm.mdifferentiable (by simp) (x, t))
          (hι_sm.mdifferentiable (by simp) x)
        change mfderiv surfaceModel surfaceModel (Prod.fst ∘ Ψ ∘ ι) x = _
        rw [hA, hB]; rfl
      have h0 : mfderiv surfaceModel surfaceModel (fun y => F (y, q t)) x a1T =
          mfderiv surfaceModel surfaceModel (fun y => F (y, q t)) x (0 : TangentSpace surfaceModel x) := by
        rw [hcomp_F, map_zero]
        change mfderiv productModel surfaceModel Prod.fst (Ψ (x, t))
          (mfderiv productModel productModel Ψ (x, t) (mfderiv surfaceModel productModel ι x a1T)) = 0
        rw [hι_a1, hsub, map_zero]
      exact hF_imm (q t) x h0
    have ha_zero : a = 0 := Prod.ext ha1 ha2
    exact sub_eq_zero.mp ha_zero
  refine ⟨pullbackProductMetric (productMetric h) Ψ hΨ_sm hΨ_inj, ?_, ?_⟩
  · exact hasTotallyGeodesicSlices_pullback h F q σ hF_sm hq_sm hσ_sm
      (fun t => ne_of_gt (hσ_pos t)) hΨ_sm hΨ_inj
  · refine hasConstantBoundaryAngle_pullback h F q σ θ hθ0 hθpi hΨ_sm hΨ_inj
      hσ_sm hσ_pos hq_sm hslope r hr_sm hr_bdry ?_ ?_
    · intro x hx t
      have hr0 : r x = 0 := (hr_zero x).mpr hx
      have hopen : IsOpen ((r ⁻¹' Set.Iio (1 / 2 : ℝ)) ×ˢ (Set.univ : Set ℝ)) :=
        (isOpen_Iio.preimage hr_sm.continuous).prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨show r x < 1 / 2 by rw [hr0]; norm_num, mem_univ t⟩] with p hp
      exact hF_r p.1 (q p.2) hp.1 (hq_range p.2)
    · intro x hx t
      have hr0 : r x = 0 := (hr_zero x).mpr hx
      have hFx_r : r (F (x, q t)) = q t := by
        rw [hF_r x (q t) (by rw [hr0]; norm_num) (hq_range t), hr0, zero_add]
      refine hν_K0 (F (x, q t)) ?_
      rw [hFx_r]
      linarith [(hq_range t).2]

end MO333343

theorem OMA.solution : type_of% @OMA.S_mo_333343.main := by
  intro M _ _ _ _ _ _ g
  obtain ⟨r, R_cut, F, hR_cut, hr_sm, hr_nonneg, hr_zero, hr_bdry, hdr_ne,
    hF_sm, hF_r, hF_imm⟩ := MO333343.exists_rescaled_r_and_F (M := M)
  let U₁ : Set M := r ⁻¹' Set.Iio (R_cut + 2)
  let K₀ : Set M := r ⁻¹' Set.Iic (R_cut + 1)
  have hU₁_open : IsOpen U₁ := isOpen_Iio.preimage hr_sm.continuous
  have hK₀_closed : IsClosed K₀ := isClosed_Iic.preimage hr_sm.continuous
  have hK₀_sub : K₀ ⊆ U₁ := fun x hx => by
    change r x < R_cut + 2; change r x ≤ R_cut + 1 at hx; linarith
  obtain ⟨h, hν_K0⟩ := MO333343.conformal_unit_normal_metric g r hr_sm U₁ K₀
    hU₁_open hK₀_closed hK₀_sub (fun x hx => hdr_ne x hx)
  have hex : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      ∃ gθ : OMA.S_mo_333343.ProductMetric (M := M),
        OMA.S_mo_333343.HasTotallyGeodesicSlices gθ ∧
        OMA.S_mo_333343.HasConstantBoundaryAngle gθ θ :=
    fun θ h0 hpi => MO333343.exists_angled_metric h r R_cut F hR_cut hr_sm hr_zero hr_bdry
      hF_sm hF_r hF_imm hν_K0 θ h0 hpi
  let metrics : ℝ → OMA.S_mo_333343.ProductMetric (M := M) := fun θ =>
    @dite _ (θ = Real.pi / 2) (Classical.propDecidable _)
      (fun _ => MO333343.productMetric g)
      (fun _ => @dite _ (0 < θ ∧ θ < Real.pi) (Classical.propDecidable _)
        (fun hθ => (hex θ hθ.1 hθ.2).choose)
        (fun _ => MO333343.productMetric g))
  refine ⟨metrics, ?_, ?_⟩
  · intro θ h0 hpi
    dsimp only [metrics]
    rcases Classical.em (θ = Real.pi / 2) with hhalf | hhalf
    · rw [dif_pos hhalf, hhalf]
      exact ⟨MO333343.hasTotallyGeodesicSlices_product g,
        MO333343.hasConstantBoundaryAngle_product g⟩
    · rw [dif_neg hhalf, dif_pos ⟨h0, hpi⟩]
      exact (hex θ h0 hpi).choose_spec
  · intro p a b
    dsimp only [metrics]
    rw [dif_pos rfl]
    exact MO333343.productBilin_apply_Q g p a b

end
