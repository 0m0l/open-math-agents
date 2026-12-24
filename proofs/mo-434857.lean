import OMAStatements.S_mo_434857
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal Classical

namespace Mo434857Proof

noncomputable section

/-! ### 1. Parametric differentiation under the integral sign over a compact space -/

private lemma compact_uniform_slice {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {s : Set Y} {y₀ : Y} (_ : y₀ ∈ s) {P : X → Y → Prop}
    (hopen : ∀ x : X, ∃ U ∈ 𝓝[s] y₀, ∃ V ∈ 𝓝 x, ∀ x' ∈ V, ∀ y ∈ U, P x' y) :
    ∃ U ∈ 𝓝[s] y₀, ∀ x : X, ∀ y ∈ U, P x y := by
  choose U hU V hV hP using hopen
  choose Vo hVoV hVo hxVo using fun x => mem_nhds_iff.mp (hV x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover Vo hVo
    (fun x _ => mem_iUnion.mpr ⟨x, hxVo x⟩)
  refine ⟨⋂ x ∈ F, U x, (Filter.biInter_finset_mem F).mpr fun x _ => hU x, fun x y hy => ?_⟩
  obtain ⟨x₀, hx₀F, hxV₀⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact hP x₀ x (hVoV x₀ hxV₀) y (mem_iInter₂.mp hy x₀ hx₀F)

private lemma nhdsWithin_prod_mem {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {U : Set A} {s : Set B} {a : A} {b : B} (hU : U ∈ 𝓝 a) :
    U ×ˢ s ∈ 𝓝[univ ×ˢ s] (a, b) := by
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  exact Filter.prod_mem_prod hU self_mem_nhdsWithin

private lemma cmd_mul {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
    {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
    {f g : A → ℝ} (hf : ContMDiff IA 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff IA 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff IA 𝓘(ℝ, ℝ) ∞ (fun x => f x * g x) :=
  contDiff_mul.contMDiff.comp (hf.prodMk_space hg)

private lemma cwa_comp_congr {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {g : B → C} {f : A → B} {h : A → C} {s : Set A} {t : Set B} {a : A}
    (hg : ContinuousWithinAt g t (f a)) (hf : ContinuousWithinAt f s a) (hst : MapsTo f s t)
    (heq : ∀ x ∈ s, h x = g (f x)) (ha : h a = g (f a)) :
    ContinuousWithinAt h s a :=
  (hg.comp hf hst).congr heq ha

private lemma continuousOn_param_integral {X E F : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {H : X → E → F}
    (hH : ContinuousOn (fun p : X × E => H p.1 p.2) (univ ×ˢ s)) :
    ContinuousOn (fun y => ∫ x, H x y ∂μ) s := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let M : ℝ := (μ univ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let η : ℝ := ε / (M + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hloc : ∀ x : X, ∃ U ∈ 𝓝[s] y₀, ∃ V ∈ 𝓝 x,
      ∀ x' ∈ V, ∀ y ∈ U, ‖H x' y - H x' y₀‖ ≤ η := by
    intro x
    have hpre : (fun p : X × E => H p.1 p.2) ⁻¹' Metric.ball (H x y₀) (η / 2) ∈
        𝓝[univ ×ˢ s] (x, y₀) :=
      hH (x, y₀) ⟨mem_univ x, hy₀⟩ (Metric.ball_mem_nhds _ (half_pos hη))
    rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.mem_prod_iff] at hpre
    obtain ⟨Vx, hVx, Uy, hUy, hsub⟩ := hpre
    refine ⟨Uy, hUy, Vx, hVx, fun x' hx' y hy => ?_⟩
    have hy₀U : y₀ ∈ Uy := mem_of_mem_nhdsWithin hy₀ hUy
    have h1 : dist (H x' y) (H x y₀) < η / 2 := hsub (mk_mem_prod hx' hy)
    have h2 : dist (H x' y₀) (H x y₀) < η / 2 := hsub (mk_mem_prod hx' hy₀U)
    rw [← dist_eq_norm]
    exact ((dist_triangle_right _ _ _).trans_lt (add_lt_add h1 h2)).le.trans_eq (add_halves _)
  obtain ⟨U, hU, hUH⟩ := compact_uniform_slice hy₀ hloc
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  refine ⟨δ, hδ, fun y hys hyd => ?_⟩
  have hyU : y ∈ U := hδU ⟨hyd, hys⟩
  have hint : ∀ z ∈ s, Integrable (fun x => H x z) μ := fun z hz =>
    (hH.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => ⟨mem_univ x, hz⟩).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (hint y hys) (hint y₀ hy₀)]
  calc ‖∫ x, (H x y - H x y₀) ∂μ‖
      ≤ η * M := norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => hUH x y hyU)
    _ < η * (M + 1) := mul_lt_mul_of_pos_left (by linarith) hη
    _ = ε := div_mul_cancel₀ ε (by linarith)

private lemma hasFDerivWithinAt_param_integral {X E F : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hconv : Convex ℝ s) (huniq : UniqueDiffOn ℝ s)
    {H : X → E → F} {H' : X → E → E →L[ℝ] F}
    (hH : ContinuousOn (fun p : X × E => H p.1 p.2) (univ ×ˢ s))
    (hH' : ContinuousOn (fun p : X × E => H' p.1 p.2) (univ ×ˢ s))
    (hderiv : ∀ x : X, ∀ y ∈ s, HasFDerivWithinAt (H x) (H' x y) s y)
    {y₀ : E} (hy₀ : y₀ ∈ s) :
    HasFDerivWithinAt (fun y => ∫ x, H x y ∂μ) (∫ x, H' x y₀ ∂μ) s y₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := (μ univ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let η : ℝ := c / (M + 1)
  have hη : 0 < η := div_pos hc (by linarith)
  have hloc : ∀ x : X, ∃ U ∈ 𝓝[s] y₀, ∃ V ∈ 𝓝 x,
      ∀ x' ∈ V, ∀ y ∈ U, ‖H' x' y - H' x' y₀‖ ≤ η := by
    intro x
    have hpre : (fun p : X × E => H' p.1 p.2) ⁻¹' Metric.ball (H' x y₀) (η / 2) ∈
        𝓝[univ ×ˢ s] (x, y₀) :=
      hH' (x, y₀) ⟨mem_univ x, hy₀⟩ (Metric.ball_mem_nhds _ (half_pos hη))
    rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.mem_prod_iff] at hpre
    obtain ⟨Vx, hVx, Uy, hUy, hsub⟩ := hpre
    refine ⟨Uy, hUy, Vx, hVx, fun x' hx' y hy => ?_⟩
    have hy₀U : y₀ ∈ Uy := mem_of_mem_nhdsWithin hy₀ hUy
    have h1 : ‖H' x' y - H' x y₀‖ < η / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hsub (mk_mem_prod hx' hy)
    have h2 : ‖H' x' y₀ - H' x y₀‖ < η / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hsub (mk_mem_prod hx' hy₀U)
    have htri : ‖H' x' y - H' x' y₀‖ ≤ ‖H' x' y - H' x y₀‖ + ‖H' x' y₀ - H' x y₀‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (H' x' y - H' x y₀) (H' x' y₀ - H' x y₀)
    linarith
  obtain ⟨U, hU, hUH⟩ := compact_uniform_slice hy₀ hloc
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let t : Set E := s ∩ Metric.ball y₀ δ
  have ht_conv : Convex ℝ t := hconv.inter (convex_ball y₀ δ)
  have ht_uniq : UniqueDiffOn ℝ t := huniq.inter Metric.isOpen_ball
  have hint : ∀ z ∈ s, Integrable (fun x => H x z) μ := fun z hz =>
    (hH.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => ⟨mem_univ x, hz⟩).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint' : Integrable (fun x => H' x y₀) μ :=
    (hH'.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => ⟨mem_univ x, hy₀⟩).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  filter_upwards [inter_mem_nhdsWithin s (Metric.ball_mem_nhds y₀ hδ)] with y hy
  have hyt : y ∈ t := hy
  have hy₀t : y₀ ∈ t := ⟨hy₀, Metric.mem_ball_self hδ⟩
  have hpt : ∀ x : X, ‖H x y - H x y₀ - H' x y₀ (y - y₀)‖ ≤ η * ‖y - y₀‖ := by
    intro x
    let g : E → F := fun z => H x z - H' x y₀ (z - y₀)
    have hgd : ∀ z ∈ t, HasFDerivWithinAt g (H' x z - H' x y₀) t z := fun z hz => by
      have h1 : HasFDerivWithinAt (H x) (H' x z) t z := (hderiv x z hz.1).mono inter_subset_left
      have h2 : HasFDerivWithinAt (fun w => H' x y₀ (w - y₀)) (H' x y₀) t z :=
        ((H' x y₀).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y₀)).hasFDerivWithinAt
      exact h1.sub h2
    have hdiff : DifferentiableOn ℝ g t := fun z hz => (hgd z hz).differentiableWithinAt
    have hnorm : ∀ z ∈ t, ‖fderivWithin ℝ g t z‖ ≤ η := fun z hz => by
      rw [(hgd z hz).fderivWithin (ht_uniq z hz)]
      exact hUH x z (hδU ⟨hz.2, hz.1⟩)
    have hmvt := ht_conv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hnorm hy₀t hyt
    simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmvt
  have happ : (∫ x, H' x y₀ ∂μ) (y - y₀) = ∫ x, H' x y₀ (y - y₀) ∂μ :=
    (ContinuousLinearMap.apply ℝ F (y - y₀)).integral_comp_comm hint' |>.symm
  have hint_app : Integrable (fun x => H' x y₀ (y - y₀)) μ :=
    (ContinuousLinearMap.apply ℝ F (y - y₀)).integrable_comp hint'
  have hs1 : (∫ x, H x y ∂μ) - ∫ x, H x y₀ ∂μ = ∫ x, (H x y - H x y₀) ∂μ :=
    (integral_sub (hint y hy.1) (hint y₀ hy₀)).symm
  have hs2 : (∫ x, (H x y - H x y₀) ∂μ) - ∫ x, H' x y₀ (y - y₀) ∂μ =
      ∫ x, (H x y - H x y₀ - H' x y₀ (y - y₀)) ∂μ :=
    (integral_sub ((hint y hy.1).sub (hint y₀ hy₀)) hint_app).symm
  rw [happ, hs1, hs2]
  calc ‖∫ x, (H x y - H x y₀ - H' x y₀ (y - y₀)) ∂μ‖
      ≤ (η * ‖y - y₀‖) * M :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)
    _ = (η * M) * ‖y - y₀‖ := by ring
    _ ≤ (η * (M + 1)) * ‖y - y₀‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη.le) (norm_nonneg _)
    _ = c * ‖y - y₀‖ := by rw [div_mul_cancel₀ c (by linarith)]

private lemma clm_integral_apply {X E G : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : X → E →L[ℝ] G} (hf : Continuous f) (v : E) :
    (∫ x, f x ∂μ) v = ∫ x, f x v ∂μ :=
  ((ContinuousLinearMap.apply ℝ G v).integral_comp_comm
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

private lemma cmm_integral_apply {X E G : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {k : ℕ} {f : X → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) G}
    (hf : Continuous f) (v : Fin k → E) :
    (∫ x, f x ∂μ) v = ∫ x, f x v ∂μ :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) G v).integral_comp_comm
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

private lemma contDiffOn_param_integral {X E F : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s : Set E} (hconv : Convex ℝ s) (huniq : UniqueDiffOn ℝ s)
    {H : X → E → F}
    (hsmooth : ∀ x : X, ContDiffOn ℝ ∞ (H x) s)
    (hcont : ∀ m : ℕ, ContinuousOn
      (fun p : X × E => iteratedFDerivWithin ℝ m (H p.1) s p.2) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun y => ∫ x, H x y ∂μ) s := by
  have heq : ∀ (m : ℕ), ∀ y ∈ s,
      iteratedFDerivWithin ℝ m (fun z => ∫ x, H x z ∂μ) s y =
        ∫ x, iteratedFDerivWithin ℝ m (H x) s y ∂μ ∧
      HasFDerivWithinAt (fun z => ∫ x, iteratedFDerivWithin ℝ m (H x) s z ∂μ)
        (∫ x, fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s y ∂μ) s y := by
    let eLin : ∀ m : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F ≃ₗᵢ[ℝ]
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) :=
      fun m => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
    have hstep : ∀ (m : ℕ), ∀ y ∈ s,
        HasFDerivWithinAt (fun z => ∫ x, iteratedFDerivWithin ℝ m (H x) s z ∂μ)
          (∫ x, fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s y ∂μ) s y := by
      intro m y hy
      have hfd_eq : ∀ x : X, ∀ z ∈ s,
          fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s z =
            eLin m (iteratedFDerivWithin ℝ (m + 1) (H x) s z) := fun x z _ => by
        ext v w
        change (fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s z v) w =
          iteratedFDerivWithin ℝ (m + 1) (H x) s z (Fin.cons v w)
        rw [iteratedFDerivWithin_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
      have hcont' : ContinuousOn
          (fun p : X × E => fderivWithin ℝ (iteratedFDerivWithin ℝ m (H p.1) s) s p.2)
          (univ ×ˢ s) :=
        ((eLin m).continuous.comp_continuousOn (hcont (m + 1))).congr fun p hp =>
          hfd_eq p.1 p.2 hp.2
      have hder : ∀ x : X, ∀ z ∈ s,
          HasFDerivWithinAt (iteratedFDerivWithin ℝ m (H x) s)
            (fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s z) s z := fun x z hz => by
        have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (H x) s := hsmooth x
        have hdiff := ((contDiffOn_iff_continuousOn_differentiableOn huniq).mp hcd).2 m
          (WithTop.coe_lt_top m)
        exact (hdiff z hz).hasFDerivWithinAt
      exact hasFDerivWithinAt_param_integral μ hconv huniq (hcont m) hcont' hder hy
    intro m
    induction m with
    | zero =>
      intro y hy
      refine ⟨?_, hstep 0 y hy⟩
      ext v
      have h0 : iteratedFDerivWithin ℝ 0 (fun z => ∫ x, H x z ∂μ) s y v =
          ∫ x, H x y ∂μ := iteratedFDerivWithin_zero_apply _
      rw [h0]
      have hint : Integrable (fun x => iteratedFDerivWithin ℝ 0 (H x) s y) μ :=
        ((hcont 0).comp_continuous (continuous_id.prodMk continuous_const)
          fun x => ⟨mem_univ x, hy⟩).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F v).integral_comp_comm
        hint
      simpa using hev
    | succ m ih =>
      intro y hy
      refine ⟨?_, hstep (m + 1) y hy⟩
      have hcongr : EqOn (iteratedFDerivWithin ℝ m (fun z => ∫ x, H x z ∂μ) s)
          (fun z => ∫ x, iteratedFDerivWithin ℝ m (H x) s z ∂μ) s := fun z hz => (ih z hz).1
      have hfd : fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun z => ∫ x, H x z ∂μ) s) s y =
          ∫ x, fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s y ∂μ :=
        ((ih y hy).2.congr hcongr (hcongr hy)).fderivWithin (huniq y hy)
      rw [iteratedFDerivWithin_succ_eq_comp_left]
      simp only [Function.comp_apply, hfd]
      have hfc_m1 : Continuous (fun x => iteratedFDerivWithin ℝ (m + 1) (H x) s y) :=
        (hcont (m + 1)).comp_continuous (continuous_id.prodMk continuous_const)
          fun x => ⟨mem_univ x, hy⟩
      have hfc_fd : Continuous
          (fun x => fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s y) := by
        have : (fun x => fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s y) =
            fun x => eLin m (iteratedFDerivWithin ℝ (m + 1) (H x) s y) := by
          ext x v w
          change (fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s y v) w =
            iteratedFDerivWithin ℝ (m + 1) (H x) s y (Fin.cons v w)
          rw [iteratedFDerivWithin_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
        rw [this]
        exact (eLin m).continuous.comp hfc_m1
      ext v
      have hfc_fd0 : Continuous
          (fun x => fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s y (v 0)) :=
        (continuous_eval_const (v 0)).comp hfc_fd
      change ((∫ x, fderivWithin ℝ (iteratedFDerivWithin ℝ m (H x) s) s y ∂μ) (v 0))
          (Fin.tail v) = (∫ x, iteratedFDerivWithin ℝ (m + 1) (H x) s y ∂μ) v
      rw [clm_integral_apply μ hfc_fd (v 0), cmm_integral_apply μ hfc_fd0 (Fin.tail v),
        cmm_integral_apply μ hfc_m1 v]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact (iteratedFDerivWithin_succ_apply_left (m := v)).symm
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∫ x, H x y ∂μ) s
  rw [contDiffOn_iff_continuousOn_differentiableOn huniq]
  refine ⟨fun m _ => ?_, fun m _ => ?_⟩
  · exact (continuousOn_param_integral μ (hcont m)).congr fun y hy => (heq m y hy).1
  · intro y hy
    exact ((heq m y hy).2.congr (fun z hz => (heq m z hz).1)
      (heq m y hy).1).differentiableWithinAt

/-- Partial `y`-iterated derivatives of a jointly smooth function on `u ×ˢ s` (with `u` open and
`s` having unique differentials) are jointly continuous on `u ×ˢ s`. -/
private lemma continuousOn_iteratedFDerivWithin_snd {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Set E₁} (hu : IsOpen u) {s : Set E₂} (huniq : UniqueDiffOn ℝ s)
    {Φ : E₁ × E₂ → F} (hΦ : ContDiffOn ℝ ∞ Φ (u ×ˢ s)) (m : ℕ) :
    ContinuousOn (fun p : E₁ × E₂ => iteratedFDerivWithin ℝ m (fun y => Φ (p.1, y)) s p.2)
      (u ×ˢ s) := by
  have hpu : UniqueDiffOn ℝ (u ×ˢ s) := hu.uniqueDiffOn.prod huniq
  let inr : E₂ →L[ℝ] E₁ × E₂ := ContinuousLinearMap.inr ℝ E₁ E₂
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) Φ (u ×ˢ s) := hΦ
  have hΦ_diff := ((contDiffOn_iff_continuousOn_differentiableOn hpu).mp hcd).2
  have heq : ∀ (k : ℕ), ∀ p ∈ u ×ˢ s,
      iteratedFDerivWithin ℝ k (fun y => Φ (p.1, y)) s p.2 =
        (iteratedFDerivWithin ℝ k Φ (u ×ˢ s) p).compContinuousLinearMap fun _ => inr := by
    intro k
    induction k with
    | zero =>
      intro p _
      ext v
      simp [iteratedFDerivWithin_zero_apply]
    | succ k ih =>
      intro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
      let postK : ContinuousMultilinearMap ℝ (fun _ : Fin k => E₁ × E₂) F →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k => E₂) F :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inr)
      have hcongr : EqOn (iteratedFDerivWithin ℝ k (fun y => Φ (x₀, y)) s)
          (fun y => postK (iteratedFDerivWithin ℝ k Φ (u ×ˢ s) (x₀, y))) s :=
        fun y hy => ih (x₀, y) ⟨hx₀, hy⟩
      have hg_der : HasFDerivWithinAt (fun y : E₂ => (x₀, y)) inr s y₀ :=
        ((hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀)).hasFDerivWithinAt
      have hF_der : HasFDerivWithinAt (iteratedFDerivWithin ℝ k Φ (u ×ˢ s))
          (fderivWithin ℝ (iteratedFDerivWithin ℝ k Φ (u ×ˢ s)) (u ×ˢ s) (x₀, y₀))
          (u ×ˢ s) (x₀, y₀) :=
        (hΦ_diff k (WithTop.coe_lt_top k) (x₀, y₀) ⟨hx₀, hy₀⟩).hasFDerivWithinAt
      have hcomp_der : HasFDerivWithinAt
          (iteratedFDerivWithin ℝ k (fun y => Φ (x₀, y)) s)
          (postK.comp ((fderivWithin ℝ (iteratedFDerivWithin ℝ k Φ (u ×ˢ s))
            (u ×ˢ s) (x₀, y₀)).comp inr)) s y₀ :=
        (postK.hasFDerivAt.comp_hasFDerivWithinAt y₀
          (hF_der.comp y₀ hg_der fun y hy => ⟨hx₀, hy⟩)).congr hcongr (hcongr hy₀)
      have hfd := hcomp_der.fderivWithin (huniq y₀ hy₀)
      ext v
      rw [iteratedFDerivWithin_succ_apply_left, hfd]
      simp only [ContinuousLinearMap.comp_apply, postK,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      exact (iteratedFDerivWithin_succ_apply_left (m := fun i => inr (v i))).symm
  have hc := ((contDiffOn_iff_continuousOn_differentiableOn hpu).mp hcd).1 m le_top
  let post : ContinuousMultilinearMap ℝ (fun _ : Fin m => E₁ × E₂) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => E₂) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inr)
  exact (post.continuous.comp_continuousOn hc).congr fun p hp => heq m p hp

/-- Smoothness of a parametric integral `z ↦ ∫ x, H x z ∂μ` from a manifold (possibly with corners)
`M` into a finite-dimensional real normed space `F`, when `(x, z) ↦ H x z` is jointly `C^∞` on
`X × M` for a compact smooth manifold `X`. -/
private lemma contMDiff_param_integral {dX nM : ℕ} {X M F : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    [ChartedSpace (EuclideanSpace ℝ (Fin dX)) X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dX)) ∞ X]
    {HM : Type*} [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin nM)) HM)
    (hconv_IM : Convex ℝ (range IM))
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : X → M → F}
    (hH : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin dX)).prod IM) 𝓘(ℝ, F) ∞
      (fun p : X × M => H p.1 p.2)) :
    ContMDiff IM 𝓘(ℝ, F) ∞ (fun z : M => ∫ x, H x z ∂μ) := by
  intro z₀
  let eM := chartAt HM z₀
  have hz₀ : z₀ ∈ eM.source := mem_chart_source HM z₀
  let Ω : Set (EuclideanSpace ℝ (Fin nM)) := IM.symm ⁻¹' eM.target
  have hΩ_open : IsOpen Ω := eM.open_target.preimage IM.continuous_symm
  have hy₀_mem : IM (eM z₀) ∈ Ω := by
    change IM.symm (IM (eM z₀)) ∈ eM.target
    rw [IM.left_inv]; exact eM.map_source hz₀
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ_open (IM (eM z₀)) hy₀_mem
  let s : Set (EuclideanSpace ℝ (Fin nM)) := range IM ∩ Metric.ball (IM (eM z₀)) r
  have hs_conv : Convex ℝ s := hconv_IM.inter (convex_ball _ r)
  have hs_uniq : UniqueDiffOn ℝ s := IM.uniqueDiffOn.inter Metric.isOpen_ball
  have hs_sub : s ⊆ (extChartAt IM z₀).target := by
    rintro y ⟨hyr_im, hyr⟩
    rw [extChartAt_target]
    exact ⟨hrΩ hyr, hyr_im⟩
  let gLoc : X → EuclideanSpace ℝ (Fin nM) → F := fun x y => H x (eM.symm (IM.symm y))
  have hsymm_mdiff : ∀ y ∈ s,
      ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin nM)) IM ∞
        (fun w => eM.symm (IM.symm w)) s y := fun y hy =>
    ((contMDiffOn_extChartAt_symm (I := IM) z₀) y (hs_sub hy)).mono hs_sub
  have hg_smooth : ∀ x : X, ContDiffOn ℝ ∞ (gLoc x) s := by
    intro x y hy
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin nM))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin dX)).prod IM) ∞
        (fun w => (x, eM.symm (IM.symm w))) s y :=
      contMDiffWithinAt_const.prodMk (hsymm_mdiff y hy)
    have h2 : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin dX)).prod IM) 𝓘(ℝ, F) ∞
        (fun p : X × M => H p.1 p.2) (x, eM.symm (IM.symm y)) := hH _
    exact (h2.comp_contMDiffWithinAt y h1).contDiffWithinAt
  have hg_cont : ∀ m : ℕ, ContinuousOn
      (fun p : X × EuclideanSpace ℝ (Fin nM) => iteratedFDerivWithin ℝ m (gLoc p.1) s p.2)
      (univ ×ˢ s) := by
    intro m ⟨x₀, y₀⟩ ⟨_, hy₀s⟩
    let eX := chartAt (EuclideanSpace ℝ (Fin dX)) x₀
    have hx₀ : x₀ ∈ eX.source := mem_chart_source _ x₀
    let u : Set (EuclideanSpace ℝ (Fin dX)) := eX.target
    have hu_open : IsOpen u := eX.open_target
    let Φ : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin nM) → F :=
      fun q => gLoc (eX.symm q.1) q.2
    have hΦ : ContDiffOn ℝ ∞ Φ (u ×ˢ s) := by
      rintro ⟨w, y⟩ ⟨hw, hy⟩
      have hwX : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dX))
          𝓘(ℝ, EuclideanSpace ℝ (Fin dX)) ∞ eX.symm u w :=
        contMDiffOn_chart_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin dX))) (x := x₀) w
          (by simpa using hw)
      let EP := EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin nM)
      have hp1 : ContMDiffWithinAt 𝓘(ℝ, EP) 𝓘(ℝ, EuclideanSpace ℝ (Fin dX)) ∞
          Prod.fst (u ×ˢ s) (w, y) := contDiff_fst.contDiffWithinAt.contMDiffWithinAt
      have hp2 : ContMDiffWithinAt 𝓘(ℝ, EP) 𝓘(ℝ, EuclideanSpace ℝ (Fin nM)) ∞
          Prod.snd (u ×ˢ s) (w, y) := contDiff_snd.contDiffWithinAt.contMDiffWithinAt
      have h1 : ContMDiffWithinAt 𝓘(ℝ, EP) (𝓘(ℝ, EuclideanSpace ℝ (Fin dX)).prod IM) ∞
          (fun q : EP => (eX.symm q.1, eM.symm (IM.symm q.2))) (u ×ˢ s) (w, y) :=
        (ContMDiffWithinAt.comp (t := u) (w, y) hwX hp1 (fun q hq => hq.1)).prodMk
          (ContMDiffWithinAt.comp (t := s) (w, y) (hsymm_mdiff y hy) hp2 (fun q hq => hq.2))
      exact ((hH (eX.symm w, eM.symm (IM.symm y))).comp_contMDiffWithinAt (w, y)
        h1).contDiffWithinAt
    have hcΦ := continuousOn_iteratedFDerivWithin_snd hu_open hs_uniq hΦ m
    have hmap_cont : ContinuousWithinAt
        (fun p : X × EuclideanSpace ℝ (Fin nM) => (eX p.1, p.2))
        (eX.source ×ˢ s) (x₀, y₀) :=
      ((eX.continuousAt hx₀).continuousWithinAt.comp continuousWithinAt_fst
        fun p hp => hp.1).prodMk continuousWithinAt_snd
    have hmap_to : MapsTo (fun p : X × EuclideanSpace ℝ (Fin nM) => (eX p.1, p.2))
        (eX.source ×ˢ s) (u ×ˢ s) := fun p hp => ⟨eX.map_source hp.1, hp.2⟩
    have hc_sub : ContinuousWithinAt
        (fun p : X × EuclideanSpace ℝ (Fin nM) => iteratedFDerivWithin ℝ m (gLoc p.1) s p.2)
        (eX.source ×ˢ s) (x₀, y₀) :=
      cwa_comp_congr (hcΦ (eX x₀, y₀) ⟨eX.map_source hx₀, hy₀s⟩) hmap_cont hmap_to
        (fun p hp => by dsimp only [Φ]; rw [eX.left_inv hp.1])
        (by dsimp only [Φ]; rw [eX.left_inv hx₀])
    exact hc_sub.mono_of_mem_nhdsWithin (nhdsWithin_prod_mem (eX.open_source.mem_nhds hx₀))
  have hint_cd : ContDiffOn ℝ ∞ (fun y => ∫ x, gLoc x y ∂μ) s :=
    contDiffOn_param_integral μ hs_conv hs_uniq hg_smooth hg_cont
  let W : Set M := eM.source ∩ (fun z => IM (eM z)) ⁻¹' Metric.ball (IM (eM z₀)) r
  have hW_open : IsOpen W :=
    (IM.continuous.comp_continuousOn eM.continuousOn).isOpen_inter_preimage
      eM.open_source Metric.isOpen_ball
  have hz₀W : z₀ ∈ W := ⟨hz₀, Metric.mem_ball_self hr⟩
  have hchart_mdiff : ContMDiffWithinAt IM 𝓘(ℝ, EuclideanSpace ℝ (Fin nM)) ∞
      (fun z => IM (eM z)) W z₀ :=
    (contMDiffAt_iff_target.mp (contMDiffOn_chart (I := IM) (x := z₀) |>.contMDiffAt
      (eM.open_source.mem_nhds hz₀))).2.contMDiffWithinAt
  have hmaps_W : MapsTo (fun z => IM (eM z)) W s := fun z hz => ⟨mem_range_self _, hz.2⟩
  have hint_mdiff : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin nM)) 𝓘(ℝ, F) ∞
      (fun y => ∫ x, gLoc x y ∂μ) s (IM (eM z₀)) :=
    (hint_cd (IM (eM z₀)) (hmaps_W hz₀W)).contMDiffWithinAt
  have hcomp : ContMDiffWithinAt IM 𝓘(ℝ, F) ∞ (fun z : M => ∫ x, H x z ∂μ) W z₀ :=
    (ContMDiffWithinAt.comp (t := s) z₀ hint_mdiff hchart_mdiff hmaps_W).congr
      (fun z hz => by
        dsimp only [Function.comp_apply, gLoc]
        simp_rw [IM.left_inv, eM.left_inv hz.1])
      (by
        dsimp only [Function.comp_apply, gLoc]
        simp_rw [IM.left_inv, eM.left_inv hz₀])
  exact hcomp.contMDiffAt (hW_open.mem_nhds hz₀W)

/-! ### 2. Spectral truncation of compact positive self-adjoint operators on real Hilbert spaces -/

private lemma psd_opNorm_le_of_quad_le {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (T : ℋ →L[ℝ] ℋ) (hsym : ∀ x y, @inner ℝ ℋ _ (T x) y = @inner ℝ ℋ _ x (T y))
    (hpos : ∀ x, 0 ≤ @inner ℝ ℋ _ (T x) x) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ x, ‖x‖ ≤ 1 → @inner ℝ ℋ _ (T x) x ≤ M) :
    ‖T‖ ≤ M := by
  have hscale : ∀ x : ℋ, @inner ℝ ℋ _ (T x) x ≤ M * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hq := hquad _ h1
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hq
      have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg ‖x‖)
      have hinv : ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * @inner ℝ ℋ _ (T x) x)) =
          @inner ℝ ℋ _ (T x) x := by field_simp [hn.ne']
      rw [hinv] at hmul
      linarith
  refine ContinuousLinearMap.opNorm_le_bound T hM fun x => ?_
  by_cases hTx : T x = 0
  · simp [hTx, mul_nonneg hM (norm_nonneg x)]
  · by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnT : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
      let u : ℋ := ‖x‖⁻¹ • x
      let v : ℋ := ‖T x‖⁻¹ • T x
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnx.ne']
      have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hnT.ne']
      have hpol : 4 * @inner ℝ ℋ _ (T u) v =
          @inner ℝ ℋ _ (T (u + v)) (u + v) - @inner ℝ ℋ _ (T (u - v)) (u - v) := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right]
        have hvu : @inner ℝ ℋ _ (T v) u = @inner ℝ ℋ _ (T u) v := by
          rw [hsym v u, real_inner_comm]
        linarith
      have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
        have := parallelogram_law_with_norm ℝ u v
        rw [hu, hv] at this; nlinarith
      have h4 : 4 * @inner ℝ ℋ _ (T u) v ≤ 4 * M := by
        have h1 := hscale (u + v)
        have h2 : 0 ≤ @inner ℝ ℋ _ (T (u - v)) (u - v) := hpos (u - v)
        have h3 : ‖u + v‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg ‖u - v‖]
        nlinarith
      have huv : @inner ℝ ℋ _ (T u) v = ‖T x‖ / ‖x‖ := by
        simp only [u, v, map_smul, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hnx.ne', hnT.ne']
      have hle : ‖T x‖ / ‖x‖ ≤ M := by linarith
      exact (div_le_iff₀ hnx).mp hle

private lemma psd_exists_top_eigenvector {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (T : ℋ →L[ℝ] ℋ) (hsym : ∀ x y, @inner ℝ ℋ _ (T x) y = @inner ℝ ℋ _ x (T y))
    (hpos : ∀ x, 0 ≤ @inner ℝ ℋ _ (T x) x)
    (hcomp : ∀ u : ℕ → ℋ, (∀ k, ‖u k‖ ≤ 1) →
      ∃ y : ℋ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun k => T (u (σ k))) atTop (𝓝 y))
    {S : Submodule ℝ ℋ} (hS_closed : IsClosed (S : Set ℋ))
    (hS_inv : ∀ x ∈ S, T x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hbig : ∃ w ∈ S, δ * ‖w‖ < ‖T w‖) :
    ∃ (lam : ℝ) (v : ℋ), δ < lam ∧ v ∈ S ∧ ‖v‖ = 1 ∧ T v = lam • v := by
  let Ts : S →L[ℝ] S :=
    { toLinearMap :=
        { toFun := fun x => ⟨T x.1, hS_inv x.1 x.2⟩
          map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
      cont := (T.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hTs_sym : ∀ x y : S, @inner ℝ S _ (Ts x) y = @inner ℝ S _ x (Ts y) :=
    fun x y => hsym x.1 y.1
  have hTs_pos : ∀ x : S, 0 ≤ @inner ℝ S _ (Ts x) x := fun x => hpos x.1
  let lam : ℝ := ‖Ts‖
  have hlam_gt : δ < lam := by
    obtain ⟨w, hwS, hlt⟩ := hbig
    have hle : ‖Ts ⟨w, hwS⟩‖ ≤ lam * ‖(⟨w, hwS⟩ : S)‖ := Ts.le_opNorm ⟨w, hwS⟩
    have hw_pos : 0 < ‖w‖ := by
      by_contra h0
      have hwe : w = 0 := norm_le_zero_iff.mp (le_of_not_gt h0)
      simp [hwe] at hlt
    exact lt_of_mul_lt_mul_right (hlt.trans_le hle) hw_pos.le
  have hlam_pos : 0 < lam := hδ.trans hlam_gt
  have hex_seq : ∀ k : ℕ, ∃ x : S, ‖x‖ ≤ 1 ∧ lam - 1 / ((k : ℝ) + 1) < @inner ℝ S _ (Ts x) x := by
    intro k
    by_contra hall
    push Not at hall
    let M : ℝ := max 0 (lam - 1 / ((k : ℝ) + 1))
    have hle := psd_opNorm_le_of_quad_le Ts hTs_sym hTs_pos (le_max_left _ _)
      fun x hx => (hall x hx).trans (le_max_right _ _)
    have hpos_inv : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rcases max_choice 0 (lam - 1 / ((k : ℝ) + 1)) with hM | hM <;>
      (have hle' : lam ≤ max 0 (lam - 1 / ((k : ℝ) + 1)) := hle; rw [hM] at hle'; linarith)
  choose u hu_norm hu_quad using hex_seq
  obtain ⟨y, σ, hσ, hy⟩ := hcomp (fun k => (u k).1) hu_norm
  have hyS : y ∈ S := hS_closed.mem_of_tendsto hy
    (Eventually.of_forall fun k => hS_inv _ (u (σ k)).2)
  have hquad_tend : Tendsto (fun k => @inner ℝ ℋ _ (T (u (σ k)).1) (u (σ k)).1)
      atTop (𝓝 lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun k => (hu_quad (σ k)).le)
      (Eventually.of_forall fun k => ?_)
    · have h0 : Tendsto (fun k : ℕ => 1 / (((σ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
      simpa using tendsto_const_nhds.sub h0
    · calc @inner ℝ ℋ _ (T (u (σ k)).1) (u (σ k)).1
          = @inner ℝ S _ (Ts (u (σ k))) (u (σ k)) := rfl
        _ ≤ ‖Ts (u (σ k))‖ * ‖u (σ k)‖ := real_inner_le_norm _ _
        _ ≤ (lam * ‖u (σ k)‖) * ‖u (σ k)‖ :=
            mul_le_mul_of_nonneg_right (Ts.le_opNorm _) (norm_nonneg _)
        _ = lam * ‖u (σ k)‖ ^ 2 := by ring
        _ ≤ lam * 1 := mul_le_mul_of_nonneg_left
            (by nlinarith [hu_norm (σ k), norm_nonneg (u (σ k))]) hlam_pos.le
        _ = lam := mul_one lam
  have hdiff_sq : ∀ k : ℕ,
      ‖T (u (σ k)).1 - lam • (u (σ k)).1‖ ^ 2 ≤
        2 * lam * (lam - @inner ℝ ℋ _ (T (u (σ k)).1) (u (σ k)).1) := by
    intro k
    have hn1 : ‖u (σ k)‖ ≤ 1 := hu_norm (σ k)
    have hnT : ‖T (u (σ k)).1‖ ≤ lam := by
      calc ‖T (u (σ k)).1‖ = ‖Ts (u (σ k))‖ := rfl
        _ ≤ lam * ‖u (σ k)‖ := Ts.le_opNorm _
        _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hn1 hlam_pos.le
        _ = lam := mul_one lam
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlam_pos.le, real_inner_smul_right]
    have hT2 : ‖T (u (σ k)).1‖ ^ 2 ≤ lam ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (T (u (σ k)).1)]) hnT
    have hu2 : (lam * ‖(u (σ k)).1‖) ^ 2 ≤ lam ^ 2 := by
      have hn1' : ‖(u (σ k)).1‖ ≤ 1 := hn1
      have : ‖(u (σ k)).1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u (σ k)).1]
      nlinarith [sq_nonneg lam]
    nlinarith
  have hdiff_zero : Tendsto (fun k => ‖T (u (σ k)).1 - lam • (u (σ k)).1‖) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k => ‖T (u (σ k)).1 - lam • (u (σ k)).1‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) hdiff_sq ?_
      have hsub : Tendsto (fun k => lam - @inner ℝ ℋ _ (T (u (σ k)).1) (u (σ k)).1)
          atTop (𝓝 (lam - lam)) := tendsto_const_nhds.sub hquad_tend
      simpa [sub_self] using hsub.const_mul (2 * lam)
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simp only [Real.sqrt_zero] at hrt
    exact hrt.congr fun k => Real.sqrt_sq (norm_nonneg _)
  let v : ℋ := lam⁻¹ • y
  have hvS : v ∈ S := S.smul_mem lam⁻¹ hyS
  have hu_tend : Tendsto (fun k => (u (σ k)).1) atTop (𝓝 v) := by
    have hlamu : Tendsto (fun k => lam • (u (σ k)).1) atTop (𝓝 y) := by
      have hsub := hy.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero)
      simpa using hsub
    have hsm := hlamu.const_smul lam⁻¹
    simpa [v, smul_smul, inv_mul_cancel₀ hlam_pos.ne'] using hsm
  have hTv : T v = lam • v := by
    have h1 : Tendsto (fun k => T (u (σ k)).1) atTop (𝓝 (T v)) :=
      (T.continuous.tendsto v).comp hu_tend
    have heq : T v = y := tendsto_nhds_unique h1 hy
    simp [v, heq, smul_smul, mul_inv_cancel₀ hlam_pos.ne']
  have hvn : ‖v‖ = 1 := by
    have h1 : Tendsto (fun k => @inner ℝ ℋ _ (T (u (σ k)).1) (u (σ k)).1)
        atTop (𝓝 (@inner ℝ ℋ _ (T v) v)) :=
      Filter.Tendsto.inner ((T.continuous.tendsto v).comp hu_tend) hu_tend
    have heq : @inner ℝ ℋ _ (T v) v = lam := tendsto_nhds_unique h1 hquad_tend
    rw [hTv, real_inner_smul_left, real_inner_self_eq_norm_sq] at heq
    have hsq : ‖v‖ ^ 2 = 1 := mul_left_cancel₀ hlam_pos.ne' (by linarith)
    nlinarith [norm_nonneg v]
  exact ⟨lam, v, hlam_gt, hvS, hvn, hTv⟩

private lemma eigenspace_finiteDimensional {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (T : ℋ →L[ℝ] ℋ)
    (hcomp : ∀ u : ℕ → ℋ, (∀ k, ‖u k‖ ≤ 1) →
      ∃ y : ℋ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun k => T (u (σ k))) atTop (𝓝 y))
    {lam : ℝ} (hlam : 0 < lam) :
    FiniteDimensional ℝ (LinearMap.ker (T.toLinearMap - lam • LinearMap.id)) := by
  let E := LinearMap.ker (T.toLinearMap - lam • LinearMap.id)
  have hTv : ∀ x ∈ E, T x = lam • x := fun x hx =>
    sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  by_contra hinf
  have hstep : ∀ (F : Finset ℋ), (∀ x ∈ F, x ∈ E) →
      ∃ v ∈ E, ‖v‖ = 1 ∧ ∀ x ∈ F, @inner ℝ ℋ _ x v = 0 := by
    intro F hFE
    let W : Submodule ℝ ℋ := Submodule.span ℝ (F : Set ℋ)
    have hW_fd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ F.finite_toSet
    have hnot : ¬ (E ≤ W) := fun hle =>
      hinf (Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle))
    obtain ⟨z, hzE, hzW⟩ := SetLike.not_le_iff_exists.mp hnot
    let p : ℋ := W.starProjection z
    have hpW : p ∈ W := W.starProjection_apply_mem z
    have hsub_ne : z - p ≠ 0 := fun h0 => hzW (sub_eq_zero.mp h0 ▸ hpW)
    have hpE : p ∈ E := by
      have hsubW : W ≤ E := Submodule.span_le.mpr hFE
      exact hsubW hpW
    have hwE : z - p ∈ E := E.sub_mem hzE hpE
    have horth : ∀ x ∈ W, @inner ℝ ℋ _ x (z - p) = 0 := fun x hx => by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' W (z - p)).mp (W.sub_starProjection_mem_orthogonal z) x hx
    let v : ℋ := ‖z - p‖⁻¹ • (z - p)
    have hn : 0 < ‖z - p‖ := norm_pos_iff.mpr hsub_ne
    refine ⟨v, E.smul_mem _ hwE, by simp [v, norm_smul, inv_mul_cancel₀ hn.ne'], fun x hx => ?_⟩
    rw [real_inner_smul_right, horth x (Submodule.subset_span hx), mul_zero]
  -- Build orthonormal sequence by recursion on lists
  let build : (k : ℕ) → { L : List ℋ // L.length = k ∧ (∀ x ∈ L, x ∈ E ∧ ‖x‖ = 1) ∧
      L.Pairwise (fun x y => @inner ℝ ℋ _ x y = 0) } :=
    Nat.rec ⟨[], rfl, by simp, List.Pairwise.nil⟩ fun k ih =>
      let F : Finset ℋ := ih.1.toFinset
      have hFE : ∀ x ∈ F, x ∈ E := fun x hx => (ih.2.2.1 x (List.mem_toFinset.mp hx)).1
      let h := hstep F hFE
      let v := h.choose
      have hv := h.choose_spec
      ⟨v :: ih.1, by simp [ih.2.1],
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxm
          · exact ⟨hv.1, hv.2.1⟩
          · exact ih.2.2.1 x hxm,
        List.pairwise_cons.mpr ⟨fun x hx => by
          rw [real_inner_comm]; exact hv.2.2 x (List.mem_toFinset.mpr hx), ih.2.2.2⟩⟩
  let u : ℕ → ℋ := fun k => (build (k + 1)).1.head (by
    intro hnil; have := (build (k + 1)).2.1; simp [hnil] at this)
  have hu_mem : ∀ j k, j < k → u j ∈ (build k).1 := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ m ihm =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · exact List.mem_cons_of_mem _ (ihm hlt)
      · exact List.head_mem _
  have huE : ∀ k, u k ∈ E ∧ ‖u k‖ = 1 := fun k =>
    (build (k + 1)).2.2.1 (u k) (List.head_mem _)
  have hu_orth : ∀ j k, j < k → @inner ℝ ℋ _ (u j) (u k) = 0 := fun j k hjk => by
    have hpw := (List.pairwise_cons.mp (build (k + 1)).2.2.2).1
    rw [real_inner_comm]
    exact hpw (u j) (hu_mem j k hjk)
  obtain ⟨y, σ, hσ, hy⟩ := hcomp u (fun k => (huE k).2.le)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq lam hlam
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hdist : lam ^ 2 < dist (T (u (σ N))) (T (u (σ (N + 1)))) ^ 2 := by
    rw [dist_eq_norm, hTv _ (huE (σ N)).1, hTv _ (huE (σ (N + 1))).1,
      norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hlam.le,
      (huE (σ N)).2, (huE (σ (N + 1))).2, mul_one, real_inner_smul_left,
      real_inner_smul_right, hu_orth _ _ (hσ (Nat.lt_succ_self N)), mul_zero, mul_zero]
    nlinarith [sq_pos_of_pos hlam]
  nlinarith [dist_nonneg (x := T (u (σ N))) (y := T (u (σ (N + 1))))]

private lemma submodule_biSup_ind {M ι : Type*} [AddCommGroup M] [Module ℝ M]
    (Λ : Finset ι) (E : ι → Submodule ℝ M) {P : M → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmem : ∀ i ∈ Λ, ∀ x ∈ E i, P x) {z : M} (hz : z ∈ ⨆ i ∈ Λ, E i) : P z := by
  induction Λ using Finset.induction_on generalizing z with
  | empty =>
    have : z = 0 := by simpa using hz
    exact this ▸ h0
  | insert a s _ ih =>
    have hsup : z ∈ E a ⊔ (⨆ i ∈ s, E i) := by
      have heq : (⨆ i ∈ insert a s, E i) = E a ⊔ (⨆ i ∈ s, E i) := by simp [iSup_or, iSup_sup_eq]
      rwa [heq] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hsup
    exact hadd x y (hmem a (Finset.mem_insert_self a s) x hx)
      (ih (fun i hi => hmem i (Finset.mem_insert_of_mem hi)) hy)

private lemma compact_psd_spectral_truncation {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (T : ℋ →L[ℝ] ℋ) (hsym : ∀ x y, @inner ℝ ℋ _ (T x) y = @inner ℝ ℋ _ x (T y))
    (hpos : ∀ x, 0 ≤ @inner ℝ ℋ _ (T x) x)
    (hcomp : ∀ u : ℕ → ℋ, (∀ k, ‖u k‖ ≤ 1) →
      ∃ y : ℋ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun k => T (u (σ k))) atTop (𝓝 y))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Λ : Finset ℝ, (∀ lam ∈ Λ, δ < lam) ∧
      let V : Submodule ℝ ℋ := ⨆ lam ∈ Λ, LinearMap.ker (T.toLinearMap - lam • LinearMap.id)
      FiniteDimensional ℝ V ∧
      (∀ w ∈ Vᗮ, ‖T w‖ ≤ δ * ‖w‖) := by
  let E : ℝ → Submodule ℝ ℋ := fun lam => LinearMap.ker (T.toLinearMap - lam • LinearMap.id)
  have hE_fd : ∀ lam : ℝ, δ < lam → FiniteDimensional ℝ (E lam) :=
    fun lam hlam => eigenspace_finiteDimensional T hcomp (hδ.trans hlam)
  have hV_fd : ∀ Λ : Finset ℝ, (∀ lam ∈ Λ, δ < lam) →
      FiniteDimensional ℝ (⨆ lam ∈ Λ, E lam : Submodule ℝ ℋ) := by
    intro Λ
    refine Finset.induction_on Λ ?_ (fun a s _ ih hall => ?_)
    · have hbot : (⨆ lam ∈ (∅ : Finset ℝ), E lam : Submodule ℝ ℋ) = ⊥ := by simp
      rw [hbot]; infer_instance
    · have hins : (⨆ lam ∈ insert a s, E lam : Submodule ℝ ℋ) =
          E a ⊔ (⨆ lam ∈ s, E lam) := by simp [iSup_or, iSup_sup_eq]
      rw [hins]
      have _ : FiniteDimensional ℝ (E a) := hE_fd a (hall a (Finset.mem_insert_self a s))
      have _ : FiniteDimensional ℝ (⨆ lam ∈ s, E lam : Submodule ℝ ℋ) :=
        ih (fun lam hl => hall lam (Finset.mem_insert_of_mem hl))
      infer_instance
  have hperp_inv : ∀ Λ : Finset ℝ, ∀ x ∈ (⨆ lam ∈ Λ, E lam)ᗮ, T x ∈ (⨆ lam ∈ Λ, E lam)ᗮ := by
    intro Λ x hx
    rw [Submodule.mem_orthogonal'] at hx ⊢
    intro y hy
    rw [hsym]
    refine hx (T y) ?_
    have hinv : ∀ z ∈ (⨆ lam ∈ Λ, E lam), T z ∈ (⨆ lam ∈ Λ, E lam) := by
      intro z hz
      refine submodule_biSup_ind Λ E (P := fun z' => T z' ∈ ⨆ μ ∈ Λ, E μ) (by simp)
        (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun lam hmem z' hzE => ?_) hz
      have hTz : T z' = lam • z' := sub_eq_zero.mp (LinearMap.mem_ker.mp hzE)
      rw [hTz]
      exact Submodule.smul_mem _ lam (le_biSup E hmem hzE)
    exact hinv y hy
  by_contra hno
  have hnext : ∀ (Λ : Finset ℝ), (∀ lam ∈ Λ, δ < lam) →
      ∃ (lam : ℝ) (v : ℋ), δ < lam ∧ v ∈ (⨆ μ ∈ Λ, E μ)ᗮ ∧ ‖v‖ = 1 ∧ T v = lam • v := by
    intro Λ hΛ
    have hex : ∃ w ∈ (⨆ μ ∈ Λ, E μ)ᗮ, δ * ‖w‖ < ‖T w‖ := by
      by_contra hall; push Not at hall
      exact hno ⟨Λ, hΛ, hV_fd Λ hΛ, hall⟩
    obtain ⟨w, hw, hgt⟩ := hex
    exact psd_exists_top_eigenvector T hsym hpos hcomp
      (Submodule.isClosed_orthogonal _) (hperp_inv Λ) hδ ⟨w, hw, hgt⟩
  let step : (k : ℕ) → { p : Finset ℝ × List (ℝ × ℋ) //
      p.2.length = k ∧ (∀ lam ∈ p.1, δ < lam) ∧
      (∀ q ∈ p.2, q.1 ∈ p.1 ∧ δ < q.1 ∧ ‖q.2‖ = 1 ∧ T q.2 = q.1 • q.2) ∧
      p.2.Pairwise (fun q₁ q₂ => @inner ℝ ℋ _ q₁.2 q₂.2 = 0) } :=
    Nat.rec ⟨(∅, []), rfl, by simp, by simp, List.Pairwise.nil⟩ fun k ih =>
      let h := hnext ih.1.1 ih.2.2.1
      let lam := h.choose
      let v := h.choose_spec.choose
      have hv := h.choose_spec.choose_spec
      ⟨(insert lam ih.1.1, (lam, v) :: ih.1.2),
        by simp [ih.2.1],
        fun μ hμ => by
          rcases Finset.mem_insert.mp hμ with rfl | hm
          · exact hv.1
          · exact ih.2.2.1 μ hm,
        fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hm
          · exact ⟨Finset.mem_insert_self _ _, hv.1, hv.2.2.1, hv.2.2.2⟩
          · obtain ⟨h1, h2, h3, h4⟩ := ih.2.2.2.1 q hm
            exact ⟨Finset.mem_insert_of_mem h1, h2, h3, h4⟩,
        List.pairwise_cons.mpr ⟨fun q hq => by
          obtain ⟨hq1, _, _, hq4⟩ := ih.2.2.2.1 q hq
          have hqE : q.2 ∈ E q.1 := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hq4)
          have hqV : q.2 ∈ (⨆ μ ∈ ih.1.1, E μ) := le_biSup E hq1 hqE
          exact (Submodule.mem_orthogonal' _ v).mp hv.2.1 q.2 hqV,
          ih.2.2.2.2⟩⟩
  let pair : ℕ → ℝ × ℋ := fun k => (step (k + 1)).1.2.head (by
    intro hnil; have := (step (k + 1)).2.1; simp [hnil] at this)
  have hp_mem : ∀ j k, j < k → pair j ∈ (step k).1.2 := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ m ihm =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · exact List.mem_cons_of_mem _ (ihm hlt)
      · exact List.head_mem _
  have hp_spec : ∀ k, δ < (pair k).1 ∧ ‖(pair k).2‖ = 1 ∧ T (pair k).2 = (pair k).1 • (pair k).2 :=
    fun k => by
      obtain ⟨_, h2, h3, h4⟩ := (step (k + 1)).2.2.2.1 (pair k) (List.head_mem _)
      exact ⟨h2, h3, h4⟩
  have hp_orth : ∀ j k, j < k → @inner ℝ ℋ _ (pair j).2 (pair k).2 = 0 := fun j k hjk => by
    rw [real_inner_comm]
    exact (List.pairwise_cons.mp (step (k + 1)).2.2.2.2).1 (pair j) (hp_mem j k hjk)
  obtain ⟨y, σ, hσ, hy⟩ := hcomp (fun k => (pair k).2) (fun k => (hp_spec k).2.1.le)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq δ hδ
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  obtain ⟨hl1, hn1, hT1⟩ := hp_spec (σ N)
  obtain ⟨hl2, hn2, hT2⟩ := hp_spec (σ (N + 1))
  have hdist : δ ^ 2 < dist (T (pair (σ N)).2) (T (pair (σ (N + 1))).2) ^ 2 := by
    rw [dist_eq_norm, hT1, hT2, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (hδ.trans hl1).le, Real.norm_of_nonneg (hδ.trans hl2).le,
      hn1, hn2, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
      hp_orth _ _ (hσ (Nat.lt_succ_self N)), mul_zero, mul_zero]
    have h1 : δ ^ 2 < (pair (σ N)).1 ^ 2 := sq_lt_sq' (by linarith) hl1
    have h2 : 0 < (pair (σ (N + 1))).1 ^ 2 := sq_pos_of_pos (hδ.trans hl2)
    linarith
  nlinarith [dist_nonneg (x := T (pair (σ N)).2) (y := T (pair (σ (N + 1))).2)]

/-! ### 3. Sequential compactness and smoothness of the left-invariant kernel operator on `L²(G)` -/

private lemma equicontinuous_seq_subseq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℕ → C(X, ℝ)) {M : ℝ} (_ : 0 ≤ M) (hbdd : ∀ k x, |f k x| ≤ M)
    (hequi : ∀ x : X, ∀ ε > 0, ∃ U ∈ 𝓝 x, ∀ k, ∀ x' ∈ U, |f k x' - f k x| < ε) :
    ∃ g : C(X, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun k => f (σ k)) atTop (𝓝 g) := by
  have htb : TotallyBounded (range f) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hε4 : 0 < ε / 4 := by linarith
    choose U hU hUf using fun x => hequi x (ε / 4) hε4
    choose Uo hUoU hUo hxUo using fun x => mem_nhds_iff.mp (hU x)
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover Uo hUo
      (fun x _ => mem_iUnion.mpr ⟨x, hxUo x⟩)
    let box : Set (F → ℝ) := univ.pi fun _ => Icc (-M) M
    have hbox_cp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨centers, hfin, hcov⟩ := Metric.totallyBounded_iff.mp hbox_cp.totallyBounded
      (ε / 4) hε4
    let pick : (F → ℝ) → Set C(X, ℝ) := fun c =>
      { h ∈ range f | dist (fun a : F => h a.1) c < ε / 4 }
    let reps : Set C(X, ℝ) :=
      (fun c => if hc : (pick c).Nonempty then hc.choose else f 0) ''
        { c ∈ centers | (pick c).Nonempty }
    have hreps_fin : reps.Finite :=
      (hfin.subset (sep_subset _ _)).image _
    refine ⟨reps, hreps_fin, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hmem : (fun a : F => f k a.1) ∈ box := fun a _ => abs_le.mp (hbdd k a.1)
    obtain ⟨c, hcC, hcd⟩ := mem_iUnion₂.mp (hcov hmem)
    have hne : (pick c).Nonempty := ⟨f k, mem_range_self k, hcd⟩
    let h₀ : C(X, ℝ) := if hc : (pick c).Nonempty then hc.choose else f 0
    have hh₀_mem : h₀ ∈ reps := ⟨c, ⟨hcC, hne⟩, rfl⟩
    have hh₀_pick : h₀ ∈ pick c := by simpa [h₀, dif_pos hne] using hne.choose_spec
    rcases hh₀_pick with ⟨⟨k₀, hk₀⟩, hk₀d⟩
    rw [← hk₀] at hh₀_mem hk₀d
    refine mem_iUnion₂.mpr ⟨f k₀, hh₀_mem, ?_⟩
    rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hε]
    intro x
    obtain ⟨a, haF, hxa⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    have h1 : |f k x - f k a| < ε / 4 := hUf a k x (hUoU a hxa)
    have h2 : |f k₀ x - f k₀ a| < ε / 4 := hUf a k₀ x (hUoU a hxa)
    have h3 : |f k a - c ⟨a, haF⟩| < ε / 4 :=
      (dist_pi_lt_iff hε4).mp hcd ⟨a, haF⟩
    have h4 : |f k₀ a - c ⟨a, haF⟩| < ε / 4 :=
      (dist_pi_lt_iff hε4).mp hk₀d ⟨a, haF⟩
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at h1 h2 h3 h4
    constructor <;> linarith
  have hcp : IsCompact (closure (range f)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
  obtain ⟨g, _, σ, hσ, hg⟩ := hcp.isSeqCompact fun k => subset_closure (mem_range_self k)
  exact ⟨g, σ, hσ, hg⟩

private lemma l1_norm_le_l2_prob {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : Lp ℝ 2 μ) :
    Integrable w μ ∧ ∫ x, ‖w x‖ ∂μ ≤ ‖w‖ := by
  have hmem : MemLp w 2 μ := Lp.memLp w
  have hint : Integrable w μ := hmem.integrable one_le_two
  refine ⟨hint, ?_⟩
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  let nwLp : Lp ℝ 2 μ := hmem.norm.toLp (fun x => ‖w x‖)
  have heq : ∫ x, ‖w x‖ ∂μ = @inner ℝ (Lp ℝ 2 μ) _ oneLp nwLp := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hmem.norm.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_one]
  have hone : ‖oneLp‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_const (1 : ℝ) (by norm_num) (NeZero.ne μ)]
    simp
  have hnw : ‖nwLp‖ = ‖w‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
  calc ∫ x, ‖w x‖ ∂μ = @inner ℝ (Lp ℝ 2 μ) _ oneLp nwLp := heq
    _ ≤ ‖oneLp‖ * ‖nwLp‖ := real_inner_le_norm _ _
    _ = ‖oneLp‖ * ‖w‖ := by rw [hnw]
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hone (norm_nonneg w)
    _ = ‖w‖ := one_mul _

private lemma memLp_two_of_cont_compact {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Continuous g) :
    MemLp g 2 μ := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (continuous_abs.comp hg).continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable |g x₀|
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hx₀ (mem_univ x))
  · exact MemLp.of_bound hg.aestronglyMeasurable 0
      (Eventually.of_forall fun x => False.elim (hne ⟨x⟩))

private lemma norm_toLp_two_le_of_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : Lp ℝ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) : ‖w‖ ≤ C := by
  rw [Lp.norm_def]
  have hle : eLpNorm w 2 μ ≤ ENNReal.ofReal C := by
    refine (eLpNorm_le_of_ae_bound hbd).trans ?_
    simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC)

private lemma kernel_op_properties {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → X → ℝ) (hKc : Continuous (fun p : X × X => K p.1 p.2))
    (hsymK : ∀ x y, K y x = K x y) :
    ∃ (M_K : ℝ) (T₀ : Lp ℝ 2 μ → C(X, ℝ)) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      0 ≤ M_K ∧
      (∀ x y, |K x y| ≤ M_K) ∧
      (∀ (w : Lp ℝ 2 μ) (x : X), T₀ w x = ∫ y, K x y * w y ∂μ) ∧
      (∀ (w : Lp ℝ 2 μ) (x : X), |T₀ w x| ≤ M_K * ‖w‖) ∧
      (∀ w : Lp ℝ 2 μ, T w =ᵐ[μ] fun x => T₀ w x) ∧
      (∀ w₁ w₂ : Lp ℝ 2 μ, @inner ℝ (Lp ℝ 2 μ) _ (T w₁) w₂ =
        @inner ℝ (Lp ℝ 2 μ) _ w₁ (T w₂)) ∧
      (∀ u : ℕ → Lp ℝ 2 μ, (∀ k, ‖u k‖ ≤ 1) →
        ∃ y : Lp ℝ 2 μ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun k => T (u (σ k))) atTop (𝓝 y)) := by
  have hbddK : ∃ M_K : ℝ, 0 ≤ M_K ∧ ∀ x y, |K x y| ≤ M_K := by
    by_cases hne : Nonempty X
    · obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
        (continuous_abs.comp hKc).continuousOn
      exact ⟨|K p₀.1 p₀.2|, abs_nonneg _, fun x y => hp₀ (mem_univ (x, y))⟩
    · exact ⟨0, le_rfl, fun x => False.elim (hne ⟨x⟩)⟩
  obtain ⟨M_K, hMK, hKb⟩ := hbddK
  have hint_Kw : ∀ (w : Lp ℝ 2 μ) (x : X), Integrable (fun y => K x y * w y) μ := by
    intro w x
    obtain ⟨hw1, _⟩ := l1_norm_le_l2_prob μ w
    have hKx : Continuous (K x) := hKc.comp (continuous_const.prodMk continuous_id)
    refine (hw1.norm.const_mul M_K).mono' (hKx.aestronglyMeasurable.mul hw1.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hKb x y) (abs_nonneg _)
  have hequi_K : ∀ x : X, ∀ ε > 0, ∃ U ∈ 𝓝 x, ∀ x' ∈ U, ∀ y : X, |K x' y - K x y| ≤ ε := by
    intro x ε hε
    have hloc : ∀ y : X, ∃ U ∈ 𝓝[univ] x, ∃ V ∈ 𝓝 y,
        ∀ y' ∈ V, ∀ x' ∈ U, |K x' y' - K x y'| ≤ ε := by
      intro y
      have hpre : (fun p : X × X => K p.1 p.2) ⁻¹' Metric.ball (K x y) (ε / 2) ∈ 𝓝 (x, y) :=
        hKc.continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨Ux, hUx, Vy, hVy, hsub⟩ := hpre
      refine ⟨Ux, nhdsWithin_univ x ▸ hUx, Vy, hVy, fun y' hy' x' hx' => ?_⟩
      have h1 : dist (K x' y') (K x y) < ε / 2 := hsub (mk_mem_prod hx' hy')
      have h2 : dist (K x y') (K x y) < ε / 2 := hsub (mk_mem_prod (mem_of_mem_nhds hUx) hy')
      rw [← Real.dist_eq]
      exact ((dist_triangle_right _ _ _).trans_lt (add_lt_add h1 h2)).le.trans_eq (add_halves _)
    obtain ⟨U, hU, hUK⟩ := compact_uniform_slice (mem_univ x) hloc
    exact ⟨U, nhdsWithin_univ x ▸ hU, fun x' hx' y => hUK y x' hx'⟩
  let T₀ : Lp ℝ 2 μ → C(X, ℝ) := fun w =>
    { toFun := fun x => ∫ y, K x y * w y ∂μ
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        let η := ε / (‖w‖ + 1)
        have hη : 0 < η := div_pos hε (by linarith [norm_nonneg w])
        obtain ⟨U, hU, hUK⟩ := hequi_K x η hη
        filter_upwards [hU] with x' hx'
        obtain ⟨hw1, hw_le⟩ := l1_norm_le_l2_prob μ w
        rw [Real.dist_eq, ← integral_sub (hint_Kw w x') (hint_Kw w x)]
        have hsub : ∀ y, K x' y * w y - K x y * w y = (K x' y - K x y) * w y :=
          fun y => by ring
        simp_rw [hsub]
        calc |∫ y, (K x' y - K x y) * w y ∂μ|
            ≤ ∫ y, |(K x' y - K x y) * w y| ∂μ := by
              exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
          _ ≤ ∫ y, η * ‖w y‖ ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (hw1.norm.const_mul η) (Eventually.of_forall fun y => ?_)
              dsimp only; rw [abs_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hUK x' hx' y) (abs_nonneg _)
          _ = η * ∫ y, ‖w y‖ ∂μ := integral_const_mul η _
          _ ≤ η * ‖w‖ := mul_le_mul_of_nonneg_left hw_le hη.le
          _ < η * (‖w‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hη
          _ = ε := div_mul_cancel₀ ε (by linarith [norm_nonneg w]) }
  have hT₀_bd : ∀ (w : Lp ℝ 2 μ) (x : X), |T₀ w x| ≤ M_K * ‖w‖ := fun w x => by
    obtain ⟨hw1, hw_le⟩ := l1_norm_le_l2_prob μ w
    calc |∫ y, K x y * w y ∂μ|
        ≤ ∫ y, |K x y * w y| ∂μ := by
          exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ y, M_K * ‖w y‖ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hw1.norm.const_mul M_K) (Eventually.of_forall fun y => ?_)
          dsimp only; rw [abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hKb x y) (abs_nonneg _)
      _ = M_K * ∫ y, ‖w y‖ ∂μ := integral_const_mul M_K _
      _ ≤ M_K * ‖w‖ := mul_le_mul_of_nonneg_left hw_le hMK
  have hc_memLp : ∀ g : C(X, ℝ), MemLp g 2 μ := fun g =>
    memLp_two_of_cont_compact μ g.continuous
  have hc_norm : ∀ g : C(X, ℝ), ‖(hc_memLp g).toLp g‖ ≤ ‖g‖ := fun g =>
    norm_toLp_two_le_of_bound μ _ (norm_nonneg g) (by
      filter_upwards [(hc_memLp g).coeFn_toLp] with x hx
      rw [hx]; exact g.norm_coe_le_norm x)
  let Tlin : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun w => (hc_memLp (T₀ w)).toLp (T₀ w)
      map_add' := fun w₁ w₂ => by
        rw [Lp.ext_iff]
        filter_upwards [(hc_memLp (T₀ (w₁ + w₂))).coeFn_toLp,
          Lp.coeFn_add ((hc_memLp (T₀ w₁)).toLp (T₀ w₁)) ((hc_memLp (T₀ w₂)).toLp (T₀ w₂)),
          (hc_memLp (T₀ w₁)).coeFn_toLp, (hc_memLp (T₀ w₂)).coeFn_toLp] with x h12 ha h1 h2
        rw [h12, ha, Pi.add_apply, h1, h2]
        have hadd : (fun y => K x y * (w₁ + w₂) y) =ᵐ[μ]
            fun y => K x y * w₁ y + K x y * w₂ y := by
          filter_upwards [Lp.coeFn_add w₁ w₂] with y hy
          rw [hy, Pi.add_apply, mul_add]
        change ∫ y, K x y * (w₁ + w₂) y ∂μ = _
        rw [integral_congr_ae hadd, integral_add (hint_Kw w₁ x) (hint_Kw w₂ x)]
        rfl
      map_smul' := fun c w => by
        rw [Lp.ext_iff]
        filter_upwards [(hc_memLp (T₀ (c • w))).coeFn_toLp,
          Lp.coeFn_smul c ((hc_memLp (T₀ w)).toLp (T₀ w)),
          (hc_memLp (T₀ w)).coeFn_toLp] with x hcw hs hw
        simp only [RingHom.id_apply]
        rw [hcw, hs, Pi.smul_apply, hw, smul_eq_mul]
        have hsm : (fun y => K x y * (c • w) y) =ᵐ[μ] fun y => c * (K x y * w y) := by
          filter_upwards [Lp.coeFn_smul c w] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        change ∫ y, K x y * (c • w) y ∂μ = _
        rw [integral_congr_ae hsm, integral_const_mul]
        rfl }
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    Tlin.mkContinuous M_K fun w =>
      (hc_norm (T₀ w)).trans ((ContinuousMap.norm_le _ (mul_nonneg hMK (norm_nonneg w))).mpr
        fun x => hT₀_bd w x)
  have hT_ae : ∀ w : Lp ℝ 2 μ, T w =ᵐ[μ] fun x => T₀ w x :=
    fun w => (hc_memLp (T₀ w)).coeFn_toLp
  have hT_sym : ∀ w₁ w₂ : Lp ℝ 2 μ,
      @inner ℝ (Lp ℝ 2 μ) _ (T w₁) w₂ = @inner ℝ (Lp ℝ 2 μ) _ w₁ (T w₂) := by
    intro w₁ w₂
    obtain ⟨hi1, _⟩ := l1_norm_le_l2_prob μ w₁
    obtain ⟨hi2, _⟩ := l1_norm_le_l2_prob μ w₂
    have hprod_int : Integrable (fun p : X × X => K p.1 p.2 * w₁ p.2 * w₂ p.1) (μ.prod μ) := by
      have hdom : Integrable (fun p : X × X => (M_K * ‖w₂ p.1‖) * ‖w₁ p.2‖) (μ.prod μ) :=
        (hi2.norm.const_mul M_K).mul_prod hi1.norm
      have haesm : AEStronglyMeasurable (fun p : X × X => K p.1 p.2 * w₁ p.2 * w₂ p.1)
          (μ.prod μ) :=
        (hKc.aestronglyMeasurable.mul (hi1.aestronglyMeasurable.comp_snd)).mul
          (hi2.aestronglyMeasurable.comp_fst)
      refine hdom.mono' haesm (Eventually.of_forall fun p => ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      calc |K p.1 p.2| * |w₁ p.2| * |w₂ p.1|
          ≤ M_K * |w₁ p.2| * |w₂ p.1| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hKb p.1 p.2) (abs_nonneg _)) (abs_nonneg _)
        _ = M_K * |w₂ p.1| * |w₁ p.2| := by ring
    have hL : @inner ℝ (Lp ℝ 2 μ) _ (T w₁) w₂ =
        ∫ x, (∫ y, K x y * w₁ y * w₂ x ∂μ) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hT_ae w₁] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx]
      change w₂ x * (∫ y, K x y * w₁ y ∂μ) = _
      rw [mul_comm, ← integral_mul_const]
    have hR : @inner ℝ (Lp ℝ 2 μ) _ w₁ (T w₂) =
        ∫ y, (∫ x, K x y * w₁ y * w₂ x ∂μ) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hT_ae w₂] with y hy
      simp only [RCLike.inner_apply, conj_trivial, hy]
      change (∫ x, K y x * w₂ x ∂μ) * w₁ y = _
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [hsymK x y]; ring
    rw [hL, hR, integral_integral_swap hprod_int]
  have hT_comp : ∀ u : ℕ → Lp ℝ 2 μ, (∀ k, ‖u k‖ ≤ 1) →
      ∃ y : Lp ℝ 2 μ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun k => T (u (σ k))) atTop (𝓝 y) := by
    intro u hu
    have hbdd : ∀ k x, |T₀ (u k) x| ≤ M_K := fun k x =>
      (hT₀_bd (u k) x).trans (mul_le_of_le_one_right hMK (hu k))
    have hequi : ∀ x : X, ∀ ε > 0, ∃ U ∈ 𝓝 x, ∀ k, ∀ x' ∈ U,
        |T₀ (u k) x' - T₀ (u k) x| < ε := by
      intro x ε hε
      obtain ⟨U, hU, hUK⟩ := hequi_K x (ε / 2) (half_pos hε)
      refine ⟨U, hU, fun k x' hx' => ?_⟩
      obtain ⟨hw1, hw_le⟩ := l1_norm_le_l2_prob μ (u k)
      change |(∫ y, K x' y * u k y ∂μ) - ∫ y, K x y * u k y ∂μ| < ε
      rw [← integral_sub (hint_Kw (u k) x') (hint_Kw (u k) x)]
      have hsub : ∀ y, K x' y * u k y - K x y * u k y = (K x' y - K x y) * u k y :=
        fun y => by ring
      simp_rw [hsub]
      calc |∫ y, (K x' y - K x y) * u k y ∂μ|
          ≤ ∫ y, |(K x' y - K x y) * u k y| ∂μ := by
            exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ y, (ε / 2) * ‖u k y‖ ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (hw1.norm.const_mul (ε / 2)) (Eventually.of_forall fun y => ?_)
            dsimp only; rw [abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hUK x' hx' y) (abs_nonneg _)
        _ = (ε / 2) * ∫ y, ‖u k y‖ ∂μ := integral_const_mul _ _
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left (hw_le.trans (hu k)) (half_pos hε).le
        _ < ε := by linarith
    obtain ⟨g, σ, hσ, hg⟩ := equicontinuous_seq_subseq (fun k => T₀ (u k)) hMK hbdd hequi
    refine ⟨(hc_memLp g).toLp g, σ, hσ, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hdiff : T (u (σ k)) - (hc_memLp g).toLp g =
        (hc_memLp (T₀ (u (σ k)) - g)).toLp (T₀ (u (σ k)) - g) := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (T (u (σ k))) ((hc_memLp g).toLp g),
        hT_ae (u (σ k)), (hc_memLp g).coeFn_toLp,
        (hc_memLp (T₀ (u (σ k)) - g)).coeFn_toLp] with x hs h1 h2 h3
      rw [hs, Pi.sub_apply, h1, h2, h3, ContinuousMap.sub_apply]
    rw [hdiff]
    exact (hc_norm _).trans_lt (by simpa [dist_eq_norm] using hN k hk)
  exact ⟨M_K, T₀, T, hMK, hKb, fun _ _ => rfl, hT₀_bd, hT_ae, hT_sym, hT_comp⟩

/-! ### 4. Smooth left-invariant positive-semidefinite approximate-identity kernel on `G` -/

private lemma exists_smooth_bump_at_one {d : ℕ} (G : Type*)
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ φ : G → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ φ ∧
      (∀ g, 0 ≤ φ g) ∧ φ 1 = 1 ∧ (∀ g, φ g ≠ 0 → g ∈ U) := by
  obtain ⟨Uo, hUoU, hUo_open, h1Uo⟩ := mem_nhds_iff.mp hU
  let e := chartAt (EuclideanSpace ℝ (Fin d)) (1 : G)
  have h1e : (1 : G) ∈ e.source := mem_chart_source _ 1
  let V : Set G := e.source ∩ Uo
  have hV_target : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter hUo_open)
  have h1t : e 1 ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source h1e, by change e.symm (e 1) ∈ V; rw [e.left_inv h1e]; exact ⟨h1e, h1Uo⟩⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV_target (e 1) h1t
  let b : ContDiffBump (e 1) :=
    { rIn := r / 3
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let φ : G → ℝ := fun g => if g ∈ e.source then b (e g) else 0
  let C : Set G := e.symm '' Metric.closedBall (e 1) (r / 2)
  have hcb_sub : Metric.closedBall (e 1) (r / 2) ⊆ e.target ∩ e.symm ⁻¹' V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrV
  have hC_cp : IsCompact C := (isCompact_closedBall (e 1) (r / 2)).image_of_continuousOn
    (e.continuousOn_symm.mono fun y hy => (hcb_sub hy).1)
  have hC_closed : IsClosed C := hC_cp.isClosed
  have hφ_zero : ∀ g ∉ C, φ g = 0 := by
    intro g hg
    dsimp only [φ]
    by_cases hgs : g ∈ e.source
    · rw [if_pos hgs]
      refine b.zero_of_le_dist ?_
      by_contra hlt
      push Not at hlt
      exact hg ⟨e g, Metric.mem_closedBall.mpr hlt.le, e.left_inv hgs⟩
    · rw [if_neg hgs]
  have hφ_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ φ := by
    intro g
    by_cases hgs : g ∈ e.source
    · have hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ b :=
        b.contDiff.contMDiff
      have hc : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ (fun z => b (e z)) g :=
        hb.contMDiffAt.comp g
          ((contMDiffOn_chart (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (x := 1)).contMDiffAt
            (e.open_source.mem_nhds hgs))
      exact hc.congr_of_eventuallyEq
        (Filter.eventually_of_mem (e.open_source.mem_nhds hgs) fun z hz => if_pos hz)
    · have hgC : g ∈ Cᶜ := fun hm => by
        obtain ⟨y, hy, rfl⟩ := hm
        exact hgs (hcb_sub hy).2.1
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hC_closed.isOpen_compl.mem_nhds hgC) fun z hz =>
          hφ_zero z hz)
  refine ⟨φ, hφ_smooth, fun g => ?_, ?_, fun g hne => ?_⟩
  · dsimp only [φ]
    split_ifs
    · exact b.nonneg
    · exact le_rfl
  · dsimp only [φ]
    rw [if_pos h1e]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  · have hgC : g ∈ C := by by_contra hn; exact hne (hφ_zero g hn)
    obtain ⟨y, hy, rfl⟩ := hgC
    exact hUoU (hcb_sub hy).2.2

private lemma exists_smooth_psd_kernel {d : ℕ} (G : Type*)
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    [Measure.IsOpenPosMeasure μ]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G]
    {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ K : G → G → ℝ,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, ℝ) ∞ (fun p : G × G => K p.1 p.2) ∧
      (∀ g h, 0 ≤ K g h) ∧
      (∀ g h, K h g = K g h) ∧
      (∀ a g h, K (a * g) (a * h) = K g h) ∧
      (∫ h, K 1 h ∂μ = 1) ∧
      (let K₂ : G → ℝ := fun h => ∫ g, K 1 g * K g h ∂μ
       (∀ h, 0 ≤ K₂ h) ∧ (∫ h, K₂ h ∂μ = 1) ∧ (∀ h, K₂ h ≠ 0 → h ∈ W)) ∧
      (∀ (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        (∀ w : Lp ℝ 2 μ, T w =ᵐ[μ] fun g => ∫ h, K g h * w h ∂μ) →
        ∀ w : Lp ℝ 2 μ, 0 ≤ @inner ℝ (Lp ℝ 2 μ) _ (T w) w) := by
  have _ : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (G := G)).continuous
      continuous_inv := (contMDiff_inv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (G := G)).continuous }
  have hprod_cont : Continuous (fun q : (G × G) × (G × G) =>
      (q.1.1⁻¹ * q.1.2) * (q.2.1⁻¹ * q.2.2)) := by fun_prop
  have hpre : (fun q : (G × G) × (G × G) =>
      (q.1.1⁻¹ * q.1.2) * (q.2.1⁻¹ * q.2.2)) ⁻¹' W ∈ 𝓝 (((1, 1), (1, 1))) :=
    hprod_cont.continuousAt (by simpa using hW)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hA hB
  obtain ⟨A₁, hA₁, A₂, hA₂, hA12⟩ := hA
  obtain ⟨B₁, hB₁, B₂, hB₂, hB12⟩ := hB
  let U : Set G := A₁ ∩ A₂ ∩ B₁ ∩ B₂
  have hU : U ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hA₁ hA₂) hB₁) hB₂
  have hU4 : ∀ u₁ u₂ u₃ u₄, u₁ ∈ U → u₂ ∈ U → u₃ ∈ U → u₄ ∈ U →
      (u₁⁻¹ * u₂) * (u₃⁻¹ * u₄) ∈ W := fun u₁ u₂ u₃ u₄ h1 h2 h3 h4 =>
    hAB (mk_mem_prod (hA12 (mk_mem_prod h1.1.1.1 h2.1.1.2))
      (hB12 (mk_mem_prod h3.1.2 h4.2)))
  obtain ⟨φ₀, hφ₀_sm, hφ₀_nn, hφ₀_1, hφ₀_supp⟩ := exists_smooth_bump_at_one (d := d) G hU
  have hφ₀_cont : Continuous φ₀ := hφ₀_sm.continuous
  have hc₀_pos : 0 < ∫ u, φ₀ u ∂μ :=
    (integral_pos_iff_support_of_nonneg hφ₀_nn
      (hφ₀_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
      ((hφ₀_cont.isOpen_support).measure_pos μ ⟨1, by simp [hφ₀_1]⟩)
  let c₀ : ℝ := ∫ u, φ₀ u ∂μ
  let φ : G → ℝ := fun u => c₀⁻¹ * φ₀ u
  have hφ_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ φ :=
    cmd_mul contMDiff_const hφ₀_sm
  have hφ_cont : Continuous φ := hφ_sm.continuous
  have hφ_nn : ∀ u, 0 ≤ φ u := fun u => mul_nonneg (inv_nonneg.mpr hc₀_pos.le) (hφ₀_nn u)
  have hφ_int : ∫ u, φ u ∂μ = 1 := by
    dsimp only [φ]; rw [integral_const_mul, inv_mul_cancel₀ hc₀_pos.ne']
  have hφ_1 : 0 < φ 1 := by simp only [φ, hφ₀_1, mul_one, inv_pos]; exact hc₀_pos
  have hφ_supp : ∀ u, φ u ≠ 0 → u ∈ U := fun u hne =>
    hφ₀_supp u fun h0 => hne (by simp [φ, h0])
  have hφinv_cont : Continuous (fun u : G => φ u⁻¹) := hφ_cont.comp continuous_inv
  have hc₁_pos : 0 < ∫ u, φ u⁻¹ ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun u => hφ_nn u⁻¹)
      (hφinv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
      (hφinv_cont.isOpen_support.measure_pos μ ⟨1, by simpa using hφ_1.ne'⟩)
  let c₁ : ℝ := ∫ u, φ u⁻¹ ∂μ
  let K : G → G → ℝ := fun g h => c₁⁻¹ * ∫ u, φ (u⁻¹ * g) * φ (u⁻¹ * h) ∂μ
  have hK_sm : ContMDiff
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      𝓘(ℝ, ℝ) ∞ (fun p : G × G => K p.1 p.2) := by
    let IG := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    have hH_sm : ContMDiff (IG.prod (IG.prod IG)) 𝓘(ℝ, ℝ) ∞
        (fun q : G × (G × G) => φ (q.1⁻¹ * q.2.1) * φ (q.1⁻¹ * q.2.2)) := by
      have h1 : ContMDiff (IG.prod (IG.prod IG)) IG ∞ (fun q : G × (G × G) => q.1⁻¹ * q.2.1) :=
        (contMDiff_inv IG ∞ (G := G)).comp contMDiff_fst |>.mul (contMDiff_fst.comp contMDiff_snd)
      have h2 : ContMDiff (IG.prod (IG.prod IG)) IG ∞ (fun q : G × (G × G) => q.1⁻¹ * q.2.2) :=
        (contMDiff_inv IG ∞ (G := G)).comp contMDiff_fst |>.mul (contMDiff_snd.comp contMDiff_snd)
      exact cmd_mul (hφ_sm.comp h1) (hφ_sm.comp h2)
    -- Identify G × G with model space EuclideanSpace ℝ (Fin (d + d)) via prod charts
    intro p₀
    let e₁ := chartAt (EuclideanSpace ℝ (Fin d)) p₀.1
    let e₂ := chartAt (EuclideanSpace ℝ (Fin d)) p₀.2
    have hp₁ : p₀.1 ∈ e₁.source := mem_chart_source _ p₀.1
    have hp₂ : p₀.2 ∈ e₂.source := mem_chart_source _ p₀.2
    obtain ⟨r₁, hr₁, hr₁t⟩ := Metric.isOpen_iff.mp e₁.open_target (e₁ p₀.1) (e₁.map_source hp₁)
    obtain ⟨r₂, hr₂, hr₂t⟩ := Metric.isOpen_iff.mp e₂.open_target (e₂ p₀.2) (e₂.map_source hp₂)
    let E₂ := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
    let s : Set E₂ := Metric.ball (e₁ p₀.1) r₁ ×ˢ Metric.ball (e₂ p₀.2) r₂
    have hs_open : IsOpen s := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hs_conv : Convex ℝ s := (convex_ball _ r₁).prod (convex_ball _ r₂)
    have hs_uniq : UniqueDiffOn ℝ s := hs_open.uniqueDiffOn
    let gLoc : G → E₂ → ℝ := fun u q =>
      φ (u⁻¹ * e₁.symm q.1) * φ (u⁻¹ * e₂.symm q.2)
    have hq_sm : ∀ q ∈ s, ContMDiffWithinAt 𝓘(ℝ, E₂) (IG.prod IG) ∞
        (fun r : E₂ => (e₁.symm r.1, e₂.symm r.2)) s q := fun q hq => by
      have h1 := contMDiffOn_chart_symm (I := IG) (n := ∞) (x := p₀.1) q.1
        (by simpa using hr₁t hq.1)
      have h2 := contMDiffOn_chart_symm (I := IG) (n := ∞) (x := p₀.2) q.2
        (by simpa using hr₂t hq.2)
      have hf1 : ContMDiffWithinAt 𝓘(ℝ, E₂) IG ∞ Prod.fst s q :=
        contDiff_fst.contDiffWithinAt.contMDiffWithinAt
      have hf2 : ContMDiffWithinAt 𝓘(ℝ, E₂) IG ∞ Prod.snd s q :=
        contDiff_snd.contDiffWithinAt.contMDiffWithinAt
      exact (ContMDiffWithinAt.comp (t := e₁.target) q h1 hf1 fun r hr => hr₁t hr.1).prodMk
        (ContMDiffWithinAt.comp (t := e₂.target) q h2 hf2 fun r hr => hr₂t hr.2)
    have hg_sm : ∀ u : G, ContDiffOn ℝ ∞ (gLoc u) s := fun u q hq => by
      have h1 : ContMDiffWithinAt 𝓘(ℝ, E₂) (IG.prod (IG.prod IG)) ∞
          (fun r : E₂ => (u, (e₁.symm r.1, e₂.symm r.2))) s q :=
        (contMDiffWithinAt_const (c := u)).prodMk (hq_sm q hq)
      have h2 : ContMDiffAt (IG.prod (IG.prod IG)) 𝓘(ℝ, ℝ) ∞
          (fun r : G × (G × G) => φ (r.1⁻¹ * r.2.1) * φ (r.1⁻¹ * r.2.2))
          (u, (e₁.symm q.1, e₂.symm q.2)) := hH_sm _
      exact (h2.comp_contMDiffWithinAt q h1).contDiffWithinAt
    have hg_cont : ∀ m : ℕ, ContinuousOn
        (fun p : G × E₂ => iteratedFDerivWithin ℝ m (gLoc p.1) s p.2) (univ ×ˢ s) := by
      intro m ⟨u₀, q₀⟩ ⟨_, hq₀⟩
      let eU := chartAt (EuclideanSpace ℝ (Fin d)) u₀
      have hu₀ : u₀ ∈ eU.source := mem_chart_source _ u₀
      let Φ : EuclideanSpace ℝ (Fin d) × E₂ → ℝ := fun r => gLoc (eU.symm r.1) r.2
      have hΦ : ContDiffOn ℝ ∞ Φ (eU.target ×ˢ s) := by
        rintro ⟨w, q⟩ ⟨hw, hq⟩
        have hwU := contMDiffOn_chart_symm (I := IG) (n := ∞) (x := u₀) w (by simpa using hw)
        let EP := EuclideanSpace ℝ (Fin d) × E₂
        have hp1 : ContMDiffWithinAt 𝓘(ℝ, EP) IG ∞ Prod.fst (eU.target ×ˢ s) (w, q) :=
          contDiff_fst.contDiffWithinAt.contMDiffWithinAt
        have hp2 : ContMDiffWithinAt 𝓘(ℝ, EP) 𝓘(ℝ, E₂) ∞ Prod.snd (eU.target ×ˢ s) (w, q) :=
          contDiff_snd.contDiffWithinAt.contMDiffWithinAt
        have h1 : ContMDiffWithinAt 𝓘(ℝ, EP) (IG.prod (IG.prod IG)) ∞
            (fun r : EP => (eU.symm r.1, (e₁.symm r.2.1, e₂.symm r.2.2)))
            (eU.target ×ˢ s) (w, q) :=
          (ContMDiffWithinAt.comp (t := eU.target) (w, q) hwU hp1 fun r hr => hr.1).prodMk
            (ContMDiffWithinAt.comp (t := s) (w, q) (hq_sm q hq) hp2 fun r hr => hr.2)
        exact ((hH_sm (eU.symm w, (e₁.symm q.1, e₂.symm q.2))).comp_contMDiffWithinAt
          (w, q) h1).contDiffWithinAt
      have hcΦ := continuousOn_iteratedFDerivWithin_snd eU.open_target hs_uniq hΦ m
      have hmc : ContinuousWithinAt (fun p : G × E₂ => (eU p.1, p.2))
          (eU.source ×ˢ s) (u₀, q₀) :=
        ((eU.continuousAt hu₀).continuousWithinAt.comp continuousWithinAt_fst
          fun p hp => hp.1).prodMk continuousWithinAt_snd
      have hc_sub : ContinuousWithinAt
          (fun p : G × E₂ => iteratedFDerivWithin ℝ m (gLoc p.1) s p.2)
          (eU.source ×ˢ s) (u₀, q₀) :=
        cwa_comp_congr (hcΦ (eU u₀, q₀) ⟨eU.map_source hu₀, hq₀⟩) hmc
          (fun p hp => Set.mk_mem_prod (eU.map_source hp.1) hp.2)
          (fun p hp => by dsimp only [Φ]; rw [eU.left_inv hp.1])
          (by dsimp only [Φ]; rw [eU.left_inv hu₀])
      exact hc_sub.mono_of_mem_nhdsWithin (nhdsWithin_prod_mem (eU.open_source.mem_nhds hu₀))
    have hint_cd : ContDiffOn ℝ ∞ (fun q : E₂ => c₁⁻¹ * ∫ u, gLoc u q ∂μ) s :=
      contDiffOn_const.mul (contDiffOn_param_integral μ hs_conv hs_uniq hg_sm hg_cont)
    let Wp : Set (G × G) :=
      (e₁.source ∩ e₁ ⁻¹' Metric.ball (e₁ p₀.1) r₁) ×ˢ
      (e₂.source ∩ e₂ ⁻¹' Metric.ball (e₂ p₀.2) r₂)
    have hWp_open : IsOpen Wp :=
      (e₁.continuousOn.isOpen_inter_preimage e₁.open_source Metric.isOpen_ball).prod
        (e₂.continuousOn.isOpen_inter_preimage e₂.open_source Metric.isOpen_ball)
    have hp₀W : p₀ ∈ Wp := ⟨⟨hp₁, Metric.mem_ball_self hr₁⟩, ⟨hp₂, Metric.mem_ball_self hr₂⟩⟩
    have hch : ContMDiffAt (IG.prod IG) 𝓘(ℝ, E₂) ∞ (fun p : G × G => (e₁ p.1, e₂ p.2)) p₀ := by
      have hc1 : ContMDiffAt (IG.prod IG) IG ∞ (fun p : G × G => e₁ p.1) p₀ :=
        ((contMDiffOn_chart (I := IG) (n := ∞) (x := p₀.1)).contMDiffAt
          (e₁.open_source.mem_nhds hp₁)).comp p₀ contMDiffAt_fst
      have hc2 : ContMDiffAt (IG.prod IG) IG ∞ (fun p : G × G => e₂ p.2) p₀ :=
        ((contMDiffOn_chart (I := IG) (n := ∞) (x := p₀.2)).contMDiffAt
          (e₂.open_source.mem_nhds hp₂)).comp p₀ contMDiffAt_snd
      exact hc1.prodMk_space hc2
    have hint_at : ContMDiffAt 𝓘(ℝ, E₂) 𝓘(ℝ, ℝ) ∞
        (fun q : E₂ => c₁⁻¹ * ∫ u, gLoc u q ∂μ) (e₁ p₀.1, e₂ p₀.2) :=
      (hint_cd.contDiffAt (hs_open.mem_nhds
        ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₂⟩)).contMDiffAt
    exact (hint_at.comp p₀ hch).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hWp_open.mem_nhds hp₀W) fun p hp => by
        simp [K, gLoc, e₁.left_inv hp.1.1, e₂.left_inv hp.2.1])
  have hKc : Continuous (fun p : G × G => K p.1 p.2) := hK_sm.continuous
  have hK_nn : ∀ g h, 0 ≤ K g h := fun g h =>
    mul_nonneg (inv_nonneg.mpr hc₁_pos.le)
      (integral_nonneg fun u => mul_nonneg (hφ_nn _) (hφ_nn _))
  have hK_sym : ∀ g h, K h g = K g h := fun g h => by
    dsimp only [K]; congr 1; refine integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
  have hK_left : ∀ a g h, K (a * g) (a * h) = K g h := fun a g h => by
    dsimp only [K]; congr 1
    have := integral_mul_left_eq_self (μ := μ)
      (fun u : G => φ (u⁻¹ * g) * φ (u⁻¹ * h)) a⁻¹
    simpa [mul_assoc] using this
  have hK_int : ∫ h, K 1 h ∂μ = 1 := by
    have hprod : Integrable (fun p : G × G => φ (p.2⁻¹) * φ (p.2⁻¹ * p.1)) (μ.prod μ) :=
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
    simp only [K, mul_one, integral_const_mul]
    rw [integral_integral_swap hprod]
    have hinner : ∀ u : G, ∫ h, φ u⁻¹ * φ (u⁻¹ * h) ∂μ = φ u⁻¹ := fun u => by
      rw [integral_const_mul, integral_mul_left_eq_self φ u⁻¹, hφ_int, mul_one]
    simp_rw [hinner]
    exact inv_mul_cancel₀ hc₁_pos.ne'
  have hK_supp : ∀ h, K 1 h ≠ 0 → ∃ u₁ ∈ U, ∃ u₂ ∈ U, h = u₁⁻¹ * u₂ := by
    intro h hne
    have hex : ∃ u : G, φ u⁻¹ * φ (u⁻¹ * h) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (by simp [K, hall])
    obtain ⟨u, hu⟩ := hex
    have h1 : u⁻¹ ∈ U := hφ_supp u⁻¹ (left_ne_zero_of_mul hu)
    have h2 : u⁻¹ * h ∈ U := hφ_supp (u⁻¹ * h) (right_ne_zero_of_mul hu)
    exact ⟨u⁻¹, h1, u⁻¹ * h, h2, by group⟩
  refine ⟨K, hK_sm, hK_nn, hK_sym, hK_left, hK_int, ?_, ?_⟩
  · intro K₂
    have hK₂_nn : ∀ h, 0 ≤ K₂ h := fun h =>
      integral_nonneg fun g => mul_nonneg (hK_nn 1 g) (hK_nn g h)
    have hK₂_int : ∫ h, K₂ h ∂μ = 1 := by
      have hprod : Integrable (fun p : G × G => K 1 p.2 * K p.2 p.1) (μ.prod μ) :=
        Continuous.integrable_of_hasCompactSupport
          ((hKc.comp (continuous_const.prodMk continuous_snd)).mul
            (hKc.comp (continuous_snd.prodMk continuous_fst)))
          (HasCompactSupport.of_compactSpace _)
      dsimp only [K₂]
      rw [integral_integral_swap hprod]
      have hinner : ∀ g : G, ∫ h, K 1 g * K g h ∂μ = K 1 g := fun g => by
        rw [integral_const_mul]
        have heq : (fun h => K g h) = fun h => K 1 (g⁻¹ * h) := funext fun h => by
          have := hK_left g⁻¹ g h
          simpa using this.symm
        rw [heq, integral_mul_left_eq_self (K 1) g⁻¹, hK_int, mul_one]
      simp_rw [hinner]
      exact hK_int
    have hK₂_supp : ∀ h, K₂ h ≠ 0 → h ∈ W := by
      intro h hne
      have hex : ∃ g : G, K 1 g * K g h ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (by simp [K₂, hall])
      obtain ⟨g, hg⟩ := hex
      have h1 : K 1 g ≠ 0 := left_ne_zero_of_mul hg
      have h2 : K 1 (g⁻¹ * h) ≠ 0 := by
        have := hK_left g⁻¹ g h
        rw [inv_mul_cancel] at this
        rw [this]; exact right_ne_zero_of_mul hg
      obtain ⟨u₁, hu₁, u₂, hu₂, hg_eq⟩ := hK_supp g h1
      obtain ⟨u₃, hu₃, u₄, hu₄, hgh_eq⟩ := hK_supp (g⁻¹ * h) h2
      have hh_eq : h = (u₁⁻¹ * u₂) * (u₃⁻¹ * u₄) := by
        rw [← hg_eq, ← hgh_eq]; group
      rw [hh_eq]; exact hU4 u₁ u₂ u₃ u₄ hu₁ hu₂ hu₃ hu₄
    exact ⟨hK₂_nn, hK₂_int, hK₂_supp⟩
  · intro T hT_ae w
    obtain ⟨hw1, _⟩ := l1_norm_le_l2_prob μ w
    obtain ⟨Mφ, hMφ⟩ : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ u, φ u ≤ Mφ := by
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ_cont.continuousOn
      exact ⟨φ u₀, hφ_nn u₀, fun u => hu₀ (mem_univ u)⟩
    rw [L2.inner_def]
    have h1 : ∫ g, @inner ℝ ℝ _ (T w g) (w g) ∂μ =
        ∫ g, (∫ h, K g h * w h * w g ∂μ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hT_ae w] with g hg
      simp only [RCLike.inner_apply, conj_trivial, hg]
      rw [mul_comm (w g), ← integral_mul_const]
    rw [h1]
    have h2 : ∀ g, ∫ h, K g h * w h * w g ∂μ =
        c₁⁻¹ * ∫ h, (∫ u, φ (u⁻¹ * g) * w g * (φ (u⁻¹ * h) * w h) ∂μ) ∂μ := by
      intro g
      simp only [K]
      have : ∀ h, c₁⁻¹ * (∫ u, φ (u⁻¹ * g) * φ (u⁻¹ * h) ∂μ) * w h * w g =
          c₁⁻¹ * ∫ u, φ (u⁻¹ * g) * w g * (φ (u⁻¹ * h) * w h) ∂μ := fun h => by
        rw [mul_assoc c₁⁻¹, mul_assoc c₁⁻¹, ← integral_mul_const, ← integral_mul_const]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun u => by ring)
      simp_rw [this, integral_const_mul]
    simp_rw [h2, integral_const_mul]
    refine mul_nonneg (inv_nonneg.mpr hc₁_pos.le) ?_
    have hint_uh : ∀ g : G,
        Integrable (fun p : G × G => φ (p.2⁻¹ * g) * w g * (φ (p.2⁻¹ * p.1) * w p.1))
          (μ.prod μ) := by
      intro g
      have hdom : Integrable (fun p : G × G => (Mφ ^ 2 * |w g|) * ‖w p.1‖) (μ.prod μ) :=
        (hw1.norm.const_mul (Mφ ^ 2 * |w g|)).comp_fst μ
      have hmeas : AEStronglyMeasurable
          (fun p : G × G => φ (p.2⁻¹ * g) * w g * (φ (p.2⁻¹ * p.1) * w p.1)) (μ.prod μ) :=
        (((hφ_cont.comp (continuous_inv.comp continuous_snd |>.mul continuous_const)).mul
          continuous_const).aestronglyMeasurable).mul
          ((hφ_cont.comp ((continuous_inv.comp continuous_snd).mul
            continuous_fst)).aestronglyMeasurable.mul hw1.aestronglyMeasurable.comp_fst)
      refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn _)]
      have hle : φ (p.2⁻¹ * g) * φ (p.2⁻¹ * p.1) ≤ Mφ ^ 2 := by
        rw [sq]; exact mul_le_mul (hMφ.2 _) (hMφ.2 _) (hφ_nn _) hMφ.1
      calc φ (p.2⁻¹ * g) * |w g| * (φ (p.2⁻¹ * p.1) * |w p.1|)
          = (φ (p.2⁻¹ * g) * φ (p.2⁻¹ * p.1)) * |w g| * |w p.1| := by ring
        _ ≤ Mφ ^ 2 * |w g| * |w p.1| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
              (abs_nonneg _)
    have hswap1 : ∀ g, ∫ h, (∫ u, φ (u⁻¹ * g) * w g * (φ (u⁻¹ * h) * w h) ∂μ) ∂μ =
        ∫ u, (φ (u⁻¹ * g) * w g) * (∫ h, φ (u⁻¹ * h) * w h ∂μ) ∂μ := fun g => by
      rw [integral_integral_swap (hint_uh g)]
      refine integral_congr_ae (Eventually.of_forall fun u => integral_const_mul _ _)
    simp_rw [hswap1]
    let ψ : G → ℝ := fun u => ∫ h, φ (u⁻¹ * h) * w h ∂μ
    have hψ_cont : Continuous ψ := by
      refine continuous_iff_continuousAt.mpr fun u₀ => ?_
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let η := ε / (‖w‖ + 1)
      have hη : 0 < η := div_pos hε (by linarith [norm_nonneg w])
      have hfc : Continuous (fun p : G × G => φ (p.1⁻¹ * p.2)) := by fun_prop
      have hloc : ∀ h : G, ∃ U₀ ∈ 𝓝[univ] u₀, ∃ V₀ ∈ 𝓝 h,
          ∀ h' ∈ V₀, ∀ u ∈ U₀, |φ (u⁻¹ * h') - φ (u₀⁻¹ * h')| ≤ η := by
        intro h
        have hpre : (fun p : G × G => φ (p.1⁻¹ * p.2)) ⁻¹' Metric.ball (φ (u₀⁻¹ * h)) (η / 2) ∈
            𝓝 (u₀, h) := hfc.continuousAt (Metric.ball_mem_nhds _ (half_pos hη))
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
        obtain ⟨Uu, hUu, Vh, hVh, hsub⟩ := hpre
        refine ⟨Uu, nhdsWithin_univ u₀ ▸ hUu, Vh, hVh, fun h' hh' u hu => ?_⟩
        have h1 : dist (φ (u⁻¹ * h')) (φ (u₀⁻¹ * h)) < η / 2 := hsub (mk_mem_prod hu hh')
        have h2 : dist (φ (u₀⁻¹ * h')) (φ (u₀⁻¹ * h)) < η / 2 :=
          hsub (mk_mem_prod (mem_of_mem_nhds hUu) hh')
        rw [← Real.dist_eq]
        exact ((dist_triangle_right _ _ _).trans_lt (add_lt_add h1 h2)).le.trans_eq (add_halves _)
      obtain ⟨U₀, hU₀, hUf⟩ := compact_uniform_slice (mem_univ u₀) hloc
      filter_upwards [nhdsWithin_univ u₀ ▸ hU₀] with u hu
      have hint_φ : ∀ v : G, Integrable (fun h => φ (v⁻¹ * h) * w h) μ := fun v =>
        (hw1.norm.const_mul Mφ).mono'
          ((hφ_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
            hw1.aestronglyMeasurable)
          (Eventually.of_forall fun h => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn _)]
            exact mul_le_mul_of_nonneg_right (hMφ.2 _) (abs_nonneg _))
      obtain ⟨_, hw_le⟩ := l1_norm_le_l2_prob μ w
      rw [Real.dist_eq]
      dsimp only [ψ]
      rw [← integral_sub (hint_φ u) (hint_φ u₀)]
      have hsub : ∀ h, φ (u⁻¹ * h) * w h - φ (u₀⁻¹ * h) * w h =
          (φ (u⁻¹ * h) - φ (u₀⁻¹ * h)) * w h := fun h => by ring
      simp_rw [hsub]
      calc |∫ h, (φ (u⁻¹ * h) - φ (u₀⁻¹ * h)) * w h ∂μ|
          ≤ ∫ h, |(φ (u⁻¹ * h) - φ (u₀⁻¹ * h)) * w h| ∂μ := by
            exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h, η * ‖w h‖ ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (hw1.norm.const_mul η) (Eventually.of_forall fun h => ?_)
            dsimp only; rw [abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hUf h u hu) (abs_nonneg _)
        _ = η * ∫ h, ‖w h‖ ∂μ := integral_const_mul _ _
        _ ≤ η * ‖w‖ := mul_le_mul_of_nonneg_left hw_le hη.le
        _ < η * (‖w‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hη
        _ = ε := div_mul_cancel₀ ε (by linarith [norm_nonneg w])
    obtain ⟨Mψ, hMψ⟩ : ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ u, |ψ u| ≤ Mψ := by
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
        (continuous_abs.comp hψ_cont).continuousOn
      exact ⟨|ψ u₀|, abs_nonneg _, fun u => hu₀ (mem_univ u)⟩
    have hint_gu : Integrable (fun p : G × G => φ (p.2⁻¹ * p.1) * w p.1 * ψ p.2) (μ.prod μ) := by
      have hdom : Integrable (fun p : G × G => (Mφ * Mψ) * ‖w p.1‖) (μ.prod μ) :=
        (hw1.norm.const_mul (Mφ * Mψ)).comp_fst μ
      have hmeas : AEStronglyMeasurable
          (fun p : G × G => φ (p.2⁻¹ * p.1) * w p.1 * ψ p.2) (μ.prod μ) :=
        ((hφ_cont.comp ((continuous_inv.comp continuous_snd).mul
          continuous_fst)).aestronglyMeasurable.mul hw1.aestronglyMeasurable.comp_fst).mul
          hψ_cont.aestronglyMeasurable.comp_snd
      refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn _)]
      calc φ (p.2⁻¹ * p.1) * |w p.1| * |ψ p.2|
          = (φ (p.2⁻¹ * p.1) * |ψ p.2|) * |w p.1| := by ring
        _ ≤ (Mφ * Mψ) * |w p.1| := mul_le_mul_of_nonneg_right
            (mul_le_mul (hMφ.2 _) (hMψ.2 _) (abs_nonneg _) hMφ.1) (abs_nonneg _)
    change 0 ≤ ∫ g, (∫ u, φ (u⁻¹ * g) * w g * ψ u ∂μ) ∂μ
    rw [integral_integral_swap hint_gu]
    refine integral_nonneg fun u => ?_
    rw [integral_mul_const]
    exact mul_self_nonneg (ψ u)

/-! ### 5. Second-countability and left-regular orthogonal representation on `L²(G)` -/

private lemma secondCountable_of_compact_charted {d : ℕ} (X : Type*)
    [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] :
    SecondCountableTopology X := by
  have hcov : ∀ x : X, x ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x).source :=
    fun x => mem_chart_source _ x
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
    (fun x => (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, hcov x⟩)
  let B_chart : X → Set (Set X) := fun x =>
    let e := chartAt (EuclideanSpace ℝ (Fin d)) x
    (fun U => e.source ∩ e ⁻¹' U) '' TopologicalSpace.countableBasis (EuclideanSpace ℝ (Fin d))
  let B : Set (Set X) := ⋃ x ∈ F, B_chart x
  have hB_cnt : B.Countable :=
    F.countable_toSet.biUnion fun x _ =>
      (TopologicalSpace.countable_countableBasis (EuclideanSpace ℝ (Fin d))).image _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro V hV
      obtain ⟨x, _, U, hU, rfl⟩ := mem_iUnion₂.mp hV
      exact (chartAt (EuclideanSpace ℝ (Fin d)) x).continuousOn.isOpen_inter_preimage
        (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source
        (TopologicalSpace.isOpen_of_mem_countableBasis hU)
    · intro z W hzW hW_open
      obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF (mem_univ z))
      let e := chartAt (EuclideanSpace ℝ (Fin d)) x
      have hopen_t : IsOpen (e.target ∩ e.symm ⁻¹' (e.source ∩ W)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter hW_open)
      have hmem_t : e z ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ W) :=
        ⟨e.map_source hzx, by
          change e.symm (e z) ∈ e.source ∩ W; rw [e.left_inv hzx]; exact ⟨hzx, hzW⟩⟩
      obtain ⟨U, hUB, hezU, hUsub⟩ :=
        (TopologicalSpace.isBasis_countableBasis
          (EuclideanSpace ℝ (Fin d))).exists_subset_of_mem_open
          hmem_t hopen_t
      refine ⟨e.source ∩ e ⁻¹' U, mem_iUnion₂.mpr ⟨x, hxF, U, hUB, rfl⟩, ⟨hzx, hezU⟩, ?_⟩
      rintro z' ⟨hz's, hz'U⟩
      have := (hUsub hz'U).2.2
      rwa [e.left_inv hz's] at this
  exact ⟨⟨B, hB_cnt, hB_basis.eq_generateFrom⟩⟩

private lemma mp_mulLeft {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsMulLeftInvariant μ] (a : G) :
    MeasurePreserving (MeasurableEquiv.mulLeft a) μ μ :=
  ⟨(MeasurableEquiv.mulLeft a).measurable, map_mul_left_eq_self μ a⟩

private def leftRegIso {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] :
    G →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) where
  toFun a :=
    let φ : G ≃ᵐ G := MeasurableEquiv.mulLeft a⁻¹
    have hmp : MeasurePreserving φ μ μ := mp_mulLeft μ a⁻¹
    { toLinearEquiv :=
        { toFun := fun w => Lp.compMeasurePreserving φ hmp w
          invFun := fun w =>
            Lp.compMeasurePreserving (MeasurableEquiv.mulLeft a) (mp_mulLeft μ a) w
          left_inv := fun w => by
            rw [Lp.ext_iff]
            filter_upwards [Lp.coeFn_compMeasurePreserving
                (Lp.compMeasurePreserving φ hmp w) (mp_mulLeft μ a),
              (mp_mulLeft μ a).quasiMeasurePreserving.ae_eq_comp
                (Lp.coeFn_compMeasurePreserving w hmp)] with g h1 h2
            rw [h1, Function.comp_apply]
            have h2' : Lp.compMeasurePreserving φ hmp w (a * g) = w (a⁻¹ * (a * g)) := h2
            change Lp.compMeasurePreserving φ hmp w (a * g) = w g
            rw [h2', inv_mul_cancel_left]
          right_inv := fun w => by
            rw [Lp.ext_iff]
            filter_upwards [Lp.coeFn_compMeasurePreserving
                (Lp.compMeasurePreserving (MeasurableEquiv.mulLeft a)
                  (mp_mulLeft μ a) w) hmp,
              hmp.quasiMeasurePreserving.ae_eq_comp
                (Lp.coeFn_compMeasurePreserving w (mp_mulLeft μ a))] with g h1 h2
            rw [h1, Function.comp_apply]
            have h2' : Lp.compMeasurePreserving (MeasurableEquiv.mulLeft a)
                (mp_mulLeft μ a) w (a⁻¹ * g) = w (a * (a⁻¹ * g)) := h2
            change Lp.compMeasurePreserving (MeasurableEquiv.mulLeft a)
              (mp_mulLeft μ a) w (a⁻¹ * g) = w g
            rw [h2', mul_inv_cancel_left]
          map_add' := fun w₁ w₂ => map_add (Lp.compMeasurePreservingₗ ℝ φ hmp) w₁ w₂
          map_smul' := fun c w => map_smul (Lp.compMeasurePreservingₗ ℝ φ hmp) c w }
      norm_map' := fun w => Lp.norm_compMeasurePreserving w hmp }
  map_one' := by
    ext1 w
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_compMeasurePreserving w (mp_mulLeft μ (1 : G)⁻¹)]
      with g hg
    simpa using hg
  map_mul' a b := by
    ext1 w
    rw [Lp.ext_iff]
    have hmpa := mp_mulLeft μ a⁻¹
    have hmpb := mp_mulLeft μ b⁻¹
    have hmpab := mp_mulLeft μ (a * b)⁻¹
    filter_upwards [Lp.coeFn_compMeasurePreserving w hmpab,
      Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (MeasurableEquiv.mulLeft b⁻¹) hmpb w) hmpa,
      hmpa.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving w hmpb)]
      with g h1 h2 h3
    change Lp.compMeasurePreserving (MeasurableEquiv.mulLeft (a * b)⁻¹) hmpab w g =
      Lp.compMeasurePreserving (MeasurableEquiv.mulLeft a⁻¹) hmpa
        (Lp.compMeasurePreserving (MeasurableEquiv.mulLeft b⁻¹) hmpb w) g
    rw [h1, h2, Function.comp_apply]
    have h3' : Lp.compMeasurePreserving (MeasurableEquiv.mulLeft b⁻¹) hmpb w (a⁻¹ * g) =
        w (b⁻¹ * (a⁻¹ * g)) := h3
    change w ((a * b)⁻¹ * g) =
      Lp.compMeasurePreserving (MeasurableEquiv.mulLeft b⁻¹) hmpb w (a⁻¹ * g)
    rw [h3', mul_inv_rev, mul_assoc]

private lemma leftRegIso_ae_of_ae {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] (a : G) (w : Lp ℝ 2 μ) {fw : G → ℝ}
    (hfw : (w : G → ℝ) =ᵐ[μ] fw) :
    (leftRegIso μ a w : G → ℝ) =ᵐ[μ] fun g => fw (a⁻¹ * g) := by
  have hmp := mp_mulLeft μ a⁻¹
  exact (Lp.coeFn_compMeasurePreserving w hmp).trans (hmp.quasiMeasurePreserving.ae_eq_comp hfw)

/-! ### 6. Peter-Weyl `C¹`-approximation of a smooth scalar function by a matrix coefficient -/

private lemma convex_range_quadrant (n : ℕ) :
    Convex ℝ (range (modelWithCornersEuclideanQuadrant n)) := by
  have hr : range (modelWithCornersEuclideanQuadrant n) =
      { y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ y i } := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩; exact q.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  rw [hr]
  intro y₁ hy₁ y₂ hy₂ a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hy₁ i)) (mul_nonneg hb (hy₂ i))

private lemma euclid_sum_single {k : ℕ} (c : Fin k → ℝ) (i : Fin k) :
    (∑ j : Fin k, c j • EuclideanSpace.single j (1 : ℝ)).ofLp i = c i := by
  have h : (∑ j : Fin k, c j • EuclideanSpace.single j (1 : ℝ)).ofLp =
      ∑ j : Fin k, (c j • EuclideanSpace.single j (1 : ℝ)).ofLp :=
    map_sum (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap _ _
  rw [h, Finset.sum_apply]
  simp

private lemma uniform_nhds_one_of_compact {G Y : Type*} [One G] [TopologicalSpace G]
    [TopologicalSpace Y] [CompactSpace Y] {Φ : G → Y → ℝ}
    (hΦ : Continuous (fun p : G × Y => Φ p.1 p.2)) (h1 : ∀ y, Φ 1 y = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ 𝓝 (1 : G), ∀ h ∈ W, ∀ y : Y, Φ h y ≤ η := by
  have hloc : ∀ y : Y, ∃ U ∈ 𝓝[univ] (1 : G), ∃ V ∈ 𝓝 y, ∀ y' ∈ V, ∀ h ∈ U, Φ h y' ≤ η := by
    intro y
    have hpre : (fun p : G × Y => Φ p.1 p.2) ⁻¹' Iio η ∈ 𝓝 ((1 : G), y) :=
      hΦ.continuousAt (isOpen_Iio.mem_nhds (by dsimp only; rw [h1 y]; exact hη))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U, hU, V, hV, hUV⟩ := hpre
    exact ⟨U, nhdsWithin_univ (1 : G) ▸ hU, V, hV,
      fun y' hy' h hh => le_of_lt (hUV (mk_mem_prod hh hy'))⟩
  obtain ⟨W, hW, hWu⟩ := compact_uniform_slice (mem_univ (1 : G)) hloc
  exact ⟨W, nhdsWithin_univ (1 : G) ▸ hW, fun h hh y => hWu y h hh⟩

private lemma peter_weyl_scalar_c1_approx {d n m : ℕ} (G : Type*) (M : Type*)
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    [Measure.IsOpenPosMeasure μ]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G]
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanQuadrant n) M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]
    [MulAction G M]
    (hact : ContMDiff
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod (modelWithCornersEuclideanQuadrant n))
      (modelWithCornersEuclideanQuadrant n) ∞ (fun p : G × M => p.1 • p.2))
    (γ : Fin m → EuclideanSpace ℝ (Fin n) → M)
    (B S' : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hB_cp : ∀ j, IsCompact (B j))
    (hBS' : ∀ j, B j ⊆ S' j)
    (hS'_conv : ∀ j, Convex ℝ (S' j))
    (hS'_uniq : ∀ j, UniqueDiffOn ℝ (S' j))
    (hγ_sm : ∀ j, ∀ y ∈ S' j,
      ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (modelWithCornersEuclideanQuadrant n) ∞ (γ j) (S' j) y)
    (u : M → ℝ) (hu : ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ) ∞ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ)
      (ρ : G →* (EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)))
      (f : M → EuclideanSpace ℝ (Fin N))
      (ℓ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ),
      ContMDiff
        (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
        (fun p : G × EuclideanSpace ℝ (Fin N) => ρ p.1 p.2) ∧
      ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f ∧
      (∀ (a : G) (z : M), f (a • z) = ρ a (f z)) ∧
      (∀ z : M, |ℓ (f z) - u z| < ε) ∧
      (∀ (j : Fin m), ∀ y ∈ B j,
        ‖fderivWithin ℝ (fun y' => ℓ (f (γ j y'))) (S' j) y -
          fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y‖ < ε) := by
  let IG := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let IM := modelWithCornersEuclideanQuadrant n
  let EN := EuclideanSpace ℝ (Fin n)
  have hconv_IM : Convex ℝ (range IM) := convex_range_quadrant n
  have _ : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul IG ∞ (G := G)).continuous
      continuous_inv := (contMDiff_inv IG ∞ (G := G)).continuous }
  have hU_act : ContMDiff (IG.prod IM) 𝓘(ℝ, ℝ) ∞ (fun p : G × M => u (p.1⁻¹ • p.2)) := by
    have hinv1 : ContMDiff (IG.prod IM) IG ∞ (fun p : G × M => p.1⁻¹) :=
      (contMDiff_inv IG ∞ (G := G)).comp contMDiff_fst
    exact hu.comp (hact.comp (hinv1.prodMk contMDiff_snd))
  -- Joint smoothness and derivative continuity on charts
  have hD_cont : ∀ j : Fin m, ContinuousOn
      (fun p : G × EN => fderivWithin ℝ (fun y' => u (p.1⁻¹ • γ j y')) (S' j) p.2)
      (univ ×ˢ S' j) := by
    intro j ⟨h₀, y₀⟩ ⟨_, hy₀⟩
    let eG := chartAt (EuclideanSpace ℝ (Fin d)) h₀
    have hh₀ : h₀ ∈ eG.source := mem_chart_source _ h₀
    let Φ : EuclideanSpace ℝ (Fin d) × EN → ℝ := fun q => u ((eG.symm q.1)⁻¹ • γ j q.2)
    have hΦ : ContDiffOn ℝ ∞ Φ (eG.target ×ˢ S' j) := by
      rintro ⟨w, y⟩ ⟨hw, hy⟩
      have hwG := contMDiffOn_chart_symm (I := IG) (n := ∞) (x := h₀) w (by simpa using hw)
      let EP := EuclideanSpace ℝ (Fin d) × EN
      have hp1 : ContMDiffWithinAt 𝓘(ℝ, EP) IG ∞ Prod.fst (eG.target ×ˢ S' j) (w, y) :=
        contDiff_fst.contDiffWithinAt.contMDiffWithinAt
      have hp2 : ContMDiffWithinAt 𝓘(ℝ, EP) 𝓘(ℝ, EN) ∞ Prod.snd (eG.target ×ˢ S' j) (w, y) :=
        contDiff_snd.contDiffWithinAt.contMDiffWithinAt
      have h1 : ContMDiffWithinAt 𝓘(ℝ, EP) (IG.prod IM) ∞
          (fun q : EP => (eG.symm q.1, γ j q.2)) (eG.target ×ˢ S' j) (w, y) :=
        (ContMDiffWithinAt.comp (t := eG.target) (w, y) hwG hp1 fun q hq => hq.1).prodMk
          (ContMDiffWithinAt.comp (t := S' j) (w, y) (hγ_sm j y hy) hp2 fun q hq => hq.2)
      exact ((hU_act (eG.symm w, γ j y)).comp_contMDiffWithinAt (w, y) h1).contDiffWithinAt
    let e1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => EN) ℝ ≃ₗᵢ[ℝ] (EN →L[ℝ] ℝ) :=
      continuousMultilinearCurryFin1 ℝ EN ℝ
    have hc1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EN =>
        fderivWithin ℝ (fun y' => Φ (q.1, y')) (S' j) q.2) (eG.target ×ˢ S' j) := by
      refine (e1.continuous.comp_continuousOn
        (continuousOn_iteratedFDerivWithin_snd eG.open_target (hS'_uniq j) hΦ 1)).congr ?_
      intro q hq
      ext v
      exact (iteratedFDerivWithin_one_apply (hS'_uniq j q.2 hq.2) (fun _ => v)).symm
    have hmc : ContinuousWithinAt (fun p : G × EN => (eG p.1, p.2))
        (eG.source ×ˢ S' j) (h₀, y₀) :=
      ((eG.continuousAt hh₀).continuousWithinAt.comp continuousWithinAt_fst
        fun p hp => hp.1).prodMk continuousWithinAt_snd
    have hc_sub : ContinuousWithinAt
        (fun p : G × EN => fderivWithin ℝ (fun y' => u (p.1⁻¹ • γ j y')) (S' j) p.2)
        (eG.source ×ˢ S' j) (h₀, y₀) :=
      cwa_comp_congr (hc1 (eG h₀, y₀) ⟨eG.map_source hh₀, hy₀⟩) hmc
        (fun p hp => Set.mk_mem_prod (eG.map_source hp.1) hp.2)
        (fun p hp => by dsimp only [Φ]; rw [eG.left_inv hp.1])
        (by dsimp only [Φ]; rw [eG.left_inv hh₀])
    exact hc_sub.mono_of_mem_nhdsWithin (nhdsWithin_prod_mem (eG.open_source.mem_nhds hh₀))
  have hD_has : ∀ (j : Fin m) (h : G), ∀ y ∈ S' j,
      HasFDerivWithinAt (fun y' => u (h⁻¹ • γ j y'))
        (fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y) (S' j) y := by
    intro j h y hy
    have hcd : ContDiffWithinAt ℝ ∞ (fun y' => u (h⁻¹ • γ j y')) (S' j) y := by
      have h1 : ContMDiffWithinAt 𝓘(ℝ, EN) (IG.prod IM) ∞ (fun y' => (h, γ j y')) (S' j) y :=
        (contMDiffWithinAt_const (c := h)).prodMk (hγ_sm j y hy)
      have h2 : ContMDiffAt (IG.prod IM) 𝓘(ℝ, ℝ) ∞ (fun p : G × M => u (p.1⁻¹ • p.2))
          (h, γ j y) := hU_act _
      exact (h2.comp_contMDiffWithinAt y h1).contDiffWithinAt
    exact (hcd.differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  -- Step 1: Choose W ∈ 𝓝 1 with uniform C⁰ and C¹ oscillation < ε / 2
  have hW₀_ex : ∃ W₀ ∈ 𝓝 (1 : G), ∀ h ∈ W₀, ∀ z : M, |u (h⁻¹ • z) - u z| ≤ ε / 2 := by
    have hloc : ∀ z : M, ∃ U ∈ 𝓝[univ] (1 : G), ∃ V ∈ 𝓝 z,
        ∀ z' ∈ V, ∀ h ∈ U, |u (h⁻¹ • z') - u z'| ≤ ε / 2 := by
      intro z
      have hc : Continuous (fun p : G × M => |u (p.1⁻¹ • p.2) - u p.2|) :=
        continuous_abs.comp (hU_act.continuous.sub (hu.continuous.comp continuous_snd))
      have hpre : (fun p : G × M => |u (p.1⁻¹ • p.2) - u p.2|) ⁻¹' Iio (ε / 2) ∈
          𝓝 ((1 : G), z) :=
        hc.continuousAt (isOpen_Iio.mem_nhds (by simp [half_pos hε]))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨U, hU, V, hV, hUV⟩ := hpre
      exact ⟨U, nhdsWithin_univ (1 : G) ▸ hU, V, hV,
        fun z' hz' h hh => le_of_lt (hUV (mk_mem_prod hh hz'))⟩
    obtain ⟨W₀, hW₀, hW₀u⟩ := compact_uniform_slice (mem_univ (1 : G)) hloc
    exact ⟨W₀, nhdsWithin_univ (1 : G) ▸ hW₀, fun h hh z => hW₀u z h hh⟩
  obtain ⟨W₀, hW₀, hW₀u⟩ := hW₀_ex
  have hW₁_ex : ∀ j : Fin m, ∃ Wj ∈ 𝓝 (1 : G), ∀ h ∈ Wj, ∀ y ∈ B j,
      ‖fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y -
        fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y‖ ≤ ε / 2 := by
    intro j
    have _ : CompactSpace (B j) := isCompact_iff_compactSpace.mp (hB_cp j)
    have hdiff_c : Continuous (fun p : G × B j =>
        ‖fderivWithin ℝ (fun y' => u (p.1⁻¹ • γ j y')) (S' j) p.2.1 -
          fderivWithin ℝ (fun y' => u (γ j y')) (S' j) p.2.1‖) := by
      have hcL : Continuous (fun p : G × B j =>
          fderivWithin ℝ (fun y' => u (p.1⁻¹ • γ j y')) (S' j) p.2.1) :=
        (hD_cont j).comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp
          continuous_snd)) fun p => ⟨mem_univ p.1, hBS' j p.2.2⟩
      have hcR : Continuous (fun p : G × B j =>
          fderivWithin ℝ (fun y' => u (γ j y')) (S' j) p.2.1) := by
        have hmp : Continuous (fun p : G × B j => ((1 : G), p.2.1)) :=
          continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)
        have hc1 := (hD_cont j).comp_continuous hmp fun p => ⟨mem_univ 1, hBS' j p.2.2⟩
        exact hc1.congr fun p => by dsimp only [Function.comp_apply]; simp only [inv_one, one_smul]
      exact (hcL.sub hcR).norm
    obtain ⟨Wj, hWj, hWju⟩ := uniform_nhds_one_of_compact
      (Φ := fun (h : G) (y : B j) =>
        ‖fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y.1 -
          fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y.1‖)
      hdiff_c (fun y => by rw [inv_one]; simp only [one_smul, sub_self, norm_zero])
      (half_pos hε)
    exact ⟨Wj, hWj, fun h hh y hy => hWju h hh ⟨y, hy⟩⟩
  choose W₁ hW₁ hW₁u using hW₁_ex
  let W : Set G := W₀ ∩ ⋂ j : Fin m, W₁ j
  have hW : W ∈ 𝓝 (1 : G) := Filter.inter_mem hW₀ (Filter.iInter_mem.mpr hW₁)
  -- Step 2: Smooth left-invariant PSD kernel K and compact operator T on L²(G)
  obtain ⟨K, hK_sm, hK_nn, hK_sym, hK_left, _, hK₂_all, hK_psd⟩ :=
    exists_smooth_psd_kernel (d := d) G μ hW
  obtain ⟨M_K, T₀, T, hMK, hKb, hT₀_def, hT₀_bd, hT_ae, hT_sym, hT_comp⟩ :=
    kernel_op_properties μ K hK_sm.continuous hK_sym
  let K₂ : G → ℝ := fun h => ∫ g, K 1 g * K g h ∂μ
  obtain ⟨hK₂_nn, hK₂_int, hK₂_supp⟩ :
      (∀ h, 0 ≤ K₂ h) ∧ (∫ h, K₂ h ∂μ = 1) ∧ (∀ h, K₂ h ≠ 0 → h ∈ W) := hK₂_all
  have hT_pos : ∀ w : Lp ℝ 2 μ, 0 ≤ @inner ℝ (Lp ℝ 2 μ) _ (T w) w :=
    hK_psd T fun w => (hT_ae w).trans (Eventually.of_forall fun g => hT₀_def w g)
  -- Uniform C⁰ and C¹ bounds on u
  obtain ⟨M₀, hM₀, hu_bd⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z : M, |u z| ≤ M₀ := by
    by_cases hne : Nonempty M
    · obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
        (continuous_abs.comp hu.continuous).continuousOn
      exact ⟨|u z₀|, abs_nonneg _, fun z => hz₀ (mem_univ z)⟩
    · exact ⟨0, le_rfl, fun z => False.elim (hne ⟨z⟩)⟩
  obtain ⟨M₁, hM₁, hD_bd⟩ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ (j : Fin m) (h : G), ∀ y ∈ B j,
      ‖fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y‖ ≤ M₁ := by
    have hper : ∀ j : Fin m, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (h : G), ∀ y ∈ B j,
        ‖fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y‖ ≤ Cj := by
      intro j
      have hcp : IsCompact ((univ : Set G) ×ˢ B j) := isCompact_univ.prod (hB_cp j)
      have hc : ContinuousOn (fun p : G × EN =>
          ‖fderivWithin ℝ (fun y' => u (p.1⁻¹ • γ j y')) (S' j) p.2‖) (univ ×ˢ B j) :=
        ((hD_cont j).mono (prod_mono Subset.rfl (hBS' j))).norm
      obtain ⟨Cj, hCj⟩ := (hcp.image_of_continuousOn hc).bddAbove
      exact ⟨max Cj 0, le_max_right _ _, fun h y hy =>
        (hCj ⟨(h, y), ⟨mem_univ h, hy⟩, rfl⟩).trans (le_max_left _ _)⟩
    choose Cj hCj_nn hCj using hper
    refine ⟨∑ j : Fin m, Cj j, Finset.sum_nonneg fun j _ => hCj_nn j, fun j h y hy =>
      (hCj j h y hy).trans (Finset.single_le_sum (fun i _ => hCj_nn i) (Finset.mem_univ j))⟩
  -- Step 3: Finite-dimensional spectral subspace V of T
  let δ : ℝ := ε / (4 * (M_K + 1) * (M₀ + M₁ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Λ, hΛ, hV_all⟩ := compact_psd_spectral_truncation T hT_sym hT_pos hT_comp hδ
  let E : ℝ → Submodule ℝ (Lp ℝ 2 μ) :=
    fun lam => LinearMap.ker (T.toLinearMap - lam • LinearMap.id)
  let V : Submodule ℝ (Lp ℝ 2 μ) := ⨆ lam ∈ Λ, E lam
  have hV_fd : FiniteDimensional ℝ V := hV_all.1
  have hV_tail : ∀ w ∈ Vᗮ, ‖T w‖ ≤ δ * ‖w‖ := hV_all.2
  -- Left-regular action commutes with T and preserves V
  let L := leftRegIso μ
  have hT₀_L : ∀ (a : G) (w : Lp ℝ 2 μ) (g : G), T₀ (L a w) g = T₀ w (a⁻¹ * g) := by
    intro a w g
    rw [hT₀_def, hT₀_def]
    have hae : (fun h => K g h * (L a w) h) =ᵐ[μ] fun h => K g h * w (a⁻¹ * h) := by
      filter_upwards [leftRegIso_ae_of_ae μ a w EventuallyEq.rfl] with h hh
      rw [hh]
    rw [integral_congr_ae hae]
    have hchg := integral_mul_left_eq_self (μ := μ) (fun h => K (a * (a⁻¹ * g)) (a * h) * w h) a⁻¹
    simp only [mul_inv_cancel_left] at hchg
    rw [hchg]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    dsimp only
    have hk := hK_left a (a⁻¹ * g) h
    rw [mul_inv_cancel_left] at hk
    rw [hk]
  have hT_L : ∀ (a : G) (w : Lp ℝ 2 μ), T (L a w) = L a (T w) := by
    intro a w
    rw [Lp.ext_iff]
    filter_upwards [hT_ae (L a w), leftRegIso_ae_of_ae μ a (T w) (hT_ae w)] with g h1 h2
    rw [h1, h2, hT₀_L]
  have hV_Tinv : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    refine submodule_biSup_ind Λ E (P := fun z => T z ∈ V) (by simp)
      (fun x y hx hy => by rw [map_add]; exact V.add_mem hx hy)
      (fun lam hm z hzE => ?_) hv
    have hTz : T z = lam • z := sub_eq_zero.mp (LinearMap.mem_ker.mp hzE)
    rw [hTz]; exact V.smul_mem lam (le_biSup E hm hzE)
  have hV_Linv : ∀ (a : G), ∀ v ∈ V, L a v ∈ V := by
    intro a v hv
    refine submodule_biSup_ind Λ E (P := fun z => L a z ∈ V) (by simp)
      (fun x y hx hy => by rw [map_add]; exact V.add_mem hx hy)
      (fun lam hm z hzE => ?_) hv
    have hTz : T z = lam • z := sub_eq_zero.mp (LinearMap.mem_ker.mp hzE)
    have hLz : L a z ∈ E lam := by
      rw [LinearMap.mem_ker]
      change T (L a z) - lam • L a z = 0
      rw [hT_L, hTz, map_smul, sub_self]
    exact le_biSup E hm hLz
  -- Smoothness of T₀ w for every w ∈ L²(G) and smooth representatives on V
  have hT₀_sm : ∀ w : Lp ℝ 2 μ, ContMDiff IG 𝓘(ℝ, ℝ) ∞ (fun g => T₀ w g) := by
    intro w
    obtain ⟨hw1, _⟩ := l1_norm_le_l2_prob μ w
    intro g₀
    let eG := chartAt (EuclideanSpace ℝ (Fin d)) g₀
    have hg₀ : g₀ ∈ eG.source := mem_chart_source _ g₀
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp eG.open_target (eG g₀) (eG.map_source hg₀)
    let ED := EuclideanSpace ℝ (Fin d)
    let s : Set ED := Metric.ball (eG g₀) r
    have hs_open : IsOpen s := Metric.isOpen_ball
    have hs_conv : Convex ℝ s := convex_ball _ r
    have hs_uniq : UniqueDiffOn ℝ s := hs_open.uniqueDiffOn
    -- Use signed measure split w = w⁺ - w⁻ weighted against μ, or finite measure with density |w|
    let wPos : G → ℝ := fun h => max (w h) 0
    let wNeg : G → ℝ := fun h => max (-(w h)) 0
    have hwP_int : Integrable wPos μ := hw1.pos_part
    have hwN_int : Integrable wNeg μ := hw1.neg_part
    let μP : Measure G := μ.withDensity fun h => ENNReal.ofReal (wPos h)
    let μN : Measure G := μ.withDensity fun h => ENNReal.ofReal (wNeg h)
    have _ : IsFiniteMeasure μP := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hwP_int
          (Eventually.of_forall fun _ => le_max_right _ _)]
      exact ENNReal.ofReal_lt_top⟩
    have _ : IsFiniteMeasure μN := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hwN_int
          (Eventually.of_forall fun _ => le_max_right _ _)]
      exact ENNReal.ofReal_lt_top⟩
    let kLoc : G → ED → ℝ := fun h y => K (eG.symm y) h
    have hk_sm : ∀ h : G, ContDiffOn ℝ ∞ (kLoc h) s := fun h y hy => by
      have hyG := (contMDiffOn_chart_symm (I := IG) (n := ∞) (x := g₀) y
        (by simpa using hrt hy)).mono hrt
      exact (ContMDiffAt.comp_contMDiffWithinAt y (hK_sm (eG.symm y, h))
        (hyG.prodMk (contMDiffWithinAt_const (c := h)))).contDiffWithinAt
    have hk_cont : ∀ k : ℕ, ContinuousOn
        (fun p : G × ED => iteratedFDerivWithin ℝ k (kLoc p.1) s p.2) (univ ×ˢ s) := by
      intro k ⟨h₀, y₀⟩ ⟨_, hy₀⟩
      let eH := chartAt ED h₀
      have hh₀ : h₀ ∈ eH.source := mem_chart_source _ h₀
      let Φ : ED × ED → ℝ := fun q => K (eG.symm q.2) (eH.symm q.1)
      have hΦ : ContDiffOn ℝ ∞ Φ (eH.target ×ˢ s) := by
        rintro ⟨z, y⟩ ⟨hz, hy⟩
        have hzH := contMDiffOn_chart_symm (I := IG) (n := ∞) (x := h₀) z (by simpa using hz)
        have hyG := (contMDiffOn_chart_symm (I := IG) (n := ∞) (x := g₀) y
          (by simpa using hrt hy)).mono hrt
        let EP := ED × ED
        have hp1 : ContMDiffWithinAt 𝓘(ℝ, EP) IG ∞ Prod.fst (eH.target ×ˢ s) (z, y) :=
          contDiff_fst.contDiffWithinAt.contMDiffWithinAt
        have hp2 : ContMDiffWithinAt 𝓘(ℝ, EP) IG ∞ Prod.snd (eH.target ×ˢ s) (z, y) :=
          contDiff_snd.contDiffWithinAt.contMDiffWithinAt
        have h1 : ContMDiffWithinAt 𝓘(ℝ, EP) (IG.prod IG) ∞
            (fun q : EP => (eG.symm q.2, eH.symm q.1)) (eH.target ×ˢ s) (z, y) :=
          (ContMDiffWithinAt.comp (t := s) (z, y) hyG hp2 fun q hq => hq.2).prodMk
            (ContMDiffWithinAt.comp (t := eH.target) (z, y) hzH hp1 fun q hq => hq.1)
        exact ((hK_sm (eG.symm y, eH.symm z)).comp_contMDiffWithinAt (z, y) h1).contDiffWithinAt
      have hcΦ := continuousOn_iteratedFDerivWithin_snd eH.open_target hs_uniq hΦ k
      have hmc : ContinuousWithinAt (fun p : G × ED => (eH p.1, p.2))
          (eH.source ×ˢ s) (h₀, y₀) :=
        ((eH.continuousAt hh₀).continuousWithinAt.comp continuousWithinAt_fst
          fun p hp => hp.1).prodMk continuousWithinAt_snd
      have hc_sub : ContinuousWithinAt
          (fun p : G × ED => iteratedFDerivWithin ℝ k (kLoc p.1) s p.2)
          (eH.source ×ˢ s) (h₀, y₀) :=
        cwa_comp_congr (hcΦ (eH h₀, y₀) ⟨eH.map_source hh₀, hy₀⟩) hmc
          (fun p hp => Set.mk_mem_prod (eH.map_source hp.1) hp.2)
          (fun p hp => by dsimp only [Φ, kLoc]; rw [eH.left_inv hp.1])
          (by dsimp only [Φ, kLoc]; rw [eH.left_inv hh₀])
      exact hc_sub.mono_of_mem_nhdsWithin (nhdsWithin_prod_mem (eH.open_source.mem_nhds hh₀))
    have hcd : ContDiffOn ℝ ∞ (fun y => (∫ h, kLoc h y ∂μP) - ∫ h, kLoc h y ∂μN) s :=
      (contDiffOn_param_integral μP hs_conv hs_uniq hk_sm hk_cont).sub
        (contDiffOn_param_integral μN hs_conv hs_uniq hk_sm hk_cont)
    have heq_y : ∀ y ∈ s,
        (∫ h, kLoc h y ∂μP) - (∫ h, kLoc h y ∂μN) = T₀ w (eG.symm y) := by
      intro y _
      have hk_meas : AEStronglyMeasurable (fun h => kLoc h y) μ :=
        (hK_sm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hP : ∫ h, kLoc h y ∂μP = ∫ h, wPos h * kLoc h y ∂μ := by
        dsimp only [μP]
        rw [integral_withDensity_eq_integral_toReal_smul₀ hwP_int.aemeasurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun h => ?_)
        dsimp only [smul_eq_mul]
        rw [ENNReal.toReal_ofReal (le_max_right (w h) 0)]
      have hN : ∫ h, kLoc h y ∂μN = ∫ h, wNeg h * kLoc h y ∂μ := by
        dsimp only [μN]
        rw [integral_withDensity_eq_integral_toReal_smul₀ hwN_int.aemeasurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun h => ?_)
        dsimp only [smul_eq_mul]
        rw [ENNReal.toReal_ofReal (le_max_right (-(w h)) 0)]
      have hiP : Integrable (fun h => wPos h * kLoc h y) μ :=
        (hwP_int.const_mul M_K).mono' (hwP_int.aestronglyMeasurable.mul hk_meas)
          (Eventually.of_forall fun h => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hKb _ _) (le_max_right _ _))
      have hiN : Integrable (fun h => wNeg h * kLoc h y) μ :=
        (hwN_int.const_mul M_K).mono' (hwN_int.aestronglyMeasurable.mul hk_meas)
          (Eventually.of_forall fun h => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hKb _ _) (le_max_right _ _))
      rw [hP, hN, ← integral_sub hiP hiN, hT₀_def]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      have hsplit : wPos h - wNeg h = w h := max_zero_sub_eq_self (w h)
      calc wPos h * kLoc h y - wNeg h * kLoc h y
          = (wPos h - wNeg h) * K (eG.symm y) h := by ring
        _ = K (eG.symm y) h * w h := by rw [hsplit, mul_comm]
    let Wg : Set G := eG.source ∩ eG ⁻¹' s
    have hWg_open : IsOpen Wg :=
      eG.continuousOn.isOpen_inter_preimage eG.open_source hs_open
    have hg₀W : g₀ ∈ Wg := ⟨hg₀, Metric.mem_ball_self hr⟩
    exact ((hcd.contDiffAt (hs_open.mem_nhds (Metric.mem_ball_self hr))).contMDiffAt.comp g₀
      ((contMDiffOn_chart (I := IG) (n := ∞) (x := g₀)).contMDiffAt
        (eG.open_source.mem_nhds hg₀))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hWg_open.mem_nhds hg₀W) fun g hg => by
        rw [Function.comp_apply, heq_y (eG g) hg.2, eG.left_inv hg.1])
  have hV_smooth_rep : ∀ v ∈ V, ∃ fv : G → ℝ,
      ContMDiff IG 𝓘(ℝ, ℝ) ∞ fv ∧ (v : G → ℝ) =ᵐ[μ] fv := by
    intro v hv
    refine submodule_biSup_ind Λ E
      (P := fun z => ∃ fz : G → ℝ, ContMDiff IG 𝓘(ℝ, ℝ) ∞ fz ∧ (z : G → ℝ) =ᵐ[μ] fz)
      ⟨fun _ => 0, contMDiff_const, Lp.coeFn_zero ℝ 2 μ⟩
      (fun x y ⟨fx, hfx, hax⟩ ⟨fy, hfy, hay⟩ =>
        ⟨fun g => fx g + fy g, hfx.add hfy,
          (Lp.coeFn_add x y).trans
            (by filter_upwards [hax, hay] with g h1 h2; exact congr_arg₂ (· + ·) h1 h2)⟩)
      (fun lam hm z hzE => ?_) hv
    have hlam_pos : 0 < lam := hδ.trans (hΛ lam hm)
    have hTz : T z = lam • z := sub_eq_zero.mp (LinearMap.mem_ker.mp hzE)
    have hz_eq : z = lam⁻¹ • T z := by
      rw [hTz, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
    refine ⟨fun g => lam⁻¹ * T₀ z g, cmd_mul contMDiff_const (hT₀_sm z), ?_⟩
    have h1 : (z : G → ℝ) =ᵐ[μ] ((lam⁻¹ • T z : Lp ℝ 2 μ) : G → ℝ) := by rw [← hz_eq]
    refine h1.trans ((Lp.coeFn_smul lam⁻¹ (T z)).trans ?_)
    filter_upwards [hT_ae z] with g hg
    simp [hg]
  -- Step 4: Construct orthogonal representation ρ on EuclideanSpace ℝ (Fin N), f, and ℓ
  let N : ℕ := Module.finrank ℝ V
  let bV : OrthonormalBasis (Fin N) ℝ V := stdOrthonormalBasis ℝ V
  let eV : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := bV.repr
  let LV : G →* (V ≃ₗᵢ[ℝ] V) :=
    { toFun := fun a =>
        { toLinearEquiv :=
            { toFun := fun v => ⟨L a v.1, hV_Linv a v.1 v.2⟩
              invFun := fun v => ⟨L a⁻¹ v.1, hV_Linv a⁻¹ v.1 v.2⟩
              left_inv := fun v => Subtype.ext (by
                have h := congr_arg (fun φ => φ v.1) (map_mul L a⁻¹ a)
                rw [inv_mul_cancel, map_one] at h; exact h.symm)
              right_inv := fun v => Subtype.ext (by
                have h := congr_arg (fun φ => φ v.1) (map_mul L a a⁻¹)
                rw [mul_inv_cancel, map_one] at h; exact h.symm)
              map_add' := fun v₁ v₂ => Subtype.ext (map_add (L a) v₁.1 v₂.1)
              map_smul' := fun c v => Subtype.ext (map_smul (L a) c v.1) }
          norm_map' := fun v => (L a).norm_map v.1 }
      map_one' := by ext1 v; apply Subtype.ext; simp [map_one]
      map_mul' := fun a b => by
        ext1 v; apply Subtype.ext
        exact congr_arg (fun φ => φ v.1) (map_mul L a b) }
  let ρ : G →* (EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :=
    { toFun := fun a => eV.symm.trans ((LV a).trans eV)
      map_one' := by ext1 ξ; simp [map_one]
      map_mul' := fun a b => by
        ext1 ξ
        change eV (LV (a * b) (eV.symm ξ)) = eV (LV a (eV.symm (eV (LV b (eV.symm ξ)))))
        simp [map_mul] }
  choose fb hfb_sm hfb_ae using fun p : Fin N => hV_smooth_rep (bV p).1 (bV p).2
  -- Matrix entries of ρ are C^∞, hence (a, ξ) ↦ ρ a ξ is C^∞
  have hρ_entry : ∀ (p q : Fin N) (a : G),
      @inner ℝ V _ (bV p) (LV a (bV q)) = ∫ g, fb p g * fb q (a⁻¹ * g) ∂μ := by
    intro p q a
    change @inner ℝ (Lp ℝ 2 μ) _ (bV p).1 (L a (bV q).1) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfb_ae p, leftRegIso_ae_of_ae μ a (bV q).1 (hfb_ae q)] with g hp hq
    rw [RCLike.inner_apply, conj_trivial, hp, hq, mul_comm]
  have hρ_sm : ContMDiff (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      (fun r : G × EuclideanSpace ℝ (Fin N) => ρ r.1 r.2) := by
    have hentry_sm : ∀ p q : Fin N,
        ContMDiff IG 𝓘(ℝ, ℝ) ∞ (fun a : G => @inner ℝ V _ (bV p) (LV a (bV q))) := by
      intro p q
      have hsm : ContMDiff (IG.prod IG) 𝓘(ℝ, ℝ) ∞
          (fun r : G × G => fb p r.1 * fb q (r.2⁻¹ * r.1)) :=
        cmd_mul ((hfb_sm p).comp contMDiff_fst)
          ((hfb_sm q).comp (ContMDiff.mul
            ((contMDiff_inv IG ∞ (G := G)).comp contMDiff_snd) contMDiff_fst))
      have hint := contMDiff_param_integral (dX := d) (nM := d) μ IG
        (show Convex ℝ (range IG) by rw [IG.range_eq_univ]; exact convex_univ)
        (H := fun g a => fb p g * fb q (a⁻¹ * g)) hsm
      exact hint.congr fun a => hρ_entry p q a
    have hformula : ∀ (r : G × EuclideanSpace ℝ (Fin N)),
        ρ r.1 r.2 = ∑ p : Fin N,
          (∑ q : Fin N, r.2 q * @inner ℝ V _ (bV p) (LV r.1 (bV q))) •
            EuclideanSpace.single p (1 : ℝ) := by
      intro ⟨a, ξ⟩
      ext p
      rw [euclid_sum_single]
      have hξ : eV.symm ξ = ∑ q : Fin N, ξ.ofLp q • bV q := (bV.sum_repr_symm ξ).symm
      change (bV.repr (LV a (eV.symm ξ))).ofLp p = _
      rw [bV.repr_apply_apply, hξ, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      change @inner ℝ V _ (bV p) (LV a (ξ.ofLp q • bV q)) = _
      rw [map_smul]
      exact real_inner_smul_right (bV p) (LV a (bV q)) (ξ.ofLp q)
    have hsum_sm : ContMDiff (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
        (fun r : G × EuclideanSpace ℝ (Fin N) => ∑ p : Fin N,
          (∑ q : Fin N, r.2.ofLp q * @inner ℝ V _ (bV p) (LV r.1 (bV q))) •
            EuclideanSpace.single p (1 : ℝ)) := by
      refine ContMDiff.sum fun p _ => ?_
      have hcoef : ContMDiff (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) 𝓘(ℝ, ℝ) ∞
          (fun r : G × EuclideanSpace ℝ (Fin N) =>
            ∑ q : Fin N, r.2.ofLp q * @inner ℝ V _ (bV p) (LV r.1 (bV q))) :=
        ContMDiff.sum fun q _ => cmd_mul
          (((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.contMDiff).comp contMDiff_snd)
          ((hentry_sm p q).comp contMDiff_fst)
      exact hcoef.smul contMDiff_const
    exact hsum_sm.congr fun r => hformula r
  -- Smooth equivariant map f : M → EuclideanSpace ℝ (Fin N) and linear functional ℓ
  let ψ : Fin N → G → ℝ := fun p h => T₀ (bV p).1 h
  have hψ_sm : ∀ p : Fin N, ContMDiff IG 𝓘(ℝ, ℝ) ∞ (ψ p) := fun p => hT₀_sm (bV p).1
  let f : M → EuclideanSpace ℝ (Fin N) := fun z =>
    ∑ p : Fin N, (∫ h, ψ p h * u (h⁻¹ • z) ∂μ) • EuclideanSpace.single p (1 : ℝ)
  have hf_coord : ∀ (z : M) (p : Fin N), (f z).ofLp p = ∫ h, ψ p h * u (h⁻¹ • z) ∂μ := by
    intro z p
    exact euclid_sum_single _ p
  have hf_sm : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f := by
    exact ContMDiff.sum fun p _ => ContMDiff.smul (by
      have hH : ContMDiff (IG.prod IM) 𝓘(ℝ, ℝ) ∞ (fun r : G × M => ψ p r.1 * u (r.1⁻¹ • r.2)) :=
        cmd_mul ((hψ_sm p).comp contMDiff_fst) hU_act
      exact contMDiff_param_integral (dX := d) (nM := n) μ IM hconv_IM
        (H := fun h z => ψ p h * u (h⁻¹ • z)) hH) contMDiff_const
  -- Helper expressing f z in terms of inner product on L²(G)
  have hc_toLp : ∀ Φ : G → ℝ, Continuous Φ → MemLp Φ 2 μ :=
    fun _ hΦ => memLp_two_of_cont_compact μ hΦ
  have hcoord_inner : ∀ (Φ : G → ℝ) (hΦ : Continuous Φ) (p : Fin N),
      ∫ h, ψ p h * Φ h ∂μ = @inner ℝ (Lp ℝ 2 μ) _ (bV p).1 (T ((hc_toLp Φ hΦ).toLp Φ)) := by
    intro Φ hΦ p
    rw [← hT_sym, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hT_ae (bV p).1, (hc_toLp Φ hΦ).coeFn_toLp] with h h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  have hf_equiv : ∀ (a : G) (z : M), f (a • z) = ρ a (f z) := by
    intro a z
    let Φz : G → ℝ := fun h => u (h⁻¹ • z)
    have hΦz : Continuous Φz := hU_act.continuous.comp (continuous_id.prodMk continuous_const)
    let Φaz : G → ℝ := fun h => u (h⁻¹ • (a • z))
    have hΦaz : Continuous Φaz := hU_act.continuous.comp (continuous_id.prodMk continuous_const)
    let wz : Lp ℝ 2 μ := (hc_toLp Φz hΦz).toLp Φz
    have hwaz_eq : (hc_toLp Φaz hΦaz).toLp Φaz = L a wz := by
      rw [Lp.ext_iff]
      filter_upwards [(hc_toLp Φaz hΦaz).coeFn_toLp,
        leftRegIso_ae_of_ae μ a wz (hc_toLp Φz hΦz).coeFn_toLp] with h h1 h2
      rw [h1, h2]
      simp [Φz, Φaz, mul_smul]
    let pvz : V := ⟨V.starProjection (T wz), V.starProjection_apply_mem (T wz)⟩
    have hfz_eq : eV.symm (f z) = pvz := by
      apply eV.injective
      ext p
      rw [eV.apply_symm_apply, hf_coord, hcoord_inner Φz hΦz p]
      change _ = (bV.repr pvz).ofLp p
      rw [bV.repr_apply_apply]
      change @inner ℝ (Lp ℝ 2 μ) _ (bV p).1 (T wz) =
        @inner ℝ (Lp ℝ 2 μ) _ (bV p).1 (V.starProjection (T wz))
      have horth : @inner ℝ (Lp ℝ 2 μ) _ (bV p).1 (T wz - V.starProjection (T wz)) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' V _).mp (V.sub_starProjection_mem_orthogonal (T wz))
          (bV p).1 (bV p).2
      rw [inner_sub_right] at horth; linarith
    ext p
    rw [hf_coord, hcoord_inner Φaz hΦaz p, hwaz_eq, hT_L]
    have hLinv_inner : @inner ℝ (Lp ℝ 2 μ) _ (bV p).1 (L a (T wz)) =
        @inner ℝ (Lp ℝ 2 μ) _ (L a⁻¹ (bV p).1) (T wz) := by
      have hiso := (L a⁻¹).inner_map_map (bV p).1 (L a (T wz))
      have hcan : L a⁻¹ (L a (T wz)) = T wz := by
        have h := congr_arg (fun φ => φ (T wz)) (map_mul L a⁻¹ a)
        rw [inv_mul_cancel, map_one] at h; exact h.symm
      rw [hcan] at hiso
      exact hiso.symm
    rw [hLinv_inner]
    change _ = (bV.repr (LV a (eV.symm (f z)))) p
    rw [bV.repr_apply_apply, hfz_eq]
    have hLV_inv : @inner ℝ V _ (bV p) (LV a pvz) = @inner ℝ V _ (LV a⁻¹ (bV p)) pvz := by
      have hiso := (LV a⁻¹).inner_map_map (bV p) (LV a pvz)
      have hcan : LV a⁻¹ (LV a pvz) = pvz := by
        have h := congr_arg (fun φ => φ pvz) (map_mul LV a⁻¹ a)
        rw [inv_mul_cancel, map_one] at h; exact h.symm
      rw [hcan] at hiso
      exact hiso.symm
    rw [hLV_inv]
    change _ = @inner ℝ (Lp ℝ 2 μ) _ (L a⁻¹ (bV p).1) (V.starProjection (T wz))
    have horth : @inner ℝ (Lp ℝ 2 μ) _ (L a⁻¹ (bV p).1) (T wz - V.starProjection (T wz)) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' V _).mp (V.sub_starProjection_mem_orthogonal (T wz))
        (L a⁻¹ (bV p).1) (hV_Linv a⁻¹ (bV p).1 (bV p).2)
    rw [inner_sub_right] at horth; linarith
  let ℓlin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ => ∑ p : Fin N, ξ p * ψ p 1
      map_add' := fun ξ₁ ξ₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c ξ => by simp [mul_assoc, Finset.mul_sum] }
  let ℓ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := ℓlin.toContinuousLinearMap
  -- Master scalar approximation identity for any continuous bounded Φ : G → ℝ
  have hmaster : ∀ (Φ : G → ℝ) (hΦ : Continuous Φ) (B₀ : ℝ) (c₀ : ℝ),
      0 ≤ B₀ → (∀ h, |Φ h| ≤ B₀) → (∀ h ∈ W, |Φ h - c₀| ≤ ε / 2) →
      |(∑ p : Fin N, (∫ h, ψ p h * Φ h ∂μ) * ψ p 1) - c₀| ≤
        M_K * δ * B₀ + ε / 2 := by
    intro Φ hΦ B₀ c₀ hB₀ hΦ_bd hΦ_osc
    let w : Lp ℝ 2 μ := (hc_toLp Φ hΦ).toLp Φ
    have hw_norm : ‖w‖ ≤ B₀ := norm_toLp_two_le_of_bound μ w hB₀ (by
      filter_upwards [(hc_toLp Φ hΦ).coeFn_toLp] with h hh
      rw [hh, Real.norm_eq_abs]; exact hΦ_bd h)
    -- Express finite sum as T₀ (P_V (T w)) 1
    let pv : V := ⟨V.starProjection (T w), V.starProjection_apply_mem (T w)⟩
    have hpv_exp : (pv : Lp ℝ 2 μ) =
        ∑ p : Fin N, (∫ h, ψ p h * Φ h ∂μ) • (bV p).1 := by
      have h1 : pv = ∑ p : Fin N, @inner ℝ V _ (bV p) pv • bV p := (bV.sum_repr' pv).symm
      have h2 := congr_arg Subtype.val h1
      rw [AddSubmonoidClass.coe_finsetSum] at h2
      refine h2.trans (Finset.sum_congr rfl fun p _ => ?_)
      rw [Submodule.coe_smul_of_tower]
      congr 1
      rw [hcoord_inner Φ hΦ p]
      change @inner ℝ (Lp ℝ 2 μ) _ (bV p).1 (V.starProjection (T w)) = _
      have horth : @inner ℝ (Lp ℝ 2 μ) _ (bV p).1 (T w - V.starProjection (T w)) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' V _).mp (V.sub_starProjection_mem_orthogonal (T w))
          (bV p).1 (bV p).2
      rw [inner_sub_right] at horth; linarith
    have hT₀_lin : T₀ (pv : Lp ℝ 2 μ) 1 = ∑ p : Fin N, (∫ h, ψ p h * Φ h ∂μ) * ψ p 1 := by
      have hlin_add : ∀ a b : Lp ℝ 2 μ, T₀ (a + b) 1 = T₀ a 1 + T₀ b 1 := fun a b => by
        obtain ⟨ha, _⟩ := l1_norm_le_l2_prob μ a
        obtain ⟨hb, _⟩ := l1_norm_le_l2_prob μ b
        have hi : ∀ q : Lp ℝ 2 μ, Integrable q μ → Integrable (fun h => K 1 h * q h) μ :=
          fun q hq => (hq.norm.const_mul M_K).mono'
            (hK_sm.continuous.comp (continuous_const.prodMk continuous_id)
              |>.aestronglyMeasurable.mul
              hq.aestronglyMeasurable)
            (Eventually.of_forall fun h => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hKb _ _) (abs_nonneg _))
        rw [hT₀_def, hT₀_def, hT₀_def, ← integral_add (hi a ha) (hi b hb)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add a b] with h hh
        rw [hh, Pi.add_apply, mul_add]
      have hlin_sm : ∀ (c : ℝ) (a : Lp ℝ 2 μ), T₀ (c • a) 1 = c * T₀ a 1 := fun c a => by
        rw [hT₀_def, hT₀_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c a] with h hh
        rw [hh, Pi.smul_apply, smul_eq_mul]; ring
      have hlin_zero : T₀ 0 1 = 0 := by
        rw [hT₀_def]
        have : (fun h => K 1 h * (0 : Lp ℝ 2 μ) h) =ᵐ[μ] fun _ => (0 : ℝ) := by
          filter_upwards [Lp.coeFn_zero ℝ 2 μ] with h hh; rw [hh, Pi.zero_apply, mul_zero]
        rw [integral_congr_ae this, integral_zero]
      rw [hpv_exp]
      let eval1 : Lp ℝ 2 μ →+ ℝ :=
        { toFun := fun a => T₀ a 1, map_zero' := hlin_zero, map_add' := hlin_add }
      change eval1 (∑ p : Fin N, (∫ h, ψ p h * Φ h ∂μ) • (bV p).1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      change T₀ ((∫ h, ψ p h * Φ h ∂μ) • (bV p).1) 1 = _
      rw [hlin_sm]
    -- Commutation P_V (T w) = T (P_V w), hence T w - P_V (T w) = T (w - P_V w)
    let w_perp : Lp ℝ 2 μ := w - V.starProjection w
    have hw_perp_mem : w_perp ∈ Vᗮ := V.sub_starProjection_mem_orthogonal w
    have hTw_perp_mem : T w_perp ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal']
      intro v hv
      rw [hT_sym]
      exact (Submodule.mem_orthogonal' V w_perp).mp hw_perp_mem (T v) (hV_Tinv v hv)
    have hdiff_eq : T w - (pv : Lp ℝ 2 μ) = T w_perp := by
      have h1 : (T w - (pv : Lp ℝ 2 μ)) - T w_perp ∈ Vᗮ :=
        Vᗮ.sub_mem (V.sub_starProjection_mem_orthogonal (T w)) hTw_perp_mem
      have h2 : (T w - (pv : Lp ℝ 2 μ)) - T w_perp ∈ V := by
        have heq : (T w - (pv : Lp ℝ 2 μ)) - T w_perp =
            T (V.starProjection w) - (pv : Lp ℝ 2 μ) := by dsimp only [w_perp]; rw [map_sub]; abel
        rw [heq]
        exact V.sub_mem (hV_Tinv _ (V.starProjection_apply_mem w)) pv.2
      have hmem_bot : (T w - (pv : Lp ℝ 2 μ)) - T w_perp ∈ (⊥ : Submodule ℝ (Lp ℝ 2 μ)) := by
        rw [← Submodule.inf_orthogonal_eq_bot V]; exact ⟨h2, h1⟩
      exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem_bot)
    have hw_perp_norm : ‖w_perp‖ ≤ B₀ := by
      have horth : @inner ℝ (Lp ℝ 2 μ) _ (V.starProjection w) w_perp = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' V w_perp).mp hw_perp_mem _ (V.starProjection_apply_mem w)
      have hsum : (V.starProjection w : Lp ℝ 2 μ) + w_perp = w := add_sub_cancel _ _
      have hpyth : ‖w‖ ^ 2 = ‖(V.starProjection w : Lp ℝ 2 μ)‖ ^ 2 + ‖w_perp‖ ^ 2 := by
        conv_lhs => rw [← hsum]
        rw [norm_add_sq_real, horth]; ring
      have hle : ‖w_perp‖ ≤ ‖w‖ := by
        nlinarith [norm_nonneg w, norm_nonneg w_perp,
          sq_nonneg ‖(V.starProjection w : Lp ℝ 2 μ)‖]
      exact hle.trans hw_norm
    have htail_err : |T₀ (pv : Lp ℝ 2 μ) 1 - T₀ (T w) 1| ≤ M_K * δ * B₀ := by
      have hsub : T₀ (T w) 1 - T₀ (pv : Lp ℝ 2 μ) 1 = T₀ (T w - (pv : Lp ℝ 2 μ)) 1 := by
        rw [hT₀_def, hT₀_def, hT₀_def]
        obtain ⟨h1, _⟩ := l1_norm_le_l2_prob μ (T w)
        obtain ⟨h2, _⟩ := l1_norm_le_l2_prob μ (pv : Lp ℝ 2 μ)
        have hi : ∀ q : Lp ℝ 2 μ, Integrable q μ → Integrable (fun h => K 1 h * q h) μ :=
          fun q hq => (hq.norm.const_mul M_K).mono'
            (hK_sm.continuous.comp (continuous_const.prodMk continuous_id)
              |>.aestronglyMeasurable.mul
              hq.aestronglyMeasurable)
            (Eventually.of_forall fun h => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hKb _ _) (abs_nonneg _))
        rw [← integral_sub (hi _ h1) (hi _ h2)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (T w) (pv : Lp ℝ 2 μ)] with h hh
        rw [hh, Pi.sub_apply, mul_sub]
      rw [abs_sub_comm, hsub, hdiff_eq]
      calc |T₀ (T w_perp) 1|
          ≤ M_K * ‖T w_perp‖ := hT₀_bd (T w_perp) 1
        _ ≤ M_K * (δ * ‖w_perp‖) := mul_le_mul_of_nonneg_left (hV_tail w_perp hw_perp_mem) hMK
        _ ≤ M_K * (δ * B₀) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hw_perp_norm hδ.le) hMK
        _ = M_K * δ * B₀ := by ring
    -- Evaluate T₀ (T w) 1 = ∫ h, K₂ h * Φ h ∂μ and compare with c₀
    have hK₂_eval : T₀ (T w) 1 = ∫ h, K₂ h * Φ h ∂μ := by
      rw [hT₀_def]
      have hae : (fun g => K 1 g * (T w) g) =ᵐ[μ]
          fun g => ∫ h, K 1 g * K g h * Φ h ∂μ := by
        filter_upwards [hT_ae w] with g hg
        rw [hg, hT₀_def]
        have hae2 : (fun h => K g h * w h) =ᵐ[μ] fun h => K g h * Φ h := by
          filter_upwards [(hc_toLp Φ hΦ).coeFn_toLp] with h hh; rw [hh]
        rw [integral_congr_ae hae2, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun h => by ring)
      rw [integral_congr_ae hae]
      have hprod : Integrable (fun p : G × G => K 1 p.1 * K p.1 p.2 * Φ p.2) (μ.prod μ) :=
        Continuous.integrable_of_hasCompactSupport
          (((hK_sm.continuous.comp (continuous_const.prodMk continuous_fst)).mul
            hK_sm.continuous).mul (hΦ.comp continuous_snd))
          (HasCompactSupport.of_compactSpace _)
      rw [integral_integral_swap hprod]
      refine integral_congr_ae (Eventually.of_forall fun h => integral_mul_const _ _)
    have hK₂_cont : Continuous K₂ :=
      (contMDiff_param_integral (dX := d) (nM := d) μ IG
        (show Convex ℝ (range IG) by rw [IG.range_eq_univ]; exact convex_univ)
        (H := fun g h => K 1 g * K g h)
        (cmd_mul (hK_sm.comp (contMDiff_const.prodMk contMDiff_fst)) hK_sm)).continuous
    have hK₂_err : |T₀ (T w) 1 - c₀| ≤ ε / 2 := by
      have hc₀_eq : c₀ = ∫ h, K₂ h * c₀ ∂μ := by rw [integral_mul_const, hK₂_int, one_mul]
      have hi1 : Integrable (fun h => K₂ h * Φ h) μ :=
        (hK₂_cont.mul hΦ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun h => K₂ h * c₀) μ :=
        (hK₂_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hK₂_eval, hc₀_eq, ← integral_sub hi1 hi2]
      have hpt : ∀ h : G, |K₂ h * Φ h - K₂ h * c₀| ≤ K₂ h * (ε / 2) := by
        intro h
        by_cases h0 : K₂ h = 0
        · simp [h0]
        · rw [← mul_sub, abs_mul, abs_of_nonneg (hK₂_nn h)]
          exact mul_le_mul_of_nonneg_left (hΦ_osc h (hK₂_supp h h0)) (hK₂_nn h)
      calc |∫ h, (K₂ h * Φ h - K₂ h * c₀) ∂μ|
          ≤ ∫ h, |K₂ h * Φ h - K₂ h * c₀| ∂μ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ h, K₂ h * (ε / 2) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (hK₂_cont.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _) |>.mul_const _)
              (Eventually.of_forall hpt)
        _ = (∫ h, K₂ h ∂μ) * (ε / 2) := integral_mul_const _ _
        _ = ε / 2 := by rw [hK₂_int, one_mul]
    rw [← hT₀_lin]
    have htri : |T₀ (pv : Lp ℝ 2 μ) 1 - c₀| ≤
        |T₀ (pv : Lp ℝ 2 μ) 1 - T₀ (T w) 1| + |T₀ (T w) 1 - c₀| :=
      abs_sub_le _ _ _
    exact htri.trans (add_le_add htail_err hK₂_err)
  have htail_lt : ∀ B₀ : ℝ, B₀ ≤ M₀ + M₁ → M_K * δ * B₀ < ε / 4 := by
    intro B₀ hB₀
    have hB_lt : B₀ < M₀ + M₁ + 1 := by linarith
    have hMK_lt : M_K < M_K + 1 := by linarith
    have hpos_d : 0 < (M_K + 1) * (M₀ + M₁ + 1) := by positivity
    calc M_K * δ * B₀
        = (ε / 4) * ((M_K * B₀) / ((M_K + 1) * (M₀ + M₁ + 1))) := by
          dsimp only [δ]; field_simp
      _ < (ε / 4) * 1 := by
          refine mul_lt_mul_of_pos_left ((div_lt_one hpos_d).mpr ?_) (by linarith)
          calc M_K * B₀
              ≤ M_K * (M₀ + M₁) := mul_le_mul_of_nonneg_left hB₀ hMK
            _ < (M_K + 1) * (M₀ + M₁ + 1) := by nlinarith
      _ = ε / 4 := mul_one _
  refine ⟨N, ρ, f, ℓ, hρ_sm, hf_sm, hf_equiv, ?_, ?_⟩
  · -- C⁰ bound
    intro z
    have hℓf : ℓ (f z) = ∑ p : Fin N, (∫ h, ψ p h * u (h⁻¹ • z) ∂μ) * ψ p 1 := by
      change ∑ p : Fin N, (f z).ofLp p * ψ p 1 = _
      simp_rw [hf_coord]
    rw [hℓf]
    have hle := hmaster (fun h => u (h⁻¹ • z))
      (hU_act.continuous.comp (continuous_id.prodMk continuous_const)) M₀ (u z) hM₀
      (fun h => hu_bd (h⁻¹ • z)) (fun h hh => hW₀u h hh.1 z)
    linarith [htail_lt M₀ (by linarith)]
  · -- C¹ bound on each chart B j ⊆ S' j
    intro j y hy
    have hfd_coord : ∀ p : Fin N,
        HasFDerivWithinAt (fun y' => ∫ h, ψ p h * u (h⁻¹ • γ j y') ∂μ)
          (∫ h, ψ p h • fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y ∂μ) (S' j) y := by
      intro p
      have hHc : ContinuousOn (fun r : G × EN => ψ p r.1 * u (r.1⁻¹ • γ j r.2))
          (univ ×ˢ S' j) :=
        ((hψ_sm p).continuous.comp continuous_fst).continuousOn.mul
          (hU_act.continuous.comp_continuousOn
            (continuousOn_fst.prodMk
              (ContinuousOn.comp (s := univ ×ˢ S' j) (t := S' j)
                (fun y' hy' => (hγ_sm j y' hy').continuousWithinAt)
                continuousOn_snd (fun r hr => hr.2))))
      have hH'c : ContinuousOn (fun r : G × EN =>
          ψ p r.1 • fderivWithin ℝ (fun y' => u (r.1⁻¹ • γ j y')) (S' j) r.2)
          (univ ×ˢ S' j) :=
        ((hψ_sm p).continuous.comp continuous_fst).continuousOn.smul (hD_cont j)
      have hder : ∀ h : G, ∀ y' ∈ S' j,
          HasFDerivWithinAt (fun w => ψ p h * u (h⁻¹ • γ j w))
            (ψ p h • fderivWithin ℝ (fun w => u (h⁻¹ • γ j w)) (S' j) y') (S' j) y' :=
        fun h y' hy' => (hD_has j h y' hy').const_mul (ψ p h)
      exact hasFDerivWithinAt_param_integral μ (hS'_conv j) (hS'_uniq j) hHc hH'c hder
        (hBS' j hy)
    have hfd_ℓf : HasFDerivWithinAt (fun y' => ℓ (f (γ j y')))
        (∑ p : Fin N, ψ p 1 •
          ∫ h, ψ p h • fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y ∂μ) (S' j) y := by
      have heq : (fun y' => ℓ (f (γ j y'))) =
          fun y' => ∑ p : Fin N, ψ p 1 * ∫ h, ψ p h * u (h⁻¹ • γ j y') ∂μ := by
        ext y'
        change ∑ p : Fin N, (f (γ j y')).ofLp p * ψ p 1 = _
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hf_coord, mul_comm]
      rw [heq]
      exact HasFDerivWithinAt.fun_sum fun p _ => (hfd_coord p).const_mul (ψ p 1)
    rw [hfd_ℓf.fderivWithin (hS'_uniq j y (hBS' j hy))]
    have hop : ‖(∑ p : Fin N, ψ p 1 •
          ∫ h, ψ p h • fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y ∂μ) -
        fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y‖ ≤ 3 * ε / 4 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
      by_cases hv : v = 0
      · rw [hv, map_zero, norm_zero, norm_zero, mul_zero]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let w : EN := ‖v‖⁻¹ • v
        have hwn : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hvn.ne']
        let Φ : G → ℝ := fun h => fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y w
        have hΦ : Continuous Φ :=
          (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
            ((hD_cont j).comp_continuous (continuous_id.prodMk continuous_const)
              fun h => ⟨mem_univ h, hBS' j hy⟩)
        have hΦ_bd : ∀ h, |Φ h| ≤ M₁ := fun h => by
          calc |Φ h| ≤ ‖fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y‖ * ‖w‖ :=
                Real.norm_eq_abs (Φ h) ▸ ContinuousLinearMap.le_opNorm _ w
            _ = ‖fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y‖ := by rw [hwn, mul_one]
            _ ≤ M₁ := hD_bd j h y hy
        let c₀ : ℝ := fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y w
        have hΦ_osc : ∀ h ∈ W, |Φ h - c₀| ≤ ε / 2 := fun h hh => by
          have hWj : h ∈ W₁ j := mem_iInter.mp hh.2 j
          calc |Φ h - c₀|
              = ‖(fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y -
                  fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y) w‖ := rfl
            _ ≤ ‖fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y -
                  fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y‖ * ‖w‖ :=
                ContinuousLinearMap.le_opNorm _ w
            _ ≤ ε / 2 := by rw [hwn, mul_one]; exact hW₁u j h hWj y hy
        have happ : ((∑ p : Fin N, ψ p 1 •
              ∫ h, ψ p h • fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y ∂μ) -
            fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y) w =
            (∑ p : Fin N, (∫ h, ψ p h * Φ h ∂μ) * ψ p 1) - c₀ := by
          simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, c₀]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_comm (ψ p 1)]
          congr 1
          have hint : Integrable (fun h =>
              ψ p h • fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y) μ :=
            (((hψ_sm p).continuous.smul
              ((hD_cont j).comp_continuous (continuous_id.prodMk continuous_const)
                fun h => ⟨mem_univ h, hBS' j hy⟩))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hcomm := (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hint
          exact hcomm.symm
        have hle : |((∑ p : Fin N, ψ p 1 •
              ∫ h, ψ p h • fderivWithin ℝ (fun y' => u (h⁻¹ • γ j y')) (S' j) y ∂μ) -
            fderivWithin ℝ (fun y' => u (γ j y')) (S' j) y) w| ≤ 3 * ε / 4 := by
          rw [happ]
          have hm := hmaster Φ hΦ M₁ c₀ hM₁ hΦ_bd hΦ_osc
          linarith [htail_lt M₁ (by linarith)]
        have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hvn.ne']
        conv_lhs => rw [hv_eq, map_smul, norm_smul, Real.norm_of_nonneg hvn.le, Real.norm_eq_abs]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle hvn.le
    linarith

/-! ### 7. Orthogonal direct sum of finitely many smooth orthogonal representations -/

private lemma direct_sum_equivariant {d n : ℕ} (G : Type*) (M : Type*)
    [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G]
    [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]
    [MulAction G M] :
    ∀ (K : ℕ)
      (u : Fin K → M → ℝ) (ε : ℝ)
      {m : ℕ} (γ : Fin m → EuclideanSpace ℝ (Fin n) → M)
      (B S' : Fin m → Set (EuclideanSpace ℝ (Fin n))),
      (∀ s : Fin K, ∃ (Ns : ℕ)
        (ρs : G →* (EuclideanSpace ℝ (Fin Ns) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin Ns)))
        (fs : M → EuclideanSpace ℝ (Fin Ns))
        (ℓs : EuclideanSpace ℝ (Fin Ns) →L[ℝ] ℝ),
        ContMDiff
          (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin Ns)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin Ns)) ∞
          (fun p : G × EuclideanSpace ℝ (Fin Ns) => ρs p.1 p.2) ∧
        ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin Ns)) ∞ fs ∧
        (∀ (a : G) (z : M), fs (a • z) = ρs a (fs z)) ∧
        (∀ z : M, |ℓs (fs z) - u s z| < ε) ∧
        (∀ (j : Fin m), ∀ y ∈ B j,
          ‖fderivWithin ℝ (fun y' => ℓs (fs (γ j y'))) (S' j) y -
            fderivWithin ℝ (fun y' => u s (γ j y')) (S' j) y‖ < ε)) →
      ∃ (N : ℕ)
        (ρ : G →* (EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)))
        (f : M → EuclideanSpace ℝ (Fin N))
        (ℓ : Fin K → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ),
        ContMDiff
          (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
          (fun p : G × EuclideanSpace ℝ (Fin N) => ρ p.1 p.2) ∧
        ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f ∧
        (∀ (a : G) (z : M), f (a • z) = ρ a (f z)) ∧
        (∀ (s : Fin K) (z : M), |ℓ s (f z) - u s z| < ε) ∧
        (∀ (s : Fin K) (j : Fin m), ∀ y ∈ B j,
          ‖fderivWithin ℝ (fun y' => ℓ s (f (γ j y'))) (S' j) y -
            fderivWithin ℝ (fun y' => u s (γ j y')) (S' j) y‖ < ε) := by
  let IG := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let IM := modelWithCornersEuclideanQuadrant n
  intro K
  induction K with
  | zero =>
    intro u ε m γ B S' _
    refine ⟨0, 1, fun _ => 0, fun s => Fin.elim0 s, ?_, contMDiff_const,
      fun _ _ => by simp, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩
    exact contMDiff_snd
  | succ K ih =>
    intro u ε m γ B S' hall
    obtain ⟨N₁, ρ₁, f₁, ℓ₁, hρ₁, hf₁, heq₁, hc0₁, hc1₁⟩ :=
      ih (fun s => u s.castSucc) ε γ B S' (fun s => hall s.castSucc)
    obtain ⟨N₂, ρ₂, f₂, ℓ₂, hρ₂, hf₂, heq₂, hc0₂, hc1₂⟩ := hall (Fin.last K)
    let N : ℕ := N₁ + N₂
    let emb₁ : EuclideanSpace ℝ (Fin N₁) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (LinearMap.toContinuousLinearMap
        { toFun := fun x => WithLp.toLp 2 (Fin.append x.ofLp (0 : Fin N₂ → ℝ))
          map_add' := fun x y => by
            ext i; obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases
              (motive := fun k => (∃ i, k = Fin.castAdd N₂ i) ∨ (∃ j, k = Fin.natAdd N₁ j))
              (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i <;>
              simp [Fin.append_left, Fin.append_right]
          map_smul' := fun c x => by
            ext i; obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases
              (motive := fun k => (∃ i, k = Fin.castAdd N₂ i) ∨ (∃ j, k = Fin.natAdd N₁ j))
              (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i <;>
              simp [Fin.append_left, Fin.append_right] })
    let emb₂ : EuclideanSpace ℝ (Fin N₂) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (LinearMap.toContinuousLinearMap
        { toFun := fun y => WithLp.toLp 2 (Fin.append (0 : Fin N₁ → ℝ) y.ofLp)
          map_add' := fun x y => by
            ext i; obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases
              (motive := fun k => (∃ i, k = Fin.castAdd N₂ i) ∨ (∃ j, k = Fin.natAdd N₁ j))
              (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i <;>
              simp [Fin.append_left, Fin.append_right]
          map_smul' := fun c x => by
            ext i; obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases
              (motive := fun k => (∃ i, k = Fin.castAdd N₂ i) ∨ (∃ j, k = Fin.natAdd N₁ j))
              (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i <;>
              simp [Fin.append_left, Fin.append_right] })
    let pr₁ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N₁) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z => WithLp.toLp 2 fun i => z.ofLp (Fin.castAdd N₂ i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let pr₂ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N₂) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun z => WithLp.toLp 2 fun j => z.ofLp (Fin.natAdd N₁ j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hpr₁_e₁ : ∀ x, pr₁ (emb₁ x) = x := fun x => by
      ext i; change Fin.append x.ofLp (0 : Fin N₂ → ℝ) (Fin.castAdd N₂ i) = x.ofLp i
      simp [Fin.append_left]
    have hpr₁_e₂ : ∀ y, pr₁ (emb₂ y) = 0 := fun y => by
      ext i; change Fin.append (0 : Fin N₁ → ℝ) y.ofLp (Fin.castAdd N₂ i) = 0
      simp [Fin.append_left]
    have hpr₂_e₁ : ∀ x, pr₂ (emb₁ x) = 0 := fun x => by
      ext j; change Fin.append x.ofLp (0 : Fin N₂ → ℝ) (Fin.natAdd N₁ j) = 0
      simp [Fin.append_right]
    have hpr₂_e₂ : ∀ y, pr₂ (emb₂ y) = y := fun y => by
      ext j; change Fin.append (0 : Fin N₁ → ℝ) y.ofLp (Fin.natAdd N₁ j) = y.ofLp j
      simp [Fin.append_right]
    have hsplit : ∀ z : EuclideanSpace ℝ (Fin N), emb₁ (pr₁ z) + emb₂ (pr₂ z) = z := fun z => by
      ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · change Fin.append (fun i' => z.ofLp (Fin.castAdd N₂ i')) (0 : Fin N₂ → ℝ)
            (Fin.castAdd N₂ i) +
          Fin.append (0 : Fin N₁ → ℝ) (fun j' => z.ofLp (Fin.natAdd N₁ j'))
            (Fin.castAdd N₂ i) = z.ofLp (Fin.castAdd N₂ i)
        simp [Fin.append_left]
      · change Fin.append (fun i' => z.ofLp (Fin.castAdd N₂ i')) (0 : Fin N₂ → ℝ)
            (Fin.natAdd N₁ j) +
          Fin.append (0 : Fin N₁ → ℝ) (fun j' => z.ofLp (Fin.natAdd N₁ j'))
            (Fin.natAdd N₁ j) = z.ofLp (Fin.natAdd N₁ j)
        simp [Fin.append_right]
    have hnorm_sum : ∀ (x : EuclideanSpace ℝ (Fin N₁)) (y : EuclideanSpace ℝ (Fin N₂)),
        ‖emb₁ x + emb₂ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      intro x y
      simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have : (emb₁ x + emb₂ y).ofLp (Fin.castAdd N₂ i) = x.ofLp i := by
          change Fin.append x.ofLp (0 : Fin N₂ → ℝ) (Fin.castAdd N₂ i) +
            Fin.append (0 : Fin N₁ → ℝ) y.ofLp (Fin.castAdd N₂ i) = _
          simp [Fin.append_left]
        simp [this]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have : (emb₁ x + emb₂ y).ofLp (Fin.natAdd N₁ j) = y.ofLp j := by
          change Fin.append x.ofLp (0 : Fin N₂ → ℝ) (Fin.natAdd N₁ j) +
            Fin.append (0 : Fin N₁ → ℝ) y.ofLp (Fin.natAdd N₁ j) = _
          simp [Fin.append_right]
        simp [this]
    let ρ : G →* (EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :=
      { toFun := fun a =>
          { toLinearEquiv :=
              { toFun := fun z => emb₁ (ρ₁ a (pr₁ z)) + emb₂ (ρ₂ a (pr₂ z))
                invFun := fun z => emb₁ ((ρ₁ a).symm (pr₁ z)) + emb₂ ((ρ₂ a).symm (pr₂ z))
                left_inv := fun z => by
                  simp [map_add, hpr₁_e₁, hpr₁_e₂, hpr₂_e₁, hpr₂_e₂, hsplit]
                right_inv := fun z => by
                  simp [map_add, hpr₁_e₁, hpr₁_e₂, hpr₂_e₁, hpr₂_e₂, hsplit]
                map_add' := fun z₁ z₂ => by simp [map_add]; abel
                map_smul' := fun c z => by simp [map_smul, smul_add] }
            norm_map' := fun z => by
              have hsq : ‖emb₁ (ρ₁ a (pr₁ z)) + emb₂ (ρ₂ a (pr₂ z))‖ ^ 2 = ‖z‖ ^ 2 := by
                rw [hnorm_sum, (ρ₁ a).norm_map, (ρ₂ a).norm_map, ← hnorm_sum, hsplit]
              exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
        map_one' := by ext1 z; simp [map_one, hsplit]
        map_mul' := fun a b => by
          ext1 z
          change emb₁ (ρ₁ (a * b) (pr₁ z)) + emb₂ (ρ₂ (a * b) (pr₂ z)) =
            emb₁ (ρ₁ a (pr₁ (emb₁ (ρ₁ b (pr₁ z)) + emb₂ (ρ₂ b (pr₂ z))))) +
            emb₂ (ρ₂ a (pr₂ (emb₁ (ρ₁ b (pr₁ z)) + emb₂ (ρ₂ b (pr₂ z)))))
          simp [map_mul, map_add, hpr₁_e₁, hpr₁_e₂, hpr₂_e₁, hpr₂_e₂] }
    let f : M → EuclideanSpace ℝ (Fin N) := fun z => emb₁ (f₁ z) + emb₂ (f₂ z)
    let ℓ : Fin (K + 1) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      Fin.lastCases (ℓ₂.comp pr₂) (fun s => (ℓ₁ s).comp pr₁)
    have hρ_sm : ContMDiff (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
        (fun p : G × EuclideanSpace ℝ (Fin N) => ρ p.1 p.2) :=
      (emb₁.contDiff.contMDiff.comp
        (hρ₁.comp (contMDiff_fst.prodMk (pr₁.contDiff.contMDiff.comp contMDiff_snd)))).add
      (emb₂.contDiff.contMDiff.comp
        (hρ₂.comp (contMDiff_fst.prodMk (pr₂.contDiff.contMDiff.comp contMDiff_snd))))
    have hf_sm : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f :=
      (emb₁.contDiff.contMDiff.comp hf₁).add (emb₂.contDiff.contMDiff.comp hf₂)
    have hf_eq : ∀ (a : G) (z : M), f (a • z) = ρ a (f z) := fun a z => by
      change emb₁ (f₁ (a • z)) + emb₂ (f₂ (a • z)) =
        emb₁ (ρ₁ a (pr₁ (emb₁ (f₁ z) + emb₂ (f₂ z)))) +
        emb₂ (ρ₂ a (pr₂ (emb₁ (f₁ z) + emb₂ (f₂ z))))
      simp [heq₁, heq₂, map_add, hpr₁_e₁, hpr₁_e₂, hpr₂_e₁, hpr₂_e₂]
    have hℓf : ∀ (s : Fin K) (z : M), ℓ s.castSucc (f z) = ℓ₁ s (f₁ z) := fun s z => by
      simp [ℓ, Fin.lastCases_castSucc, f, map_add, hpr₁_e₁, hpr₁_e₂]
    have hℓf_last : ∀ z : M, ℓ (Fin.last K) (f z) = ℓ₂ (f₂ z) := fun z => by
      simp [ℓ, Fin.lastCases_last, f, map_add, hpr₂_e₁, hpr₂_e₂]
    refine ⟨N, ρ, f, ℓ, hρ_sm, hf_sm, hf_eq, ?_, ?_⟩
    · intro s z
      refine Fin.lastCases (by rw [hℓf_last]; exact hc0₂ z)
        (fun s₀ => by rw [hℓf]; exact hc0₁ s₀ z) s
    · intro s j y hy
      refine Fin.lastCases ?_ (fun s₀ => ?_) s
      · simp_rw [hℓf_last]; exact hc1₂ j y hy
      · simp_rw [hℓf]; exact hc1₁ s₀ j y hy

/-! ### 8. Non-equivariant smooth embedding of a compact manifold with corners & `C¹`-stability -/

private lemma exists_corner_embedding_c1_stable {n : ℕ} (M : Type*)
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanQuadrant n) M]
    [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M] :
    ∃ (m K : ℕ)
      (γ : Fin m → EuclideanSpace ℝ (Fin n) → M)
      (B S' : Fin m → Set (EuclideanSpace ℝ (Fin n)))
      (u : Fin K → M → ℝ) (ε : ℝ),
      0 < ε ∧
      (∀ j, IsCompact (B j)) ∧
      (∀ j, B j ⊆ S' j) ∧
      (∀ j, Convex ℝ (S' j)) ∧
      (∀ j, UniqueDiffOn ℝ (S' j)) ∧
      (∀ j, ∀ y ∈ S' j,
        ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (modelWithCornersEuclideanQuadrant n) ∞ (γ j) (S' j) y) ∧
      (∀ s, ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ) ∞ (u s)) ∧
      (∀ u' : Fin K → M → ℝ,
        (∀ s, ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ) ∞ (u' s)) →
        (∀ s z, |u' s z - u s z| < ε) →
        (∀ s j, ∀ y ∈ B j,
          ‖fderivWithin ℝ (fun y' => u' s (γ j y')) (S' j) y -
            fderivWithin ℝ (fun y' => u s (γ j y')) (S' j) y‖ < ε) →
        let Φ : M → EuclideanSpace ℝ (Fin K) := fun z => WithLp.toLp 2 (fun s => u' s z)
        Function.Injective Φ ∧
        ∀ z : M, Function.Injective
          (mfderiv (modelWithCornersEuclideanQuadrant n)
            𝓘(ℝ, EuclideanSpace ℝ (Fin K)) Φ z)) := by
  let IM := modelWithCornersEuclideanQuadrant n
  let EN := EuclideanSpace ℝ (Fin n)
  have hconv_IM : Convex ℝ (range IM) := convex_range_quadrant n
  have hrange_closed : IsClosed (range IM) := by
    have hr : range IM = { y : EN | ∀ i : Fin n, 0 ≤ y i } := by
      ext y; exact ⟨fun ⟨q, hq⟩ => hq ▸ q.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    have hrc : { y : EN | ∀ i : Fin n, 0 ≤ y i } =
        ⋂ i : Fin n, { y : EN | 0 ≤ (EuclideanSpace.proj (𝕜 := ℝ) i) y } := by
      ext y; simp
    rw [hr, hrc]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  -- Local chart radius + smooth cutoff χ and local coordinate ψ around every x ∈ M
  have hloc : ∀ x : M, ∃ (r : ℝ) (χ : M → ℝ) (ψ : M → EN),
      0 < r ∧
      (Metric.ball (IM (chartAt (EuclideanQuadrant n) x x)) (2 * r) ∩ range IM ⊆
        IM '' (chartAt (EuclideanQuadrant n) x).target) ∧
      ContMDiff IM 𝓘(ℝ, ℝ) ∞ χ ∧
      ContMDiff IM 𝓘(ℝ, EN) ∞ ψ ∧
      (∀ z ∈ (chartAt (EuclideanQuadrant n) x).source,
        IM (chartAt (EuclideanQuadrant n) x z) ∈
          Metric.closedBall (IM (chartAt (EuclideanQuadrant n) x x)) r →
        χ z = 1 ∧ ψ z = IM (chartAt (EuclideanQuadrant n) x z)) ∧
      (∀ z ∈ (chartAt (EuclideanQuadrant n) x).source,
        ψ z = χ z • IM (chartAt (EuclideanQuadrant n) x z)) ∧
      (∀ z, z ∉ (chartAt (EuclideanQuadrant n) x).source → χ z = 0) := by
    intro x
    let e := chartAt (EuclideanQuadrant n) x
    have hxs : x ∈ e.source := mem_chart_source _ x
    let Ω : Set EN := IM.symm ⁻¹' e.target
    have hΩ_open : IsOpen Ω := e.open_target.preimage IM.continuous_symm
    have hcx : IM (e x) ∈ Ω := by
      change IM.symm (IM (e x)) ∈ e.target
      rw [IM.left_inv]; exact e.map_source hxs
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ_open (IM (e x)) hcx
    let r : ℝ := R / 2
    have hr : 0 < r := half_pos hR
    have hsub : Metric.ball (IM (e x)) (2 * r) ∩ range IM ⊆ IM '' e.target := by
      rintro y ⟨hy, q, rfl⟩
      refine ⟨q, ?_, rfl⟩
      have hmem : IM q ∈ Ω := hRΩ (by simpa [r, mul_div_cancel₀ R (two_ne_zero' ℝ)] using hy)
      change IM.symm (IM q) ∈ e.target at hmem
      rwa [IM.left_inv] at hmem
    let b : ContDiffBump (IM (e x)) :=
      { rIn := r
        rOut := 3 * r / 2
        rIn_pos := hr
        rIn_lt_rOut := by linarith }
    let Cset : Set EN := Metric.closedBall (IM (e x)) (3 * r / 2) ∩ range IM
    have hCset_sub : Cset ⊆ IM '' e.target := fun y hy =>
      hsub ⟨Metric.closedBall_subset_ball (by linarith) hy.1, hy.2⟩
    let C : Set M := (fun y => e.symm (IM.symm y)) '' Cset
    have hC_cp : IsCompact C :=
      ((isCompact_closedBall _ _).inter_right hrange_closed).image_of_continuousOn
        ((e.continuousOn_symm.comp IM.continuous_symm.continuousOn fun y hy => by
          obtain ⟨q, hqt, hqy⟩ := hCset_sub hy
          have : IM.symm y = q := by rw [← hqy, IM.left_inv]
          rwa [this]))
    have hC_closed : IsClosed C := hC_cp.isClosed
    let χ : M → ℝ := fun z => if z ∈ e.source then b (IM (e z)) else 0
    let ψ : M → EN := fun z => if z ∈ e.source then b (IM (e z)) • IM (e z) else 0
    have hC_sub_src : C ⊆ e.source := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨q, hqt, hqy⟩ := hCset_sub hy
      have : IM.symm y = q := by rw [← hqy, IM.left_inv]
      dsimp only; rw [this]; exact e.map_target hqt
    have hzero_out : ∀ z, z ∉ C → χ z = 0 ∧ ψ z = 0 := by
      intro z hz
      by_cases hzs : z ∈ e.source
      · have hbz : b (IM (e z)) = 0 := by
          refine b.zero_of_le_dist ?_
          by_contra hlt; push Not at hlt
          exact hz ⟨IM (e z), ⟨Metric.mem_closedBall.mpr hlt.le, mem_range_self _⟩,
            by dsimp only; rw [IM.left_inv, e.left_inv hzs]⟩
        simp [χ, ψ, if_pos hzs, hbz]
      · simp [χ, ψ, if_neg hzs]
    have hcoord_sm : ∀ z ∈ e.source, ContMDiffAt IM 𝓘(ℝ, EN) ∞ (fun w => IM (e w)) z :=
      fun z hzs => (contMDiffAt_iff_target.mp
        ((contMDiffOn_chart (I := IM) (x := x)).contMDiffAt (e.open_source.mem_nhds hzs))).2
    have hχ_sm : ContMDiff IM 𝓘(ℝ, ℝ) ∞ χ := fun z => by
      by_cases hzs : z ∈ e.source
      · exact ((b.contDiff.contMDiff.contMDiffAt.comp z (hcoord_sm z hzs)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (e.open_source.mem_nhds hzs) fun w hw => if_pos hw))
      · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hC_closed.isOpen_compl.mem_nhds
            fun hm => hzs (hC_sub_src hm)) fun w hw => (hzero_out w hw).1)
    have hψ_sm : ContMDiff IM 𝓘(ℝ, EN) ∞ ψ := fun z => by
      by_cases hzs : z ∈ e.source
      · exact (((b.contDiff.contMDiff.contMDiffAt.comp z (hcoord_sm z hzs)).smul
          (hcoord_sm z hzs)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (e.open_source.mem_nhds hzs) fun w hw => if_pos hw))
      · exact (contMDiffAt_const (c := (0 : EN))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hC_closed.isOpen_compl.mem_nhds
            fun hm => hzs (hC_sub_src hm)) fun w hw => (hzero_out w hw).2)
    refine ⟨r, χ, ψ, hr, hsub, hχ_sm, hψ_sm, fun z hzs hzb => ?_,
      fun z hzs => by dsimp only [χ, ψ]; rw [if_pos hzs, if_pos hzs],
      fun z hzs => if_neg hzs⟩
    have hb1 : b (IM (e z)) = 1 := b.one_of_mem_closedBall hzb
    dsimp only [χ, ψ]; rw [if_pos hzs, if_pos hzs, hb1, one_smul]; exact ⟨rfl, rfl⟩
  choose r χ ψ hr hsub hχ_sm hψ_sm hon_ball hon_src hout_src using hloc
  -- Cover compact M by finitely many open balls of radius r x / 2
  let V₀ : M → Set M := fun x =>
    let e := chartAt (EuclideanQuadrant n) x
    e.source ∩ (fun z => IM (e z)) ⁻¹' Metric.ball (IM (e x)) (r x / 2)
  have hV₀_open : ∀ x, IsOpen (V₀ x) := fun x =>
    (IM.continuous.comp_continuousOn (chartAt (EuclideanQuadrant n) x).continuousOn)
      |>.isOpen_inter_preimage (chartAt (EuclideanQuadrant n) x).open_source Metric.isOpen_ball
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V₀ hV₀_open
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x, Metric.mem_ball_self (half_pos (hr x))⟩)
  let m : ℕ := F.card
  let xpt : Fin m → M := fun j => (F.equivFin.symm j).1
  have hcov : ∀ z : M, ∃ j : Fin m, z ∈ V₀ (xpt j) := fun z => by
    obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF (mem_univ z))
    refine ⟨F.equivFin ⟨x, hxF⟩, ?_⟩
    simpa [xpt] using hzx
  let ej : Fin m → OpenPartialHomeomorph M (EuclideanQuadrant n) :=
    fun j => chartAt (EuclideanQuadrant n) (xpt j)
  let cj : Fin m → EN := fun j => IM (ej j (xpt j))
  let rj : Fin m → ℝ := fun j => r (xpt j)
  let γ : Fin m → EN → M := fun j y => (ej j).symm (IM.symm y)
  let B : Fin m → Set EN := fun j => range IM ∩ Metric.closedBall (cj j) (3 * rj j / 4)
  let S' : Fin m → Set EN := fun j => range IM ∩ Metric.ball (cj j) (rj j)
  let Uj : Fin m → Set M := fun j =>
    (ej j).source ∩ (fun z => IM (ej j z)) ⁻¹' Metric.ball (cj j) (3 * rj j / 4)
  have hS'_sub : ∀ j, S' j ⊆ IM '' (ej j).target := fun j y hy =>
    hsub (xpt j) ⟨Metric.ball_subset_ball (by linarith [hr (xpt j)]) hy.2, hy.1⟩
  have hS'_ext : ∀ j, S' j ⊆ (extChartAt IM (xpt j)).target := fun j y hy => by
    obtain ⟨q, hqt, hqy⟩ := hS'_sub j hy
    rw [extChartAt_target]
    refine ⟨?_, hy.1⟩
    change IM.symm y ∈ (ej j).target
    rw [← hqy, IM.left_inv]; exact hqt
  have hγ_src : ∀ j, ∀ y ∈ S' j, γ j y ∈ (ej j).source ∧ IM (ej j (γ j y)) = y := by
    intro j y hy
    obtain ⟨q, hqt, hqy⟩ := hS'_sub j hy
    have hsym : IM.symm y = q := by rw [← hqy, IM.left_inv]
    refine ⟨by dsimp only [γ]; rw [hsym]; exact (ej j).map_target hqt, ?_⟩
    dsimp only [γ]; rw [hsym, (ej j).right_inv hqt, hqy]
  have hB_cp : ∀ j, IsCompact (B j) := fun j =>
    (isCompact_closedBall _ _).inter_left hrange_closed
  have hBS' : ∀ j, B j ⊆ S' j := fun j y hy =>
    ⟨hy.1, Metric.closedBall_subset_ball (by linarith [hr (xpt j)]) hy.2⟩
  have hS'_conv : ∀ j, Convex ℝ (S' j) := fun j => hconv_IM.inter (convex_ball _ _)
  have hS'_uniq : ∀ j, UniqueDiffOn ℝ (S' j) := fun j => IM.uniqueDiffOn.inter Metric.isOpen_ball
  have hγ_sm : ∀ j, ∀ y ∈ S' j, ContMDiffWithinAt 𝓘(ℝ, EN) IM ∞ (γ j) (S' j) y := fun j y hy =>
    ((contMDiffOn_extChartAt_symm (I := IM) (xpt j)) y (hS'_ext j hy)).mono (hS'_ext j)
  -- Assemble K = m * (n + 1) scalar functions u : Fin K → M → ℝ
  let eqK : Fin m × Fin (n + 1) ≃ Fin (m * (n + 1)) := finProdFinEquiv
  let K : ℕ := m * (n + 1)
  let u : Fin K → M → ℝ := fun s z =>
    let p := eqK.symm s
    Fin.cases (χ (xpt p.1) z) (fun i => (ψ (xpt p.1) z) i) p.2
  have hu_sm : ∀ s : Fin K, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (u s) := fun s => by
    dsimp only [u]
    refine Fin.cases (hχ_sm (xpt (eqK.symm s).1)) (fun i => ?_) (eqK.symm s).2
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp (hψ_sm (xpt (eqK.symm s).1))
  have hu_psi : ∀ (j : Fin m) (i : Fin n) (y : EN), y ∈ S' j →
      u (eqK (j, i.succ)) (γ j y) = y i := by
    intro j i y hy
    obtain ⟨hgs, hgy⟩ := hγ_src j y hy
    have hcb : IM (ej j (γ j y)) ∈ Metric.closedBall (cj j) (rj j) := by
      rw [hgy]; exact Metric.ball_subset_closedBall hy.2
    have hψ_eq := (hon_ball (xpt j) (γ j y) hgs hcb).2
    simp only [u, Equiv.symm_apply_apply, Fin.cases_succ, hψ_eq]
    exact congr_arg (fun w : EN => w i) hgy
  -- Non-equivariant map ι z = (u s z)_s separates points outside ⋃ j, Uj ×ˢ Uj
  let ι : M → EuclideanSpace ℝ (Fin K) := fun z => WithLp.toLp 2 (fun s => u s z)
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ h12
    obtain ⟨j, hz₁⟩ := hcov z₁
    have hcb₁ : IM (ej j z₁) ∈ Metric.closedBall (cj j) (rj j) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr (xpt j)]) hz₁.2)
    have hχ₁ : χ (xpt j) z₁ = 1 := (hon_ball (xpt j) z₁ hz₁.1 hcb₁).1
    have hχ_eq : u (eqK (j, 0)) z₁ = u (eqK (j, 0)) z₂ :=
      congr_arg (fun w : EuclideanSpace ℝ (Fin K) => w (eqK (j, 0))) h12
    simp only [u, Equiv.symm_apply_apply, Fin.cases_zero] at hχ_eq
    have hz₂s : z₂ ∈ (ej j).source := by
      by_contra hns
      have h0 := hout_src (xpt j) z₂ hns
      linarith
    have hχ₂ : χ (xpt j) z₂ = 1 := by linarith
    have hψ₁ : ψ (xpt j) z₁ = IM (ej j z₁) := (hon_ball (xpt j) z₁ hz₁.1 hcb₁).2
    have hψ₂ : ψ (xpt j) z₂ = IM (ej j z₂) := by
      rw [hon_src (xpt j) z₂ hz₂s, hχ₂, one_smul]
    have him : IM (ej j z₁) = IM (ej j z₂) := by
      ext i
      have hi : u (eqK (j, i.succ)) z₁ = u (eqK (j, i.succ)) z₂ :=
        congr_arg (fun w : EuclideanSpace ℝ (Fin K) => w.ofLp (eqK (j, i.succ))) h12
      simp only [u, Equiv.symm_apply_apply, Fin.cases_succ, hψ₁, hψ₂] at hi
      exact hi
    exact (ej j).injOn hz₁.1 hz₂s (IM.injective him)
  -- Positive minimum distance on compact far set D = (⋃ j, Uj ×ˢ Uj)ᶜ
  let D : Set (M × M) := (⋃ j : Fin m, Uj j ×ˢ Uj j)ᶜ
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (IM.continuous.comp_continuousOn (ej j).continuousOn).isOpen_inter_preimage
      (ej j).open_source Metric.isOpen_ball
  have hD_cp : IsCompact D :=
    (isOpen_iUnion fun j => (hUj_open j).prod (hUj_open j)).isClosed_compl.isCompact
  have hD_ne_diag : ∀ p ∈ D, p.1 ≠ p.2 := by
    intro p hp heq
    obtain ⟨j, hzj⟩ := hcov p.1
    have hzU : p.1 ∈ Uj j :=
      ⟨hzj.1, Metric.ball_subset_ball (by linarith [hr (xpt j)]) hzj.2⟩
    exact hp (mem_iUnion.mpr ⟨j, hzU, heq ▸ hzU⟩)
  have hι_cont : Continuous ι :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => (hu_sm s).continuous)
  obtain ⟨η, hη, hD_sep⟩ : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ D, η ≤ ‖ι p.1 - ι p.2‖ := by
    by_cases hne : D.Nonempty
    · obtain ⟨p₀, hp₀D, hp₀⟩ := hD_cp.exists_isMinOn hne
        (continuous_norm.comp ((hι_cont.comp continuous_fst).sub
          (hι_cont.comp continuous_snd))).continuousOn
      have hpos : 0 < ‖ι p₀.1 - ι p₀.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hD_ne_diag p₀ hp₀D (hι_inj he))
      exact ⟨‖ι p₀.1 - ι p₀.2‖, hpos, fun p hp => hp₀ hp⟩
    · exact ⟨1, one_pos, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  -- Choose C¹ tolerance ε
  let ε : ℝ := min (1 / (2 * ((n : ℝ) + 1))) (η / (4 * ((K : ℝ) + 1)))
  have hε : 0 < ε := lt_min (div_pos one_pos (by positivity)) (div_pos hη (by positivity))
  refine ⟨m, K, γ, B, S', u, ε, hε, hB_cp, hBS', hS'_conv, hS'_uniq, hγ_sm, hu_sm, ?_⟩
  intro u' hu' hc0 hc1 Φ
  have hε1 : ε * (n : ℝ) ≤ 1 / 2 := by
    have hle : ε ≤ 1 / (2 * ((n : ℝ) + 1)) := min_le_left _ _
    calc ε * (n : ℝ)
        ≤ (1 / (2 * ((n : ℝ) + 1))) * (n : ℝ) := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
      _ ≤ (1 / (2 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  -- Local projection onto j-th coordinate block gives bi-Lipschitz lower bound on B j
  let prJ : Fin m → EuclideanSpace ℝ (Fin K) →L[ℝ] EN := fun j =>
    LinearMap.toContinuousLinearMap
      { toFun := fun w => WithLp.toLp 2 fun i => w (eqK (j, i.succ))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hprJ_err_fderiv : ∀ (j : Fin m), ∀ y ∈ B j,
      ‖fderivWithin ℝ (fun y' => prJ j (Φ (γ j y')) - y') (S' j) y‖ ≤ 1 / 2 := by
    intro j y hy
    have hdiff_coord : ∀ i : Fin n,
        HasFDerivWithinAt (fun y' => u' (eqK (j, i.succ)) (γ j y') -
            u (eqK (j, i.succ)) (γ j y'))
          (fderivWithin ℝ (fun y' => u' (eqK (j, i.succ)) (γ j y')) (S' j) y -
            fderivWithin ℝ (fun y' => u (eqK (j, i.succ)) (γ j y')) (S' j) y)
          (S' j) y := fun i => by
      have h1 : DifferentiableWithinAt ℝ (fun y' => u' (eqK (j, i.succ)) (γ j y')) (S' j) y :=
        (((hu' _ _).comp_contMDiffWithinAt y (hγ_sm j y (hBS' j hy))).contDiffWithinAt)
          |>.differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      have h2 : DifferentiableWithinAt ℝ (fun y' => u (eqK (j, i.succ)) (γ j y')) (S' j) y :=
        (((hu_sm _ _).comp_contMDiffWithinAt y (hγ_sm j y (hBS' j hy))).contDiffWithinAt)
          |>.differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      exact h1.hasFDerivWithinAt.sub h2.hasFDerivWithinAt
    let δfun : EN → EN := fun y' =>
      ∑ i : Fin n, (u' (eqK (j, i.succ)) (γ j y') - u (eqK (j, i.succ)) (γ j y')) •
        EuclideanSpace.single i (1 : ℝ)
    have hcongr : EqOn (fun y' => prJ j (Φ (γ j y')) - y') δfun (S' j) := by
      intro y' hy'
      ext i
      have hL : (prJ j (Φ (γ j y')) - y').ofLp i =
          u' (eqK (j, i.succ)) (γ j y') - u (eqK (j, i.succ)) (γ j y') := by
        change u' (eqK (j, i.succ)) (γ j y') - y'.ofLp i = _
        rw [← hu_psi j i y' hy']
      have hR : (δfun y').ofLp i =
          u' (eqK (j, i.succ)) (γ j y') - u (eqK (j, i.succ)) (γ j y') :=
        euclid_sum_single _ i
      rw [hL, hR]
    let Dδ : EN →L[ℝ] EN := ∑ i : Fin n,
      (fderivWithin ℝ (fun y' => u' (eqK (j, i.succ)) (γ j y')) (S' j) y -
        fderivWithin ℝ (fun y' => u (eqK (j, i.succ)) (γ j y')) (S' j) y).smulRight
        (EuclideanSpace.single i (1 : ℝ))
    have hhas : HasFDerivWithinAt (fun y' => prJ j (Φ (γ j y')) - y') Dδ (S' j) y :=
      (HasFDerivWithinAt.fun_sum fun i _ =>
        (hdiff_coord i).smul_const (EuclideanSpace.single i (1 : ℝ))).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y' hy' => hcongr hy') (hcongr (hBS' j hy))
    rw [hhas.fderivWithin (hS'_uniq j y (hBS' j hy))]
    calc ‖Dδ‖
        ≤ ∑ i : Fin n, ‖(fderivWithin ℝ (fun y' => u' (eqK (j, i.succ)) (γ j y')) (S' j) y -
            fderivWithin ℝ (fun y' => u (eqK (j, i.succ)) (γ j y')) (S' j) y).smulRight
            (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single, norm_one,
            mul_one]
          exact (hc1 (eqK (j, i.succ)) j y hy).le
      _ = ε * (n : ℝ) := by simp [mul_comm]
      _ ≤ 1 / 2 := hε1
  refine ⟨?_, ?_⟩
  · -- Injectivity of Φ
    intro z₁ z₂ h12
    by_cases hnear : ∃ j : Fin m, z₁ ∈ Uj j ∧ z₂ ∈ Uj j
    · obtain ⟨j, hz₁, hz₂⟩ := hnear
      let y₁ : EN := IM (ej j z₁)
      let y₂ : EN := IM (ej j z₂)
      let Bj_o : Set EN := range IM ∩ Metric.ball (cj j) (3 * rj j / 4)
      have hBj_conv : Convex ℝ Bj_o := hconv_IM.inter (convex_ball _ _)
      have hBj_B : Bj_o ⊆ B j := fun y hy => ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩
      have hBj_S' : Bj_o ⊆ S' j := fun y hy => hBS' j (hBj_B hy)
      have hBj_uniq : UniqueDiffOn ℝ Bj_o := IM.uniqueDiffOn.inter Metric.isOpen_ball
      have hy₁ : y₁ ∈ Bj_o := ⟨mem_range_self _, hz₁.2⟩
      have hy₂ : y₂ ∈ Bj_o := ⟨mem_range_self _, hz₂.2⟩
      let err : EN → EN := fun y => prJ j (Φ (γ j y)) - y
      have hΦ_sm : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) ∞ Φ := by
        have : Φ = fun z => ∑ s : Fin K, u' s z • EuclideanSpace.single s (1 : ℝ) := by
          ext z s; change u' s z = _; simp [Pi.single_apply]
        rw [this]
        exact ContMDiff.sum fun s _ => (hu' s).smul contMDiff_const
      have herr_diff : DifferentiableOn ℝ err Bj_o := fun y hy => by
        have h1 : ContDiffWithinAt ℝ ∞ (fun y' => prJ j (Φ (γ j y'))) (S' j) y :=
          (((prJ j).contDiff.contMDiff.comp hΦ_sm) (γ j y) |>.comp_contMDiffWithinAt y
            (hγ_sm j y (hBj_S' hy))).contDiffWithinAt
        exact ((h1.differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)).sub
          differentiableWithinAt_id).mono hBj_S'
      have herr_norm : ∀ y ∈ Bj_o, ‖fderivWithin ℝ err Bj_o y‖ ≤ 1 / 2 := fun y hy => by
        have h1 : ContDiffWithinAt ℝ ∞ (fun y' => prJ j (Φ (γ j y'))) (S' j) y :=
          (((prJ j).contDiff.contMDiff.comp hΦ_sm) (γ j y) |>.comp_contMDiffWithinAt y
            (hγ_sm j y (hBj_S' hy))).contDiffWithinAt
        have hds : DifferentiableWithinAt ℝ err (S' j) y :=
          (h1.differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)).sub differentiableWithinAt_id
        have heq : fderivWithin ℝ err Bj_o y = fderivWithin ℝ err (S' j) y :=
          (hds.hasFDerivWithinAt.mono hBj_S').fderivWithin (hBj_uniq y hy)
        rw [heq]; exact hprJ_err_fderiv j y (hBj_B hy)
      have hmvt := hBj_conv.norm_image_sub_le_of_norm_fderivWithin_le herr_diff herr_norm hy₂ hy₁
      have hγ₁ : γ j y₁ = z₁ := by dsimp only [γ, y₁]; rw [IM.left_inv, (ej j).left_inv hz₁.1]
      have hγ₂ : γ j y₂ = z₂ := by dsimp only [γ, y₂]; rw [IM.left_inv, (ej j).left_inv hz₂.1]
      have herr_sub : err y₁ - err y₂ = -(y₁ - y₂) := by
        simp [err, hγ₁, hγ₂, h12]
      rw [herr_sub, norm_neg] at hmvt
      have h0 : ‖y₁ - y₂‖ = 0 := by linarith [norm_nonneg (y₁ - y₂)]
      have hy_eq : y₁ = y₂ := sub_eq_zero.mp (norm_eq_zero.mp h0)
      exact (ej j).injOn hz₁.1 hz₂.1 (IM.injective hy_eq)
    · have hpD : (z₁, z₂) ∈ D := by
        intro hm
        obtain ⟨j, h1, h2⟩ := mem_iUnion.mp hm
        exact hnear ⟨j, h1, h2⟩
      have hsep : η ≤ ‖ι z₁ - ι z₂‖ := hD_sep (z₁, z₂) hpD
      have hclose : ∀ z : M, ‖Φ z - ι z‖ ≤ ε * (K : ℝ) := fun z => by
        have heq : Φ z - ι z =
            ∑ s : Fin K, (u' s z - u s z) • EuclideanSpace.single s (1 : ℝ) := by
          ext s; change u' s z - u s z = _; simp [Pi.single_apply]
        rw [heq]
        calc ‖∑ s : Fin K, (u' s z - u s z) • EuclideanSpace.single s (1 : ℝ)‖
            ≤ ∑ s : Fin K, ‖(u' s z - u s z) • EuclideanSpace.single s (1 : ℝ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _s : Fin K, ε := Finset.sum_le_sum fun s _ => by
              rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
              exact (hc0 s z).le
          _ = ε * (K : ℝ) := by simp [mul_comm]
      have hεK : ε * (K : ℝ) < η / 4 := by
        have hle : ε ≤ η / (4 * ((K : ℝ) + 1)) := min_le_right _ _
        calc ε * (K : ℝ)
            ≤ (η / (4 * ((K : ℝ) + 1))) * (K : ℝ) :=
              mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg K)
          _ < (η / (4 * ((K : ℝ) + 1))) * ((K : ℝ) + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = η / 4 := by field_simp
      have htri : ‖ι z₁ - ι z₂‖ ≤ ‖Φ z₁ - ι z₁‖ + ‖Φ z₂ - ι z₂‖ := by
        have : ι z₁ - ι z₂ = -(Φ z₁ - ι z₁) + (Φ z₂ - ι z₂) := by rw [h12]; abel
        rw [this]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      linarith [hclose z₁, hclose z₂]
  · -- Immersion: injectivity of mfderiv Φ z for every z : M
    intro z
    obtain ⟨j, hzj⟩ := hcov z
    let y : EN := IM (ej j z)
    have hyB : y ∈ B j :=
      ⟨mem_range_self _,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr (xpt j)]) hzj.2)⟩
    have hyS' : y ∈ S' j := hBS' j hyB
    have hγy : γ j y = z := by dsimp only [γ, y]; rw [IM.left_inv, (ej j).left_inv hzj.1]
    have hΦ_sm : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) ∞ Φ := by
      have : Φ = fun w => ∑ s : Fin K, u' s w • EuclideanSpace.single s (1 : ℝ) := by
        ext w s; change u' s w = _; simp [Pi.single_apply]
      rw [this]
      exact ContMDiff.sum fun s _ => (hu' s).smul contMDiff_const
    -- Chain rule along γ j : S' j → M and its left inverse IM ∘ ej j
    have hγ_md : MDifferentiableWithinAt 𝓘(ℝ, EN) IM (γ j) (S' j) y :=
      (hγ_sm j y hyS').mdifferentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hcomp_fd : fderivWithin ℝ (fun y' => prJ j (Φ (γ j y'))) (S' j) y =
        (prJ j).comp ((mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) Φ z).comp
          (mfderivWithin 𝓘(ℝ, EN) IM (γ j) (S' j) y)) := by
      have hm1 : MDifferentiableAt IM 𝓘(ℝ, EN) (fun w => prJ j (Φ w)) z :=
        ((prJ j).contDiff.contMDiff.comp hΦ_sm).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      have hm2 : mfderiv IM 𝓘(ℝ, EN) (fun w => prJ j (Φ w)) z =
          (prJ j).comp (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) Φ z) := by
        have hc := mfderiv_comp z
          ((prJ j).contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
          (hΦ_sm.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
        have hpr : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) 𝓘(ℝ, EN) (prJ j) (Φ z) = prJ j := by
          rw [mfderiv_eq_fderiv]; exact (prJ j).fderiv
        rwa [hpr] at hc
      have huS : UniqueMDiffWithinAt 𝓘(ℝ, EN) (S' j) y := (hS'_uniq j y hyS').uniqueMDiffWithinAt
      have hmw := mfderiv_comp_mfderivWithin y (by rwa [hγy]) hγ_md huS
      rw [hγy, hm2] at hmw
      rwa [mfderivWithin_eq_fderivWithin] at hmw
    -- Show fderivWithin (prJ j ∘ Φ ∘ γ j) (S' j) y is injective
    have hfd_inj : Function.Injective
        (fderivWithin ℝ (fun y' => prJ j (Φ (γ j y'))) (S' j) y) := by
      have h1 : DifferentiableWithinAt ℝ (fun y' => prJ j (Φ (γ j y'))) (S' j) y :=
        ((((prJ j).contDiff.contMDiff.comp hΦ_sm) (γ j y)).comp_contMDiffWithinAt y
          (hγ_sm j y hyS')).contDiffWithinAt.differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      have hsub_fd : fderivWithin ℝ (fun y' => prJ j (Φ (γ j y')) - y') (S' j) y =
          fderivWithin ℝ (fun y' => prJ j (Φ (γ j y'))) (S' j) y - ContinuousLinearMap.id ℝ EN :=
        (h1.hasFDerivWithinAt.sub (hasFDerivWithinAt_id y (S' j))).fderivWithin
          (hS'_uniq j y hyS')
      have hbd := hprJ_err_fderiv j y hyB
      rw [hsub_fd] at hbd
      intro v₁ v₂ hv
      let v : EN := v₁ - v₂
      have hv0 : fderivWithin ℝ (fun y' => prJ j (Φ (γ j y'))) (S' j) y v = 0 := by
        simp [v, map_sub, hv]
      have hle : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
        calc ‖v‖
            = ‖(fderivWithin ℝ (fun y' => prJ j (Φ (γ j y'))) (S' j) y -
                ContinuousLinearMap.id ℝ EN) v‖ := by simp [hv0]
          _ ≤ ‖fderivWithin ℝ (fun y' => prJ j (Φ (γ j y'))) (S' j) y -
                ContinuousLinearMap.id ℝ EN‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
          _ ≤ (1 / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg v]))
    -- Show mfderivWithin (γ j) (S' j) y is surjective (right inverse mfderiv (IM ∘ ej j) z)
    have hγ_surj : Function.Surjective (mfderivWithin 𝓘(ℝ, EN) IM (γ j) (S' j) y) := by
      have hch_md : MDifferentiableAt IM 𝓘(ℝ, EN) (fun w => IM (ej j w)) z :=
        ((contMDiffAt_iff_target.mp ((contMDiffOn_chart (I := IM) (x := xpt j)).contMDiffAt
          ((ej j).open_source.mem_nhds hzj.1))).2).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      let Wz : Set M := (ej j).source ∩ (fun w => IM (ej j w)) ⁻¹' Metric.ball (cj j) (rj j)
      have hWz_open : IsOpen Wz :=
        (IM.continuous.comp_continuousOn (ej j).continuousOn).isOpen_inter_preimage
          (ej j).open_source Metric.isOpen_ball
      have hzW : z ∈ Wz :=
        ⟨hzj.1, Metric.ball_subset_ball (by linarith [hr (xpt j)]) hzj.2⟩
      have hmaps : MapsTo (fun w => IM (ej j w)) Wz (S' j) :=
        fun w hw => ⟨mem_range_self _, hw.2⟩
      have huWz : UniqueMDiffWithinAt IM Wz z := hWz_open.uniqueMDiffWithinAt hzW
      have hcomp_id := mfderivWithin_comp z hγ_md hch_md.mdifferentiableWithinAt hmaps huWz
      have heq_id : EqOn ((γ j) ∘ fun w => IM (ej j w)) id Wz := fun w hw => by
        simp [γ, IM.left_inv, (ej j).left_inv hw.1]
      have hlhs : mfderivWithin IM IM ((γ j) ∘ fun w => IM (ej j w)) Wz z =
          ContinuousLinearMap.id ℝ (TangentSpace IM z) := by
        rw [mfderivWithin_congr heq_id (heq_id hzW),
          mfderivWithin_of_isOpen hWz_open hzW, mfderiv_id]
      intro v
      refine ⟨mfderivWithin IM 𝓘(ℝ, EN) (fun w => IM (ej j w)) Wz z v, ?_⟩
      have h1 := congr_arg (fun L => L v) (hlhs.symm.trans hcomp_id)
      exact h1.symm
    -- Conclude mfderiv Φ z is injective
    intro v₁ v₂ hv
    obtain ⟨u₁, rfl⟩ := hγ_surj v₁
    obtain ⟨u₂, rfl⟩ := hγ_surj v₂
    have : u₁ = u₂ := hfd_inj (by rw [hcomp_fd]; exact congr_arg (prJ j) hv)
    rw [this]

end

end Mo434857Proof

/-! ### 9. Main Theorem: Mostow-Palais smooth equivariant embedding for manifolds with corners -/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_434857.main := by
  intro d n G M _ _ _ _ _ _ _ _ _ _ _ _ _ hact
  let IG := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let IM := modelWithCornersEuclideanQuadrant n
  -- Endow G with its Borel σ-algebra and normalized left-Haar probability measure
  have _ : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul IG ∞ (G := G)).continuous
      continuous_inv := (contMDiff_inv IG ∞ (G := G)).continuous }
  have _ : SecondCountableTopology G := Mo434857Proof.secondCountable_of_compact_charted (d := d) G
  let msG : MeasurableSpace G := borel G
  have _ : @BorelSpace G _ msG := ⟨rfl⟩
  let Ktop : TopologicalSpace.PositiveCompacts G :=
    { carrier := univ
      isCompact' := isCompact_univ
      interior_nonempty' := by rw [interior_univ]; exact univ_nonempty }
  let μ : @Measure G msG := @Measure.haarMeasure G _ _ _ msG _ Ktop
  have _ : @Measure.IsHaarMeasure G _ _ msG μ := Measure.isHaarMeasure_haarMeasure Ktop
  have hμ_univ : μ univ = 1 := Measure.haarMeasure_self
  have _ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  -- Construct non-equivariant corner embedding + C¹-stability data
  obtain ⟨m, K, γ, B, S', u, ε, hε, hB_cp, hBS', hS'_conv, hS'_uniq, hγ_sm, hu_sm, hstab⟩ :=
    Mo434857Proof.exists_corner_embedding_c1_stable (n := n) M
  -- Apply Peter-Weyl C¹-approximation to each of the K scalar coordinates
  have hper : ∀ s : Fin K, ∃ (Ns : ℕ)
      (ρs : G →* (EuclideanSpace ℝ (Fin Ns) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin Ns)))
      (fs : M → EuclideanSpace ℝ (Fin Ns))
      (ℓs : EuclideanSpace ℝ (Fin Ns) →L[ℝ] ℝ),
      ContMDiff (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin Ns)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin Ns)) ∞
        (fun p : G × EuclideanSpace ℝ (Fin Ns) => ρs p.1 p.2) ∧
      ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin Ns)) ∞ fs ∧
      (∀ (a : G) (z : M), fs (a • z) = ρs a (fs z)) ∧
      (∀ z : M, |ℓs (fs z) - u s z| < ε) ∧
      (∀ (j : Fin m), ∀ y ∈ B j,
        ‖fderivWithin ℝ (fun y' => ℓs (fs (γ j y'))) (S' j) y -
          fderivWithin ℝ (fun y' => u s (γ j y')) (S' j) y‖ < ε) :=
    fun s => Mo434857Proof.peter_weyl_scalar_c1_approx (d := d) (n := n) G M μ hact γ B S'
      hB_cp hBS' hS'_conv hS'_uniq hγ_sm (u s) (hu_sm s) hε
  -- Take the orthogonal direct sum of the K finite-dimensional orthogonal representations
  obtain ⟨N, ρ, f, ℓ, hρ_sm, hf_sm, hf_eq, hc0, hc1⟩ :=
    Mo434857Proof.direct_sum_equivariant (d := d) (n := n) G M K u ε γ B S' hper
  let u' : Fin K → M → ℝ := fun s z => ℓ s (f z)
  have hu'_sm : ∀ s : Fin K, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (u' s) :=
    fun s => (ℓ s).contDiff.contMDiff.comp hf_sm
  obtain ⟨hΦ_inj, hΦ_imm⟩ := hstab u' hu'_sm hc0 hc1
  let Ltot : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ => WithLp.toLp 2 fun s => ℓ s ξ
        map_add' := fun ξ₁ ξ₂ => by ext s; exact map_add (ℓ s) ξ₁ ξ₂
        map_smul' := fun c ξ => by ext s; exact map_smul (ℓ s) c ξ }
  have hf_inj : Function.Injective f := fun z₁ z₂ h =>
    hΦ_inj (congr_arg Ltot h)
  have hf_emb : Topology.IsEmbedding f :=
    hf_sm.continuous.isClosedEmbedding hf_inj |>.isEmbedding
  have hf_imm : ∀ x : M, Function.Injective
      (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x) := by
    intro x v₁ v₂ hv
    have hchain : mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) (Ltot ∘ f) x =
        Ltot.comp (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x) := by
      have hc := mfderiv_comp x
        (Ltot.contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
        (hf_sm.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      have hL : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, EuclideanSpace ℝ (Fin K))
          Ltot (f x) = Ltot := by rw [mfderiv_eq_fderiv]; exact Ltot.fderiv
      rwa [hL] at hc
    exact hΦ_imm x (by
      change (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) (Ltot ∘ f) x) v₁ =
        (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin K)) (Ltot ∘ f) x) v₂
      rw [hchain]; exact congr_arg Ltot hv)
  exact ⟨N, ρ, f, hρ_sm, hf_sm, hf_emb, hf_imm, hf_eq⟩
