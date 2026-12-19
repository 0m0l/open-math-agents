import OMAStatements.S_mo_265841

-- Problem: Closedness of a set of measures, where conditional marginals are in closed ε-ball w.r.t. Wasserstein distance
-- Upstream: formal-conjectures statements/mo-265841.lean:0 (declaration OMA.S_mo_265841.main)
-- Credit: @indexasuna (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory Topology Filter Set
open OMA.S_mo_265841

section Helpers

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

private lemma integrable_of_bounded_continuous {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hB x

private lemma bcf_of_bounded_continuous {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∃ F : BoundedContinuousFunction α ℝ, ∀ x, F x = f x := by
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * B) fun x y => ?_, fun _ => rfl⟩
  rw [Real.dist_eq]
  change |f x - f y| ≤ 2 * B
  have h1 : |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
  linarith [hB x, hB y]

private lemma norm_lipschitz_shift {C : ℝ} (hC : ∀ x y : E, dist x y ≤ C)
    (x₀ : E) {f : E → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (fun y => f y - f x₀) ∧ ∀ y, |f y - f x₀| ≤ C := by
  constructor
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simpa [Real.dist_eq, one_mul] using hf.dist_le_mul a b
  · intro y
    have h1 : dist (f y) (f x₀) ≤ 1 * dist y x₀ := by simpa using hf.dist_le_mul y x₀
    rw [Real.dist_eq, one_mul] at h1
    exact h1.trans (hC y x₀)

private lemma integral_sub_shift [BorelSpace E] {C : ℝ} (hC : ∀ x y : E, dist x y ≤ C)
    (x₀ : E) (ρ₁ ρ₂ : Measure E) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {f : E → ℝ} (hf : LipschitzWith 1 f) :
    (∫ y, (f y - f x₀) ∂ρ₁) - (∫ y, (f y - f x₀) ∂ρ₂) =
      (∫ y, f y ∂ρ₁) - (∫ y, f y ∂ρ₂) := by
  have hf_bound : ∀ y, |f y| ≤ |f x₀| + C := fun y => by
    have h1 := (norm_lipschitz_shift hC x₀ hf).2 y
    have h2 : |f y| - |f x₀| ≤ |f y - f x₀| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hi1 : Integrable f ρ₁ := integrable_of_bounded_continuous ρ₁ hf.continuous hf_bound
  have hi2 : Integrable f ρ₂ := integrable_of_bounded_continuous ρ₂ hf.continuous hf_bound
  rw [integral_sub hi1 (integrable_const _), integral_sub hi2 (integrable_const _)]
  simp [measureReal_def]

private lemma clamp_lipschitz (C : ℝ) (hC0 : 0 ≤ C) (a b : ℝ) :
    |max (-C) (min C a) - max (-C) (min C b)| ≤ |a - b| := by
  have h1 : ∀ u v : ℝ, max (-C) (min C u) - max (-C) (min C v) ≤ |u - v| := by
    intro u v
    have hmin : min C u - min C v ≤ |u - v| := by
      rcases le_total C v with hCv | hvC
      · rw [min_eq_left hCv]
        have : min C u ≤ C := min_le_left _ _
        linarith [abs_nonneg (u - v)]
      · rw [min_eq_right hvC]
        have : min C u ≤ u := min_le_right _ _
        have : u - v ≤ |u - v| := le_abs_self _
        linarith
    rcases le_total (-C) (min C u) with hCu | huC
    · rw [max_eq_right hCu]
      have : min C v ≤ max (-C) (min C v) := le_max_right _ _
      linarith
    · rw [max_eq_left huC]
      have : -C ≤ max (-C) (min C v) := le_max_left _ _
      linarith [abs_nonneg (u - v)]
  rw [abs_le]
  constructor
  · have := h1 b a
    rw [abs_sub_comm] at this
    linarith
  · exact h1 a b

private lemma grid_approx_fn {C r : ℝ} (hC0 : 0 ≤ C) (hr : 0 < r)
    {Z : Finset E} (hZ : Z.Nonempty) (q : Z → ℝ) :
    let g : E → ℝ := fun y =>
      max (-C) (min C (Z.attach.inf' (Finset.attach_nonempty_iff.mpr hZ) (fun z => q z + dist y z.1)))
    LipschitzWith 1 g ∧ ∀ y, |g y| ≤ C := by
  intro g
  set h : E → ℝ := fun y =>
    Z.attach.inf' (Finset.attach_nonempty_iff.mpr hZ) (fun z => q z + dist y z.1)
  have hh_lip : ∀ y₁ y₂ : E, |h y₁ - h y₂| ≤ dist y₁ y₂ := by
    have hle : ∀ y₁ y₂ : E, h y₁ - h y₂ ≤ dist y₁ y₂ := by
      intro y₁ y₂
      rcases Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hZ)
        (fun z => q z + dist y₂ z.1) with ⟨z, hz, hzeq⟩
      have h1 : h y₁ ≤ q z + dist y₁ z.1 :=
        Finset.inf'_le (fun z => q z + dist y₁ z.1) hz
      have htri := dist_triangle y₁ y₂ z.1
      linarith
    intro y₁ y₂
    rw [abs_le]
    constructor
    · have := hle y₂ y₁; rw [dist_comm] at this; linarith
    · exact hle y₁ y₂
  constructor
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact (clamp_lipschitz C hC0 (h y₁) (h y₂)).trans (hh_lip y₁ y₂)
  · intro y
    rw [abs_le]
    constructor
    · exact le_max_left (-C) _
    · exact max_le (by linarith) (min_le_left C _)

private lemma grid_approx_close {C r : ℝ} (hC0 : 0 ≤ C)
    {M : Set E} {Z : Finset E} (hZ : Z.Nonempty)
    (hcover : ∀ y ∈ M, ∃ z ∈ Z, dist y z < r)
    {f : E → ℝ} (hf : LipschitzWith 1 f) (hfC : ∀ y, |f y| ≤ C)
    (q : Z → ℝ) (hq : ∀ z : Z, |q z - f z.1| ≤ r) :
    let g : E → ℝ := fun y =>
      max (-C) (min C (Z.attach.inf' (Finset.attach_nonempty_iff.mpr hZ) (fun z => q z + dist y z.1)))
    ∀ y ∈ M, |g y - f y| ≤ 3 * r := by
  intro g y hy
  set h : E → ℝ := fun u =>
    Z.attach.inf' (Finset.attach_nonempty_iff.mpr hZ) (fun z => q z + dist u z.1)
  have hf_le_C : f y ≤ C := (abs_le.mp (hfC y)).2
  have hnegC_le_f : -C ≤ f y := (abs_le.mp (hfC y)).1
  have h_lower : f y - r ≤ h y := by
    rw [Finset.le_inf'_iff]
    intro z _
    have hlip : dist (f y) (f z.1) ≤ dist y z.1 := by
      simpa [one_mul] using hf.dist_le_mul y z.1
    rw [Real.dist_eq] at hlip
    have hfz : f y - f z.1 ≤ dist y z.1 := (abs_le.mp hlip).2
    have hqz : f z.1 - q z ≤ r := by linarith [(abs_le.mp (hq z)).1]
    linarith
  have h_upper : h y ≤ f y + 3 * r := by
    rcases hcover y hy with ⟨z₀, hz₀, hdist⟩
    have hinf : h y ≤ q ⟨z₀, hz₀⟩ + dist y z₀ :=
      Finset.inf'_le (fun z : Z => q z + dist y z.1) (Finset.mem_attach Z ⟨z₀, hz₀⟩)
    have hlip : dist (f z₀) (f y) ≤ dist z₀ y := by
      simpa [one_mul] using hf.dist_le_mul z₀ y
    rw [Real.dist_eq, dist_comm] at hlip
    have hfz : f z₀ - f y ≤ dist y z₀ := (abs_le.mp hlip).2
    have hqz : q ⟨z₀, hz₀⟩ - f z₀ ≤ r := (abs_le.mp (hq ⟨z₀, hz₀⟩)).2
    linarith
  have hg_lower : f y - 3 * r ≤ g y := by
    have hr0 : 0 ≤ r := by
      rcases hcover y hy with ⟨z₀, _, hdist⟩
      linarith [dist_nonneg (x := y) (y := z₀)]
    have h1 : f y - r ≤ min C (h y) := le_min (by linarith) h_lower
    have h2 : min C (h y) ≤ g y := le_max_right (-C) _
    linarith
  have hg_upper : g y ≤ f y + 3 * r := by
    have hr0 : 0 ≤ r := by
      rcases hcover y hy with ⟨z₀, _, hdist⟩
      linarith [dist_nonneg (x := y) (y := z₀)]
    have h1 : min C (h y) ≤ h y := min_le_right C _
    exact max_le (by linarith) (by linarith)
  rw [abs_le]
  constructor <;> linarith

private lemma integral_sub_le_of_compact_bound [BorelSpace E]
    (ρ : Measure E) [IsProbabilityMeasure ρ]
    {M : Set E} (hM : MeasurableSet M)
    {C δ₁ : ℝ} (hC0 : 0 ≤ C) (hδ₁ : 0 ≤ δ₁)
    {g f : E → ℝ} (hg : Continuous g) (hf : Continuous f)
    (hgC : ∀ y, |g y| ≤ C) (hfC : ∀ y, |f y| ≤ C)
    (hclose : ∀ y ∈ M, |g y - f y| ≤ δ₁) :
    |(∫ y, g y ∂ρ) - (∫ y, f y ∂ρ)| ≤ δ₁ + 2 * C * (ρ Mᶜ).toReal := by
  have hig : Integrable g ρ := integrable_of_bounded_continuous ρ hg hgC
  have hif : Integrable f ρ := integrable_of_bounded_continuous ρ hf hfC
  rw [← integral_sub hig hif]
  have h1 : |∫ y, (g y - f y) ∂ρ| ≤ ∫ y, |g y - f y| ∂ρ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => g y - f y)
  have h2 : ∫ y, |g y - f y| ∂ρ ≤
      ∫ y, (δ₁ + Mᶜ.indicator (fun _ => 2 * C) y) ∂ρ := by
    refine integral_mono (hig.sub hif).abs ?_ fun y => ?_
    · exact (integrable_const δ₁).add ((integrable_const (2 * C)).indicator hM.compl)
    · by_cases hy : y ∈ M
      · have hyc : y ∉ Mᶜ := fun h => h hy
        rw [indicator_of_notMem hyc, add_zero]
        exact hclose y hy
      · have hyc : y ∈ Mᶜ := hy
        rw [indicator_of_mem hyc]
        have htri : |g y - f y| ≤ |g y| + |f y| := abs_sub _ _
        linarith [hgC y, hfC y]
  have h3 : ∫ y, (δ₁ + Mᶜ.indicator (fun _ => 2 * C) y) ∂ρ =
      δ₁ + 2 * C * (ρ Mᶜ).toReal := by
    rw [integral_add (integrable_const δ₁) ((integrable_const (2 * C)).indicator hM.compl)]
    rw [integral_const, integral_indicator_const _ hM.compl]
    simp [measureReal_def, mul_comm]
  linarith

private lemma exists_continuous_bump_pos_integral
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E]
    (μ₁ : Measure E) [IsProbabilityMeasure μ₁]
    {h : E → ℝ} (hh_meas : Measurable h)
    {B c : ℝ} (hB0 : 0 ≤ B) (hc : 0 < c)
    (hhB : ∀ x, |h x| ≤ B)
    {S : Set E} (hS_meas : MeasurableSet S) (hS_pos : 0 < μ₁ S)
    (hS_gt : ∀ x ∈ S, c < h x) :
    ∃ φ : C(E, ℝ), (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ 0 < ∫ x, φ x * h x ∂μ₁ := by
  have hS_ne_top : μ₁ S ≠ ⊤ := measure_ne_top μ₁ S
  have hSc_ne_top : μ₁ Sᶜ ≠ ⊤ := measure_ne_top μ₁ Sᶜ
  set s : ℝ := (μ₁ S).toReal
  have hs_pos : 0 < s := ENNReal.toReal_pos hS_pos.ne' hS_ne_top
  set α_r : ℝ := min (s / 2) ((c * s) / (4 * (c + 2 * B + 1)))
  have hα_pos : 0 < α_r := by
    apply lt_min (by linarith)
    positivity
  set α : ENNReal := ENNReal.ofReal α_r
  have hα_ne : α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
  rcases hS_meas.exists_isClosed_sdiff_lt hS_ne_top hα_ne with ⟨F, hFS, hF_closed, hSF_lt⟩
  rcases hS_meas.compl.exists_isClosed_sdiff_lt hSc_ne_top hα_ne with ⟨F', hF'Sc, hF'_closed, hScF'_lt⟩
  have hdisj : Disjoint F' F :=
    disjoint_of_subset hF'Sc hFS disjoint_compl_left
  rcases exists_continuous_zero_one_of_isClosed hF'_closed hF_closed hdisj with
    ⟨φ, hφ0, hφ1, hφ_Icc⟩
  refine ⟨φ, hφ_Icc, ?_⟩
  have hφ_cont : Continuous φ := φ.continuous
  have hφ_bound : ∀ x, |φ x * h x| ≤ B := fun x => by
    rw [abs_mul, abs_of_nonneg (hφ_Icc x).1]
    have h1 : φ x * |h x| ≤ 1 * |h x| :=
      mul_le_mul_of_nonneg_right (hφ_Icc x).2 (abs_nonneg _)
    linarith [hhB x]
  have hint_φh : Integrable (fun x => φ x * h x) μ₁ :=
    Integrable.of_bound (hφ_cont.aestronglyMeasurable.mul hh_meas.aestronglyMeasurable) B
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hφ_bound x)
  have hF_meas : MeasurableSet F := hF_closed.measurableSet
  have hFF'_meas : MeasurableSet (F ∪ F')ᶜ := (hF_closed.union hF'_closed).measurableSet.compl
  have hlower_pt : ∀ x,
      F.indicator (fun _ => c) x - (F ∪ F')ᶜ.indicator (fun _ => B) x ≤ φ x * h x := by
    intro x
    by_cases hxF : x ∈ F
    · have hxU : x ∉ (F ∪ F')ᶜ := fun h => h (Or.inl hxF)
      have hφx : φ x = 1 := hφ1 hxF
      rw [indicator_of_mem hxF, indicator_of_notMem hxU, sub_zero, hφx, one_mul]
      exact le_of_lt (hS_gt x (hFS hxF))
    · by_cases hxF' : x ∈ F'
      · have hxU : x ∉ (F ∪ F')ᶜ := fun h => h (Or.inr hxF')
        have hφx : φ x = 0 := hφ0 hxF'
        rw [indicator_of_notMem hxF, indicator_of_notMem hxU, sub_zero, hφx, zero_mul]
      · have hxU : x ∈ (F ∪ F')ᶜ := fun h => h.elim hxF hxF'
        rw [indicator_of_notMem hxF, indicator_of_mem hxU, zero_sub]
        have h1 : -B ≤ h x := (abs_le.mp (hhB x)).1
        have h2 : φ x * (-B) ≤ φ x * h x :=
          mul_le_mul_of_nonneg_left h1 (hφ_Icc x).1
        have h3 : -B ≤ φ x * (-B) := by nlinarith [(hφ_Icc x).2]
        linarith
  have hint_rhs : Integrable (fun x =>
      F.indicator (fun _ => c) x - (F ∪ F')ᶜ.indicator (fun _ => B) x) μ₁ :=
    ((integrable_const c).indicator hF_meas).sub ((integrable_const B).indicator hFF'_meas)
  have hint_le : ∫ x, (F.indicator (fun _ => c) x - (F ∪ F')ᶜ.indicator (fun _ => B) x) ∂μ₁ ≤
      ∫ x, φ x * h x ∂μ₁ :=
    integral_mono hint_rhs hint_φh hlower_pt
  have hrhs_eq : ∫ x, (F.indicator (fun _ => c) x - (F ∪ F')ᶜ.indicator (fun _ => B) x) ∂μ₁ =
      c * (μ₁ F).toReal - B * (μ₁ (F ∪ F')ᶜ).toReal := by
    rw [integral_sub ((integrable_const c).indicator hF_meas)
      ((integrable_const B).indicator hFF'_meas)]
    rw [integral_indicator_const _ hF_meas, integral_indicator_const _ hFF'_meas]
    simp [measureReal_def, mul_comm]
  have hF_toReal : s - α_r ≤ (μ₁ F).toReal := by
    have hsub : μ₁ S ≤ μ₁ F + μ₁ (S \ F) := by
      calc μ₁ S ≤ μ₁ (F ∪ (S \ F)) := measure_mono (fun x hx => by
            by_cases hxF : x ∈ F
            · exact Or.inl hxF
            · exact Or.inr ⟨hx, hxF⟩)
        _ ≤ μ₁ F + μ₁ (S \ F) := measure_union_le _ _
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ₁ F, measure_ne_top μ₁ _⟩) hsub
    rw [ENNReal.toReal_add (measure_ne_top μ₁ F) (measure_ne_top μ₁ _)] at htr
    have hSF_r : (μ₁ (S \ F)).toReal ≤ α_r := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt hSF_lt)
      rwa [ENNReal.toReal_ofReal hα_pos.le] at this
    linarith
  have hU_toReal : (μ₁ (F ∪ F')ᶜ).toReal ≤ 2 * α_r := by
    have hsub : (F ∪ F')ᶜ ⊆ (S \ F) ∪ (Sᶜ \ F') := by
      intro x hx
      have hxF : x ∉ F := fun h => hx (Or.inl h)
      have hxF' : x ∉ F' := fun h => hx (Or.inr h)
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hxS, hxF⟩
      · exact Or.inr ⟨hxS, hxF'⟩
    have hm : μ₁ (F ∪ F')ᶜ ≤ μ₁ (S \ F) + μ₁ (Sᶜ \ F') :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hm2 : μ₁ (F ∪ F')ᶜ ≤ α + α := hm.trans (add_le_add hSF_lt.le hScF'_lt.le)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hm2
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα_pos.le] at htr
    linarith
  have hα_bound : α_r * (c + 2 * B) < c * s := by
    have h1 : α_r ≤ (c * s) / (4 * (c + 2 * B + 1)) := min_le_right _ _
    have hden : 0 < c + 2 * B + 1 := by linarith
    have h2 : α_r * (4 * (c + 2 * B + 1)) ≤ c * s := by
      rwa [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have hpos : 0 < c * (μ₁ F).toReal - B * (μ₁ (F ∪ F')ᶜ).toReal := by
    have h1 : c * (s - α_r) ≤ c * (μ₁ F).toReal := mul_le_mul_of_nonneg_left hF_toReal hc.le
    have h2 : B * (μ₁ (F ∪ F')ᶜ).toReal ≤ B * (2 * α_r) := mul_le_mul_of_nonneg_left hU_toReal hB0
    nlinarith
  linarith

private lemma kernel_integral_continuous [BorelSpace E]
    (π : Kernel E E) [IsMarkovKernel π] (hπ : Continuous (kernelProbability π))
    (F : BoundedContinuousFunction E ℝ) :
    Continuous (fun x : E => ∫ y, F y ∂(π x)) := by
  have h1 : Continuous (fun μ : ProbabilityMeasure E => ∫ y, F y ∂(μ : Measure E)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
  exact h1.comp hπ

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_265841.main := by
  intro E _ _ _ _ _ hbound ε hε θ π _ hπ
  by_cases hE_empty : IsEmpty E
  · haveI : IsEmpty (E × E) := ⟨fun p => hE_empty.false p.1⟩
    haveI : IsEmpty (ProbabilityMeasure (E × E)) :=
      ⟨fun μ => by
        have h0 : (μ : Measure (E × E)) Set.univ = 0 := by
          rw [Set.eq_empty_of_isEmpty (Set.univ : Set (E × E)), measure_empty]
        have h1 : (μ : Measure (E × E)) Set.univ = 1 := measure_univ
        exact zero_ne_one (h0.symm.trans h1)⟩
    rw [Set.eq_empty_of_isEmpty (Admissible θ π ε)]
    exact isClosed_empty
  · rw [not_isEmpty_iff] at hE_empty
    haveI : Nonempty E := hE_empty
    rcases hbound with ⟨C, hC⟩
    let x₀ : E := Classical.arbitrary E
    have hC0 : 0 ≤ C := by simpa using hC x₀ x₀
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro μ hμ_not
    simp only [Set.mem_compl_iff, Admissible, Set.mem_setOf_eq] at hμ_not
    push_neg at hμ_not
    rcases hμ_not with ⟨μ₁, K, hK, hμ_eq, hfail⟩
    haveI : IsMarkovKernel K := hK
    have hdisint_of_mem : ∀ ν ∈ Admissible θ π ε,
        let ν₁ : ProbabilityMeasure E := ⟨(ν : Measure (E × E)).fst, inferInstance⟩
        let Kν : Kernel E E := (ν : Measure (E × E)).condKernel
        WassersteinBall (ν₁ : Measure E) (θ : Measure E) ε ∧
          ∀ᵐ x ∂(ν₁ : Measure E), WassersteinBall (Kν x) (π x) ε := by
      intro ν hν
      refine hν ⟨(ν : Measure (E × E)).fst, inferInstance⟩ (ν : Measure (E × E)).condKernel
        inferInstance ?_
      exact ((Measure.condKernel.instIsCondKernel (ν : Measure (E × E))).disintegrate).symm
    by_cases hfail1 : ¬ WassersteinBall (μ₁ : Measure E) (θ : Measure E) ε
    · -- Case 1: marginal μ₁ fails Wasserstein ball
      unfold WassersteinBall at hfail1
      push_neg at hfail1
      rcases hfail1 with ⟨f0, hf0_lip, hf0_gt⟩
      let f : E → ℝ := fun y => f0 y - f0 x₀
      have hf_lip : LipschitzWith 1 f := (norm_lipschitz_shift hC x₀ hf0_lip).1
      have hf_bound : ∀ y, |f y| ≤ C := (norm_lipschitz_shift hC x₀ hf0_lip).2
      have hf_gt : (∫ y, f y ∂(μ₁ : Measure E)) - (∫ y, f y ∂(θ : Measure E)) > ε := by
        rw [integral_sub_shift hC x₀ (μ₁ : Measure E) (θ : Measure E) hf0_lip]
        exact hf0_gt
      rcases bcf_of_bounded_continuous (f := fun p : E × E => f p.1)
        (hf_lip.continuous.comp continuous_fst) (fun p => hf_bound p.1) with ⟨G, hG⟩
      let t : ℝ := (∫ y, f y ∂(θ : Measure E)) + ε
      let U : Set (ProbabilityMeasure (E × E)) :=
        {ν | t < ∫ p, G p ∂(ν : Measure (E × E))}
      refine ⟨U, ?_, ?_, ?_⟩
      · intro ν hνU hνA
        have hball := (hdisint_of_mem ν hνA).1
        have hle : (∫ x, f x ∂((ν : Measure (E × E)).fst)) - (∫ x, f x ∂(θ : Measure E)) ≤ ε :=
          hball f hf_lip
        have hint_ν : ∫ p, G p ∂(ν : Measure (E × E)) =
            ∫ x, f x ∂((ν : Measure (E × E)).fst) := by
          have h1 : (fun p : E × E => G p) = fun p => f p.1 := funext hG
          rw [h1, Measure.fst, integral_map measurable_fst.aemeasurable
            hf_lip.continuous.aestronglyMeasurable]
        have hlt : t < ∫ p, G p ∂(ν : Measure (E × E)) := hνU
        rw [hint_ν] at hlt
        dsimp only [t] at hlt
        linarith
      · exact isOpen_Ioi.preimage
          (ProbabilityMeasure.continuous_integral_boundedContinuousFunction G)
      · show t < ∫ p, G p ∂(μ : Measure (E × E))
        let f1 : E × E → ℝ := fun p => f p.1
        have hf1_cont : Continuous f1 := hf_lip.continuous.comp continuous_fst
        have hf1_bound : ∀ p, |f1 p| ≤ C := fun p => hf_bound p.1
        have h1 : (fun p : E × E => G p) = f1 := funext hG
        rw [h1, hμ_eq, Measure.integral_compProd
          (integrable_of_bounded_continuous _ hf1_cont hf1_bound)]
        dsimp only [f1]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        dsimp only [t]
        linarith
    · -- Case 2: conditional kernel K fails Wasserstein ball on a positive-measure set
      push_neg at hfail1
      have hfail2 : ¬ (∀ᵐ x ∂(μ₁ : Measure E), WassersteinBall (K x) (π x) ε) :=
        Filter.not_eventually.mpr (hfail hfail1)
      let Bad : Set E := {x | ¬ WassersteinBall (K x) (π x) ε}
      have hBad_pos : (μ₁ : Measure E) Bad ≠ 0 := by
        intro h0
        apply hfail2
        exact measure_mono_null (fun x hx => hx) h0
      let BadM : ℕ → Set E := fun m =>
        {x | ∃ f : E → ℝ, LipschitzWith 1 f ∧ (∀ y, |f y| ≤ C) ∧
          ε + 1 / ((m : ℝ) + 1) < (∫ y, f y ∂(K x)) - (∫ y, f y ∂(π x))}
      have hBad_sub : Bad ⊆ ⋃ m : ℕ, BadM m := by
        intro x hx
        simp only [Bad, mem_setOf_eq, WassersteinBall] at hx
        push_neg at hx
        rcases hx with ⟨f0, hf0_lip, hf0_gt⟩
        have hshift := integral_sub_shift hC x₀ (K x) (π x) hf0_lip
        have hgap : 0 < ((∫ y, (f0 y - f0 x₀) ∂(K x)) - (∫ y, (f0 y - f0 x₀) ∂(π x))) - ε := by
          linarith
        rcases exists_nat_one_div_lt hgap with ⟨m, hm⟩
        exact mem_iUnion.mpr ⟨m, fun y => f0 y - f0 x₀,
          (norm_lipschitz_shift hC x₀ hf0_lip).1,
          (norm_lipschitz_shift hC x₀ hf0_lip).2, by linarith⟩
      have hex_m : ∃ m : ℕ, (μ₁ : Measure E) (BadM m) ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hu : (μ₁ : Measure E) (⋃ m : ℕ, BadM m) = 0 :=
          measure_iUnion_null hall
        exact hBad_pos (measure_mono_null hBad_sub hu)
      rcases hex_m with ⟨m, hm_ne⟩
      set γ : ℝ := 1 / ((m : ℝ) + 1)
      have hγ_pos : 0 < γ := by positivity
      set δ : ENNReal := (μ₁ : Measure E) (BadM m)
      have hδ_pos : 0 < δ := pos_iff_ne_zero.mpr hm_ne
      have hδ_ne_top : δ ≠ ⊤ := measure_ne_top _ _
      set η_r : ℝ := min (1 / 4) (γ / (8 * (C + 1)))
      have hη_pos : 0 < η_r := lt_min (by norm_num) (by positivity)
      set η : ENNReal := ENNReal.ofReal η_r
      have hη_ne_zero : η ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
      have hη_ne_top : η ≠ ⊤ := ENNReal.ofReal_ne_top
      set α : ENNReal := η * (δ / 4)
      have hα_pos : 0 < α := ENNReal.mul_pos hη_ne_zero (ENNReal.div_pos hδ_pos.ne' ENNReal.ofNat_ne_top).ne'
      -- Tightness of the two second marginals
      let νK : Measure E := ((μ₁ : Measure E).compProd K).snd
      let νπ : Measure E := ((μ₁ : Measure E).compProd π).snd
      haveI : IsProbabilityMeasure νK := by
        dsimp only [νK]; infer_instance
      haveI : IsProbabilityMeasure νπ := by
        dsimp only [νπ]; infer_instance
      rcases MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := νK)
        (measure_ne_top νK univ) hα_pos.ne' with ⟨M₁, _, hM₁_comp, hM₁_lt⟩
      rcases MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := νπ)
        (measure_ne_top νπ univ) hα_pos.ne' with ⟨M₂, _, hM₂_comp, hM₂_lt⟩
      let M : Set E := M₁ ∪ M₂
      have hM_comp : IsCompact M := hM₁_comp.union hM₂_comp
      have hM_meas : MeasurableSet M := hM_comp.isClosed.measurableSet
      have hνK_Mc : νK Mᶜ < α := by
        have hsub : Mᶜ ⊆ univ \ M₁ := fun y hy => ⟨mem_univ y, fun h => hy (Or.inl h)⟩
        exact (measure_mono hsub).trans_lt hM₁_lt
      have hνπ_Mc : νπ Mᶜ < α := by
        have hsub : Mᶜ ⊆ univ \ M₂ := fun y hy => ⟨mem_univ y, fun h => hy (Or.inr h)⟩
        exact (measure_mono hsub).trans_lt hM₂_lt
      have hlint_K : ∫⁻ x, K x Mᶜ ∂(μ₁ : Measure E) = νK Mᶜ := by
        have h1 : νK Mᶜ = ((μ₁ : Measure E).compProd K) (univ ×ˢ Mᶜ) := by
          dsimp only [νK]
          rw [Measure.snd_apply hM_meas.compl]
          congr 1; ext ⟨x, y⟩; simp
        rw [h1, Measure.compProd_apply_prod MeasurableSet.univ hM_meas.compl]
        simp
      have hlint_π : ∫⁻ x, π x Mᶜ ∂(μ₁ : Measure E) = νπ Mᶜ := by
        have h1 : νπ Mᶜ = ((μ₁ : Measure E).compProd π) (univ ×ˢ Mᶜ) := by
          dsimp only [νπ]
          rw [Measure.snd_apply hM_meas.compl]
          congr 1; ext ⟨x, y⟩; simp
        rw [h1, Measure.compProd_apply_prod MeasurableSet.univ hM_meas.compl]
        simp
      let BadTail : Set E := {x | η ≤ K x Mᶜ + π x Mᶜ}
      have hBadTail_lt : (μ₁ : Measure E) BadTail < δ / 2 := by
        have hmeas_sum : AEMeasurable (fun x => K x Mᶜ + π x Mᶜ) (μ₁ : Measure E) :=
          ((Kernel.measurable_coe K hM_meas.compl).add
            (Kernel.measurable_coe π hM_meas.compl)).aemeasurable
        have hmarkov : η * (μ₁ : Measure E) BadTail ≤
            ∫⁻ x, (K x Mᶜ + π x Mᶜ) ∂(μ₁ : Measure E) :=
          mul_meas_ge_le_lintegral₀ hmeas_sum η
        have hsum_lint : ∫⁻ x, (K x Mᶜ + π x Mᶜ) ∂(μ₁ : Measure E) < η * (δ / 2) := by
          rw [lintegral_add_left (Kernel.measurable_coe K hM_meas.compl), hlint_K, hlint_π]
          have h1 : νK Mᶜ + νπ Mᶜ < α + α := ENNReal.add_lt_add hνK_Mc hνπ_Mc
          have h2 : α + α = η * (δ / 2) := by
            dsimp only [α]
            rw [← mul_add]
            congr 1
            rw [← ENNReal.add_div, ← two_mul]
            rw [show (4 : ENNReal) = 2 * 2 by norm_num,
              ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
          rwa [h2] at h1
        have hmul_lt : η * (μ₁ : Measure E) BadTail < η * (δ / 2) := hmarkov.trans_lt hsum_lint
        by_contra hge
        have hge' : δ / 2 ≤ (μ₁ : Measure E) BadTail := not_lt.mp hge
        exact not_le_of_gt hmul_lt (mul_le_mul_of_nonneg_left hge' zero_le)
      let GoodSet : Set E := BadM m \ BadTail
      have hGood_pos : 0 < (μ₁ : Measure E) GoodSet := by
        by_contra h0
        have h0' : (μ₁ : Measure E) GoodSet = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        have hsub : BadM m ⊆ GoodSet ∪ BadTail := fun x hx => by
          by_cases ht : x ∈ BadTail
          · exact Or.inr ht
          · exact Or.inl ⟨hx, ht⟩
        have hle : δ ≤ (μ₁ : Measure E) GoodSet + (μ₁ : Measure E) BadTail :=
          (measure_mono hsub).trans (measure_union_le _ _)
        rw [h0', zero_add] at hle
        have hlt : δ < δ / 2 := hle.trans_lt hBadTail_lt
        have hhalf : δ / 2 ≤ δ := ENNReal.div_le_of_le_mul (by
          calc δ = δ * 1 := (mul_one δ).symm
            _ ≤ δ * 2 := mul_le_mul_of_nonneg_left (by norm_num) zero_le)
        exact not_lt_of_ge hhalf hlt
      -- M must be nonempty since GoodSet is nonempty and K x Mᶜ + π x Mᶜ < η ≤ 1/4 < 2
      have hM_nonempty : M.Nonempty := by
        by_contra hMe
        rw [Set.not_nonempty_iff_eq_empty] at hMe
        have hGood_ne : GoodSet.Nonempty := nonempty_of_measure_ne_zero hGood_pos.ne'
        rcases hGood_ne with ⟨x, _, hx_not⟩
        simp only [BadTail, mem_setOf_eq, hMe, compl_empty, measure_univ] at hx_not
        have hη_le : η ≤ 1 + 1 := by
          calc η ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ ≤ 1 + 1 := by norm_num
        exact hx_not hη_le
      -- Finite r-net of compact M and finite value grid Q
      set r : ℝ := γ / 24
      have hr_pos : 0 < r := by positivity
      have hcov : M ⊆ ⋃ z ∈ M, Metric.ball z r := fun y hy =>
        mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self hr_pos⟩
      rcases hM_comp.elim_finite_subcover_image (fun z _ => Metric.isOpen_ball) hcov with
        ⟨Z, hZM, hZ_fin, hZ_cov⟩
      let Zf : Finset E := hZ_fin.toFinset
      have hZf_nonempty : Zf.Nonempty := by
        rcases hM_nonempty with ⟨y, hy⟩
        rcases mem_iUnion₂.mp (hZ_cov hy) with ⟨z, hz, _⟩
        exact ⟨z, hZ_fin.mem_toFinset.mpr hz⟩
      have hZf_cov : ∀ y ∈ M, ∃ z ∈ Zf, dist y z < r := by
        intro y hy
        rcases mem_iUnion₂.mp (hZ_cov hy) with ⟨z, hz, hball⟩
        exact ⟨z, hZ_fin.mem_toFinset.mpr hz, hball⟩
      let Ngrid : ℕ := Nat.ceil (C / r)
      let Q : Finset ℝ := (Finset.Icc (-(Ngrid : ℤ)) (Ngrid : ℤ)).image (fun k : ℤ => (k : ℝ) * r)
      have hQ_approx : ∀ v : ℝ, |v| ≤ C → ∃ q ∈ Q, |q - v| ≤ r := by
        intro v hv
        let k : ℤ := ⌊v / r⌋
        have hk_le : (k : ℝ) ≤ v / r := Int.floor_le (v / r)
        have hlt_k : v / r < (k : ℝ) + 1 := Int.lt_floor_add_one (v / r)
        have hv_abs : |v / r| ≤ (Ngrid : ℝ) := by
          rw [abs_div, abs_of_pos hr_pos]
          exact (div_le_div_of_nonneg_right hv hr_pos.le).trans (Nat.le_ceil _)
        have hk_le_N : k ≤ (Ngrid : ℤ) := by
          have : (k : ℝ) ≤ (Ngrid : ℝ) := hk_le.trans (abs_le.mp hv_abs).2
          exact_mod_cast this
        have hnegN_le_k : -(Ngrid : ℤ) ≤ k ∨ k = -(Ngrid : ℤ) - 1 := by
          have h1 : -((Ngrid : ℝ)) - 1 < (k : ℝ) := by
            have := (abs_le.mp hv_abs).1
            linarith
          have h2 : (-(Ngrid : ℤ) - 1 : ℤ) < k := by exact_mod_cast h1
          omega
        rcases hnegN_le_k with hge | heq
        · refine ⟨(k : ℝ) * r, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hge, hk_le_N⟩, rfl⟩, ?_⟩
          rw [abs_le]
          have h1 : (k : ℝ) * r ≤ v := (le_div_iff₀ hr_pos).mp hk_le
          have h2 : v < ((k : ℝ) + 1) * r := (div_lt_iff₀ hr_pos).mp hlt_k
          constructor <;> linarith
        · refine ⟨(-(Ngrid : ℤ) : ℝ) * r,
            Finset.mem_image.mpr ⟨-(Ngrid : ℤ), Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by push_cast; ring⟩, ?_⟩
          have h1 : v < ((k : ℝ) + 1) * r := (div_lt_iff₀ hr_pos).mp hlt_k
          have h2 : (-(Ngrid : ℤ) : ℝ) * r ≤ v := by
            have := (abs_le.mp hv_abs).1
            have := (le_div_iff₀ hr_pos).mp this
            simpa using this
          have h3 : ((k : ℝ) + 1) = (-(Ngrid : ℤ) : ℝ) := by
            rw [heq]; push_cast; ring
          rw [h3] at h1
          rw [abs_le]
          constructor <;> linarith
      -- Finite family of 1-Lipschitz bounded functions indexed by q : Zf → Q
      let gOf : (Zf → Q) → E → ℝ := fun q y =>
        max (-C) (min C (Zf.attach.inf' (Finset.attach_nonempty_iff.mpr hZf_nonempty)
          (fun z => (q z : ℝ) + dist y z.1)))
      let Sq : (Zf → Q) → Set E := fun q =>
        {x | ε + γ / 2 < (∫ y, gOf q y ∂(K x)) - (∫ y, gOf q y ∂(π x))}
      have hGood_sub : GoodSet ⊆ ⋃ q : Zf → Q, Sq q := by
        intro x hx
        rcases hx with ⟨⟨f, hf_lip, hf_bound, hf_gt⟩, hx_not_tail⟩
        have htail : K x Mᶜ + π x Mᶜ < η := not_le.mp hx_not_tail
        have hchoose : ∀ z : Zf, ∃ w : Q, |(w : ℝ) - f z.1| ≤ r := fun z => by
          rcases hQ_approx (f z.1) (hf_bound z.1) with ⟨w, hwQ, hw_close⟩
          exact ⟨⟨w, hwQ⟩, hw_close⟩
        choose q hq using hchoose
        refine mem_iUnion.mpr ⟨q, ?_⟩
        have hg_lip : LipschitzWith 1 (gOf q) :=
          (grid_approx_fn hC0 hr_pos hZf_nonempty (fun z => (q z : ℝ))).1
        have hg_bound : ∀ y, |gOf q y| ≤ C :=
          (grid_approx_fn hC0 hr_pos hZf_nonempty (fun z => (q z : ℝ))).2
        have hclose : ∀ y ∈ M, |gOf q y - f y| ≤ 3 * r :=
          grid_approx_close hC0 hZf_nonempty hZf_cov hf_lip hf_bound (fun z => (q z : ℝ)) hq
        have hdiff_K := integral_sub_le_of_compact_bound (K x) hM_meas hC0 (by positivity)
          hg_lip.continuous hf_lip.continuous hg_bound hf_bound hclose
        have hdiff_π := integral_sub_le_of_compact_bound (π x) hM_meas hC0 (by positivity)
          hg_lip.continuous hf_lip.continuous hg_bound hf_bound hclose
        have htail_r : (K x Mᶜ).toReal + (π x Mᶜ).toReal ≤ η_r := by
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
          have h1 := ENNReal.toReal_mono hη_ne_top htail.le
          rwa [ENNReal.toReal_ofReal hη_pos.le] at h1
        have hC_tail : 2 * C * ((K x Mᶜ).toReal + (π x Mᶜ).toReal) < γ / 4 := by
          have h1 : η_r ≤ γ / (8 * (C + 1)) := min_le_right _ _
          have h2 : 2 * C * η_r ≤ 2 * C * (γ / (8 * (C + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
          have h3 : 2 * C * (γ / (8 * (C + 1))) < γ / 4 := by
            have hC1 : 0 < C + 1 := by linarith
            rw [show 2 * C * (γ / (8 * (C + 1))) = (C * γ) / (4 * (C + 1)) by field_simp; ring]
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          have h4 : 2 * C * ((K x Mᶜ).toReal + (π x Mᶜ).toReal) ≤ 2 * C * η_r :=
            mul_le_mul_of_nonneg_left htail_r (by linarith)
          linarith
        have hK_low : (∫ y, f y ∂(K x)) - (3 * r + 2 * C * (K x Mᶜ).toReal) ≤
            ∫ y, gOf q y ∂(K x) := by
          linarith [(abs_le.mp hdiff_K).1]
        have hπ_up : ∫ y, gOf q y ∂(π x) ≤
            (∫ y, f y ∂(π x)) + (3 * r + 2 * C * (π x Mᶜ).toReal) := by
          linarith [(abs_le.mp hdiff_π).2]
        show ε + γ / 2 < (∫ y, gOf q y ∂(K x)) - (∫ y, gOf q y ∂(π x))
        have hr6 : 6 * r = γ / 4 := by dsimp only [r]; ring
        linarith
      have hex_q : ∃ q : Zf → Q, 0 < (μ₁ : Measure E) (Sq q) := by
        by_contra hall
        push_neg at hall
        have hall0 : ∀ q : Zf → Q, (μ₁ : Measure E) (Sq q) = 0 := fun q =>
          nonpos_iff_eq_zero.mp (hall q)
        have hu : (μ₁ : Measure E) (⋃ q : Zf → Q, Sq q) = 0 :=
          measure_iUnion_null hall0
        exact hGood_pos.ne' (measure_mono_null hGood_sub hu)
      rcases hex_q with ⟨q, hSq_pos⟩
      let g : E → ℝ := gOf q
      have hg_lip : LipschitzWith 1 g :=
        (grid_approx_fn hC0 hr_pos hZf_nonempty (fun z => (q z : ℝ))).1
      have hg_bound : ∀ y, |g y| ≤ C :=
        (grid_approx_fn hC0 hr_pos hZf_nonempty (fun z => (q z : ℝ))).2
      rcases bcf_of_bounded_continuous hg_lip.continuous hg_bound with ⟨gBCF, hgBCF⟩
      have hπ_int_cont : Continuous (fun x => ∫ y, g y ∂(π x)) := by
        have h1 := kernel_integral_continuous π hπ gBCF
        have heq : (fun x => ∫ y, gBCF y ∂(π x)) = fun x => ∫ y, g y ∂(π x) := by
          ext x; exact integral_congr_ae (Eventually.of_forall hgBCF)
        rwa [heq] at h1
      have hK_int_meas : Measurable (fun x => ∫ y, g y ∂(K x)) := by
        have hsm : StronglyMeasurable (fun x => ∫ y, (fun (_ : E) (z : E) => g z) x y ∂(K x)) :=
          StronglyMeasurable.integral_kernel_prod_right (f := fun (_ : E) (z : E) => g z)
            (hg_lip.continuous.comp continuous_snd).stronglyMeasurable
        exact hsm.measurable
      let hfn : E → ℝ := fun x => (∫ y, g y ∂(K x)) - (∫ y, g y ∂(π x)) - ε
      have hh_meas : Measurable hfn :=
        (hK_int_meas.sub hπ_int_cont.measurable).sub measurable_const
      have hh_bound : ∀ x, |hfn x| ≤ 2 * C + ε := fun x => by
        have h1 : |∫ y, g y ∂(K x)| ≤ C := by
          have ha : |∫ y, g y ∂(K x)| ≤ ∫ y, |g y| ∂(K x) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
          have hb : ∫ y, |g y| ∂(K x) ≤ ∫ _y, C ∂(K x) :=
            integral_mono (integrable_of_bounded_continuous _ hg_lip.continuous hg_bound).abs
              (integrable_const C) hg_bound
          simpa [measureReal_def] using ha.trans hb
        have h2 : |∫ y, g y ∂(π x)| ≤ C := by
          have ha : |∫ y, g y ∂(π x)| ≤ ∫ y, |g y| ∂(π x) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
          have hb : ∫ y, |g y| ∂(π x) ≤ ∫ _y, C ∂(π x) :=
            integral_mono (integrable_of_bounded_continuous _ hg_lip.continuous hg_bound).abs
              (integrable_const C) hg_bound
          simpa [measureReal_def] using ha.trans hb
        have h3 := abs_le.mp h1
        have h4 := abs_le.mp h2
        rw [abs_le]
        constructor <;> dsimp only [hfn] <;> linarith
      have hSq_meas : MeasurableSet (Sq q) := by
        have heq : Sq q = hfn ⁻¹' Ioi (γ / 2) := by
          ext x; simp only [Sq, mem_setOf_eq, mem_preimage, mem_Ioi, hfn]; constructor <;> intro h <;> linarith
        rw [heq]
        exact hh_meas measurableSet_Ioi
      have hSq_gt : ∀ x ∈ Sq q, γ / 2 < hfn x := fun x hx => by
        change ε + γ / 2 < (∫ y, gOf q y ∂(K x)) - (∫ y, gOf q y ∂(π x)) at hx
        dsimp only [hfn, g]
        linarith
      rcases exists_continuous_bump_pos_integral (μ₁ : Measure E) hh_meas
        (by linarith) (by positivity) hh_bound hSq_meas hSq_pos hSq_gt with
        ⟨φ, hφ_Icc, hφ_int_pos⟩
      let Gfn : E × E → ℝ := fun p => φ p.1 * (g p.2 - (∫ z, g z ∂(π p.1)) - ε)
      have hG_cont : Continuous Gfn :=
        (φ.continuous.comp continuous_fst).mul
          (((hg_lip.continuous.comp continuous_snd).sub
            (hπ_int_cont.comp continuous_fst)).sub continuous_const)
      have hG_bound : ∀ p : E × E, |Gfn p| ≤ 2 * C + ε := fun p => by
        dsimp only [Gfn]
        rw [abs_mul, abs_of_nonneg (hφ_Icc p.1).1]
        have hπ_b : |∫ z, g z ∂(π p.1)| ≤ C := by
          have ha : |∫ z, g z ∂(π p.1)| ≤ ∫ z, |g z| ∂(π p.1) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
          have hb : ∫ z, |g z| ∂(π p.1) ≤ ∫ _z, C ∂(π p.1) :=
            integral_mono (integrable_of_bounded_continuous _ hg_lip.continuous hg_bound).abs
              (integrable_const C) hg_bound
          simpa [measureReal_def] using ha.trans hb
        have hinner : |g p.2 - (∫ z, g z ∂(π p.1)) - ε| ≤ 2 * C + ε := by
          have h1 := abs_le.mp (hg_bound p.2)
          have h2 := abs_le.mp hπ_b
          rw [abs_le]
          constructor <;> linarith
        have hle1 : φ p.1 * |g p.2 - (∫ z, g z ∂(π p.1)) - ε| ≤
            1 * |g p.2 - (∫ z, g z ∂(π p.1)) - ε| :=
          mul_le_mul_of_nonneg_right (hφ_Icc p.1).2 (abs_nonneg _)
        linarith
      rcases bcf_of_bounded_continuous hG_cont hG_bound with ⟨GBCF, hGBCF⟩
      let U : Set (ProbabilityMeasure (E × E)) :=
        {ν | 0 < ∫ p, GBCF p ∂(ν : Measure (E × E))}
      refine ⟨U, ?_, ?_, ?_⟩
      · intro ν hνU hνA
        have hcond := (hdisint_of_mem ν hνA).2
        have hν_disint : (ν : Measure (E × E)) =
            (ν : Measure (E × E)).fst.compProd (ν : Measure (E × E)).condKernel :=
          ((Measure.condKernel.instIsCondKernel (ν : Measure (E × E))).disintegrate).symm
        have hν_int : ∫ p, GBCF p ∂(ν : Measure (E × E)) ≤ 0 := by
          have heq1 : (fun p => GBCF p) = Gfn := funext hGBCF
          rw [heq1, hν_disint, Measure.integral_compProd
            (integrable_of_bounded_continuous _ hG_cont hG_bound)]
          refine integral_nonpos_of_ae ?_
          filter_upwards [hcond] with x hx
          have hig : Integrable g ((ν : Measure (E × E)).condKernel x) :=
            integrable_of_bounded_continuous _ hg_lip.continuous hg_bound
          have hinner : ∫ y, Gfn (x, y) ∂((ν : Measure (E × E)).condKernel x) =
              φ x * ((∫ y, g y ∂((ν : Measure (E × E)).condKernel x)) - (∫ z, g z ∂(π x)) - ε) := by
            dsimp only [Gfn]
            rw [integral_const_mul]
            congr 1
            have hsub1 : Integrable (fun y => g y - ∫ z, g z ∂(π x))
                ((ν : Measure (E × E)).condKernel x) := hig.sub (integrable_const _)
            rw [integral_sub hsub1 (integrable_const ε),
              integral_sub hig (integrable_const _)]
            simp [measureReal_def]
          rw [hinner]
          have hwb : (∫ y, g y ∂((ν : Measure (E × E)).condKernel x)) - (∫ z, g z ∂(π x)) ≤ ε :=
            hx g hg_lip
          exact mul_nonpos_of_nonneg_of_nonpos (hφ_Icc x).1 (by linarith)
        have hlt : 0 < ∫ p, GBCF p ∂(ν : Measure (E × E)) := hνU
        linarith
      · exact isOpen_Ioi.preimage
          (ProbabilityMeasure.continuous_integral_boundedContinuousFunction GBCF)
      · show 0 < ∫ p, GBCF p ∂(μ : Measure (E × E))
        have heq1 : (fun p => GBCF p) = Gfn := funext hGBCF
        rw [heq1, hμ_eq, Measure.integral_compProd
          (integrable_of_bounded_continuous _ hG_cont hG_bound)]
        have heq2 : (fun x => ∫ y, Gfn (x, y) ∂(K x)) = fun x => φ x * hfn x := by
          ext x
          have hig : Integrable g (K x) :=
            integrable_of_bounded_continuous _ hg_lip.continuous hg_bound
          dsimp only [Gfn, hfn]
          rw [integral_const_mul]
          congr 1
          have hsub1 : Integrable (fun y => g y - ∫ z, g z ∂(π x)) (K x) :=
            hig.sub (integrable_const _)
          rw [integral_sub hsub1 (integrable_const ε),
            integral_sub hig (integrable_const _)]
          simp [measureReal_def]
        rw [heq2]
        exact hφ_int_pos
