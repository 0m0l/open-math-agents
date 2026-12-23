import OMAStatements.S_mo_164432
import Mathlib

namespace OMA.P164432

open MeasureTheory Topology Metric

variable {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction G E]

/-- The differential at the origin of `x |-> g • x` is invertible: the differential of
`y |-> g⁻¹ • y` at `g • 0` is a two-sided inverse, by the chain rule. -/
theorem isInvertible_fderiv (h1 : ∀ g : G, ContDiff ℝ 1 (fun x : E => g • x)) (g : G) :
    (fderiv ℝ (fun x : E => g • x) 0).IsInvertible := by
  have hd : ∀ (g : G) (x : E), HasFDerivAt (fun x : E => g • x) (fderiv ℝ (fun x : E => g • x) x) x :=
    fun g x => (((h1 g).differentiable one_ne_zero) x).hasFDerivAt
  set A := fderiv ℝ (fun x : E => g • x) 0 with hA
  set B := fderiv ℝ (fun x : E => g⁻¹ • x) (g • (0 : E)) with hB
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E := by
    have h := (hd g⁻¹ (g • (0 : E))).comp (0 : E) (hd g 0)
    have h' : HasFDerivAt (fun x : E => x) (B.comp A) 0 := by
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp [Function.comp]
    exact h'.unique (hasFDerivAt_id 0)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ E := by
    have hA' : HasFDerivAt (fun x : E => g • x) A (g⁻¹ • (g • (0 : E))) := by
      rw [inv_smul_smul]; exact hd g 0
    have h := hA'.comp (g • (0 : E)) (hd g⁻¹ (g • (0 : E)))
    have h' : HasFDerivAt (fun x : E => x) (A.comp B) (g • (0 : E)) := by
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp [Function.comp]
    exact h'.unique (hasFDerivAt_id _)
  exact ⟨ContinuousLinearEquiv.equivOfInverse A B
    (fun x => by simpa using congrArg (fun f => f x) hBA)
    (fun x => by simpa using congrArg (fun f => f x) hAB), rfl⟩

theorem key [CompleteSpace E] [ProperSpace E] [SecondCountableTopology E]
    [SecondCountableTopology (E →L[ℝ] E)]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [ContinuousSMul G E]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (h1 : ∀ g : G, ContDiff ℝ 1 (fun x : E => g • x))
    (h2 : Continuous (fun p : G × E => fderiv ℝ (fun x : E => p.1 • x) p.2)) :
    HasFDerivAt (fun x : E => ∫ g, (fderiv ℝ (fun x : E => g • x) 0).inverse (g • x) ∂μ)
      (ContinuousLinearMap.id ℝ E) 0 := by
  have hinv := isInvertible_fderiv h1
  have cA : Continuous (fun g : G => fderiv ℝ (fun x : E => g • x) 0) :=
    h2.comp (continuous_id.prodMk continuous_const)
  have cI : Continuous (fun g : G => (fderiv ℝ (fun x : E => g • x) 0).inverse) := by
    rw [continuous_iff_continuousAt]
    intro g
    obtain ⟨e, he⟩ := hinv g
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    have hu : IsUnit (fderiv ℝ (fun x : E => g • x) 0) := by
      rw [← he]; exact (ContinuousLinearEquiv.unitsEquiv ℝ E).symm e |>.isUnit
    obtain ⟨u, hu⟩ := hu
    have := NormedRing.inverse_continuousAt u
    rw [hu] at this
    exact ContinuousAt.comp (f := fun g : G => fderiv ℝ (fun x : E => g • x) 0) this
      cA.continuousAt
  have cF : ∀ x : E, Continuous
      (fun g : G => (fderiv ℝ (fun x : E => g • x) 0).inverse (g • x)) :=
    fun x => cI.clm_apply (continuous_id.smul continuous_const)
  have cF' : Continuous (fun p : G × E =>
      (fderiv ℝ (fun x : E => p.1 • x) 0).inverse.comp (fderiv ℝ (fun x : E => p.1 • x) p.2)) :=
    (cI.comp continuous_fst).clm_comp h2
  have hK : IsCompact ((Set.univ : Set G) ×ˢ closedBall (0 : E) 1) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn cF'.continuousOn
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ)
    (F := fun (x : E) (g : G) => (fderiv ℝ (fun x : E => g • x) 0).inverse (g • x))
    (F' := fun (x : E) (g : G) =>
      (fderiv ℝ (fun x : E => g • x) 0).inverse.comp (fderiv ℝ (fun x : E => g • x) x))
    (x₀ := 0) (bound := fun _ => C) (s := closedBall (0 : E) 1)
    (closedBall_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun x => (cF x).aestronglyMeasurable)
    ((cF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cF'.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g x hx => hC (g, x) ⟨Set.mem_univ _, hx⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun g x _ =>
      ((fderiv ℝ (fun x : E => g • x) 0).inverse.hasFDerivAt).comp x
        (((h1 g).differentiable one_ne_zero) x).hasFDerivAt)
  have hid : ∀ g : G, (fderiv ℝ (fun x : E => g • x) 0).inverse.comp
      (fderiv ℝ (fun x : E => g • x) 0) = ContinuousLinearMap.id ℝ E :=
    fun g => (hinv g).inverse_comp_self
  simp only [hid, integral_const, probReal_univ, one_smul] at hmain
  exact hmain

end OMA.P164432

theorem OMA.solution : type_of% @OMA.S_mo_164432.main := by
  intro m G _ _ _ _ _ _ _ _ μ _ _ h1 h2
  exact OMA.P164432.key μ h1 h2
