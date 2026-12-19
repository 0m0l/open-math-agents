import OMAStatements.S_mo_57645
import Mathlib

open MeasureTheory OMA.S_mo_57645

theorem OMA.solution : type_of% @OMA.S_mo_57645.main := by
  intro G X Y _ _ _ _ P _ hact I hImeas hImax hcomp
  have hprob : ∀ g : G, IsProbabilityMeasure (ShiftFamily (G := G) P g) := fun g =>
    Measure.isProbabilityMeasure_map (hact g).aemeasurable
  refine ⟨fun g h => ?_, ?_⟩
  · have key : ∀ k : G, Measure.map I (ShiftFamily (G := G) P k) = Measure.map I P := by
      intro k
      unfold ShiftFamily
      rw [Measure.map_map hImeas (hact k)]
      congr 1
      funext x
      exact hImax.1 k x
    rw [key g, key h]
  · intro Z _ _ S hS hanc
    have hX : Nonempty X := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := (hprob 1).measure_univ
      rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at this
      exact zero_ne_one this
    have hZ : Nonempty Z := ⟨S (Classical.arbitrary X)⟩
    have hsep : ∀ U : Set Z, MeasurableSet U →
        (∀ᵐ x ∂(ShiftFamily (G := G) P 1), S x ∈ U) ∨
          (∀ᵐ x ∂(ShiftFamily (G := G) P 1), S x ∉ U) := by
      intro U hU
      set c : ℝ := (ShiftFamily (G := G) P 1).real (S ⁻¹' U)
      have hint : ∀ θ : G, Integrable ((S ⁻¹' U).indicator (1 : X → ℝ)) (ShiftFamily P θ) := by
        intro θ
        have := hprob θ
        exact (integrable_const (1 : ℝ)).indicator (hS hU)
      have hval : ∀ θ : G, ∫ x, (S ⁻¹' U).indicator (1 : X → ℝ) x ∂(ShiftFamily P θ) = c := by
        intro θ
        rw [integral_indicator_one (hS hU)]
        simp only [c, Measure.real]
        rw [← Measure.map_apply hS hU, ← Measure.map_apply hS hU, hanc θ 1]
      have hae := hcomp _ c hint hval 1
      by_cases hc : c = 1
      · left
        filter_upwards [hae] with x hx
        by_contra hn
        rw [Set.indicator_of_notMem (by simpa using hn)] at hx
        exact zero_ne_one (hx.trans hc)
      · right
        filter_upwards [hae] with x hx hmem
        rw [Set.indicator_of_mem (by simpa using hmem)] at hx
        exact hc hx.symm
    obtain ⟨a, ha⟩ := Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet hsep
    refine ⟨fun _ => a, measurable_const, fun g => ?_⟩
    have h1 : (ShiftFamily (G := G) P 1) (S ⁻¹' {a}ᶜ) = 0 := by
      rw [← ae_iff.mp ha]
      congr 1
    have hm : MeasurableSet (S ⁻¹' {a}ᶜ) := hS (measurableSet_singleton a).compl
    have h2 : (ShiftFamily (G := G) P g) (S ⁻¹' {a}ᶜ) = 0 := by
      rw [← Measure.map_apply hS (measurableSet_singleton a).compl, hanc g 1,
        Measure.map_apply hS (measurableSet_singleton a).compl, h1]
    rw [Filter.EventuallyEq, ae_iff]
    convert h2 using 2
    ext x
    simp
