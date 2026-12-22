import OMAStatements.S_mo_384550

open OMA.S_mo_384550

namespace OMA.P_mo_384550
open MeasureTheory

lemma tri {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ ρ ν : Measure E) :
    W1 μ ν ≤ W1 μ ρ + W1 ρ ν := by
  unfold W1
  refine iSup_le fun f => ?_
  calc ENNReal.ofReal |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ν)|
      ≤ ENNReal.ofReal (|(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ρ)|
          + |(∫ x, f.val x ∂ρ) - (∫ x, f.val x ∂ν)|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ENNReal.ofReal |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ρ)|
          + ENNReal.ofReal |(∫ x, f.val x ∂ρ) - (∫ x, f.val x ∂ν)| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add
        (le_iSup (fun g : {f : E → ℝ // LipschitzWith 1 f} =>
          ENNReal.ofReal |(∫ x, g.val x ∂μ) - (∫ x, g.val x ∂ρ)|) f)
        (le_iSup (fun g : {f : E → ℝ // LipschitzWith 1 f} =>
          ENNReal.ofReal |(∫ x, g.val x ∂ρ) - (∫ x, g.val x ∂ν)|) f)

lemma symm {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ ν : Measure E) :
    W1 μ ν = W1 ν μ := by
  unfold W1
  congr 1
  funext f
  rw [abs_sub_comm]

end OMA.P_mo_384550

theorem OMA.solution : type_of% @OMA.S_mo_384550.main := by
  intro E Ω _ _ _ _ _ _ P _ μ ν x₀ _ _ n m _ _ X Y _ _ a b
  refine (MeasureTheory.measure_mono ?_).trans (MeasureTheory.measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  rcases hω with h | h
  · have key : W1 μ.toMeasure ν.toMeasure ≤
        W1 (empirical (X ω)) (empirical (Y ω)) + (a + b) :=
      calc W1 μ.toMeasure ν.toMeasure
          ≤ W1 μ.toMeasure (empirical (X ω)) + W1 (empirical (X ω)) ν.toMeasure :=
            OMA.P_mo_384550.tri _ _ _
        _ ≤ W1 μ.toMeasure (empirical (X ω)) + (W1 (empirical (X ω)) (empirical (Y ω))
              + W1 (empirical (Y ω)) ν.toMeasure) :=
            add_le_add le_rfl (OMA.P_mo_384550.tri _ _ _)
        _ ≤ a + (W1 (empirical (X ω)) (empirical (Y ω)) + b) := by
            rw [OMA.P_mo_384550.symm (empirical (Y ω))]
            exact add_le_add h1 (add_le_add le_rfl h2)
        _ = W1 (empirical (X ω)) (empirical (Y ω)) + (a + b) := by ring
    exact absurd h (not_lt.mpr key)
  · have key : W1 (empirical (X ω)) (empirical (Y ω)) ≤
        W1 μ.toMeasure ν.toMeasure + (a + b) :=
      calc W1 (empirical (X ω)) (empirical (Y ω))
          ≤ W1 (empirical (X ω)) μ.toMeasure + W1 μ.toMeasure (empirical (Y ω)) :=
            OMA.P_mo_384550.tri _ _ _
        _ ≤ W1 (empirical (X ω)) μ.toMeasure + (W1 μ.toMeasure ν.toMeasure
              + W1 ν.toMeasure (empirical (Y ω))) :=
            add_le_add le_rfl (OMA.P_mo_384550.tri _ _ _)
        _ ≤ a + (W1 μ.toMeasure ν.toMeasure + b) := by
            rw [OMA.P_mo_384550.symm (empirical (X ω))]
            exact add_le_add h1 (add_le_add le_rfl h2)
        _ = W1 μ.toMeasure ν.toMeasure + (a + b) := by ring
    exact absurd h (not_lt.mpr key)
