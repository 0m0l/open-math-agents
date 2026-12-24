import OMAStatements.S_mse_490449
import Mathlib

/- The first proof by @Mapika (#35068) used simple functions, as in
Pietro Majer's answer to MathOverflow 142111. Here we integrate over levels. -/

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mse_490449.main := by
  intro Ω _ μ μ₀ hμ hμ₀
  constructor
  · intro h f hf ⟨C, hC⟩
    -- The layer cake formula on a fixed finite interval applies after a shift.
    have layer (ν : Measure Ω) [IsFiniteMeasure ν] :
        (∫ x, f x ∂ν) =
          (∫ t in Set.Ioc 0 (C + C), ν.real {x | t ≤ f x + C}) - (ν Set.univ).toReal * C := by
      have hi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun x => by simpa using hC x)
      have hg : Integrable (fun x => f x + C) ν := hi.add (integrable_const C)
      rw [← hg.integral_eq_integral_Ioc_meas_le
        (ae_of_all _ fun x => by change 0 ≤ f x + C; linarith [(abs_le.mp (hC x)).1])
        (M := C + C) (ae_of_all _ fun x => add_le_add (abs_le.mp (hC x)).2 le_rfl),
        integral_add hi (integrable_const C), integral_const, smul_eq_mul, measureReal_def,
        add_sub_cancel_right]
    have mass := h Set.univ MeasurableSet.univ
    obtain ⟨M, hM⟩ := mass.bddAbove_range
    simp_rw [layer]
    refine Tendsto.sub ?_ (mass.mul_const C)
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const M) ?_ ?_
    · intro n
      apply Measurable.aestronglyMeasurable
      apply Measurable.ennreal_toReal
      exact Antitone.measurable fun _ _ hst => measure_mono fun _ hx => le_trans hst hx
    · intro n
      refine ae_of_all _ fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans (hM ⟨n, rfl⟩)
    · exact ae_of_all _ fun t => h _ (measurableSet_le measurable_const (hf.add_const C))
  · intro h A hA
    have ht := h (A.indicator 1) (measurable_const.indicator hA) ⟨1, fun x => by
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx]⟩
    simp only [integral_indicator_one hA] at ht
    exact ht
