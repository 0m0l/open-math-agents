import OMAStatements.S_mo_180477

/- Guest59's sublevel-set criterion, first formalized and proved by @JeremyDevs.
After subtracting the threshold, the sublevel set includes exactly the negative
values. Subtracting the threshold changes both candidate integrals equally. -/
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_180477.main := by
  intro X _ μ _ f hf hint r hY
  set Y := {x | f x < r}
  have hYm : MeasurableSet Y := measurableSet_lt hf measurable_const
  refine ⟨Y, rfl, hYm, hY, ?_⟩
  intro Z hZm hZ
  have hi : Integrable (fun x => f x - r) μ := hint.sub (integrable_const r)
  have bound := integral_mono (hi.indicator hYm) (hi.indicator hZm) (fun x => by
    by_cases hy : f x < r <;> by_cases hz : x ∈ Z <;>
      simp [Y, Set.indicator, hy, hz] <;> linarith)
  simpa only [integral_indicator hYm, integral_indicator hZm,
    integral_sub hint.integrableOn (integrable_const r), setIntegral_const, Measure.real,
    hY, hZ, sub_le_sub_iff_right] using bound
