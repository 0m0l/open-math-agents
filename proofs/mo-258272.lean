import OMAStatements.S_mo_258272
-- Beyond an upper bound for Y, the event {Y ≤ a} is everything, so its probability is 1,
-- which is at least the probability of any event.

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_258272.main := by
  intro Ω _ μ _ X Y _ _ _ _ _ hY _ _
  obtain ⟨C, hC⟩ := hY
  refine ⟨C, fun a ha => ?_⟩
  have h : {ω | Y ω ≤ a} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω => (hC ω).trans ha.le
  rw [h, measure_univ]
  exact prob_le_one
