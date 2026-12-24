import OMAStatements.S_mo_441351

/-! The negative identity makes the observation constant. Integrating a nonnegative function against its pushforward gives zero or infinity, whereas a unit interval has mass one. -/
open MeasureTheory Set OMA.S_mo_441351

theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨fun x => -x, 0, measurable_id.neg, ?_⟩
  rintro ⟨K,hK⟩
  obtain ⟨hm, he⟩ := hK (Ioc 0 1) measurableSet_Ioc
  have hc : observation (fun x : ℝ => -x) 0 = fun _ => 0 := by
    funext x
    simp [observation]
  rw [hc, lintegral_map hm measurable_const] at he
  by_cases hz : K 0 (Ioc 0 1) = 0
  · simp [hz, Real.volume_Ioc] at he
  · simp [lintegral_const, hz, Real.volume_Ioc] at he
