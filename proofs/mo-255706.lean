import OMAStatements.S_mo_255706

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_255706.main := by
  intro Ω ι E m _ _ _ _ _ _ μ _ X Y hx hy hi
  dsimp only
  have hc t := condExp_of_stronglyMeasurable ((Filtration.natural X hx).le t)
    (Filtration.stronglyAdapted_natural hx t) (hi t)
  simp only [hc, and_congr_left_iff]
  intro _
  refine ⟨fun h t => ((Filtration.stronglyAdapted_natural hy t).mono (h t)).measurable, ?_⟩
  intro h t
  exact iSup₂_le fun j hj => (h j).comap_le.trans ((Filtration.natural X hx).mono hj)
