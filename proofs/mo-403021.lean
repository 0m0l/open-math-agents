import OMAStatements.S_mo_403021

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C hb hc
  filter_upwards [MeasureTheory.ae_all_iff.2 hb, hc] with x hx hlim
  exact le_of_tendsto' hlim.abs hx
