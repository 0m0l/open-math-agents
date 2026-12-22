import OMAStatements.S_mo_65029

theorem OMA.solution : type_of% @OMA.S_mo_65029.main := by
  intro α _ μ f g s hf hg hs hfin hconv ε hε
  exact MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hf hg hs hfin hconv hε
