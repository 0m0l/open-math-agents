import OMAStatements.S_mo_440240

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hff hg hgg
  apply ((hf.mul hgg).sub (hg.mul hff)).congr_deriv
  rw [hf.deriv, hg.deriv]
  ring
