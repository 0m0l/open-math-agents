import OMAStatements.S_mo_368321

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hTf hT
  constructor
  · have h := hT.exp
    rwa [hTf] at h
  · exact (((hf x).exp).mul hg).congr_deriv (by ring)
