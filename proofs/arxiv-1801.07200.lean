import OMAStatements.S_arxiv_1801_07200

open OMA.S_arxiv_1801_07200

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07200.main := by
  intro n l e _ _ _ charge _ tableau k _ i j _
  unfold onWall addableResidue
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
