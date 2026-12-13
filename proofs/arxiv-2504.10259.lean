import OMAStatements.S_arxiv_2504_10259

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_10259.main := by
  intro p f s
  ext x
  simp only [OMA.S_arxiv_2504_10259.blur]
  symm
  calc
    ∫ y, f (x - y + s) * p (y - s)
      = ∫ y, (fun z => f (x - z) * p z) (y - s) := by
          congr 1
          ext y
          dsimp only
          congr 2
          abel
    _ = ∫ z, f (x - z) * p z :=
          integral_sub_right_eq_self (fun z => f (x - z) * p z) s
