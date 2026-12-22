import OMAStatements.S_arxiv_2404_13717

-- Rewrite fderiv as a line derivative (deriv along t), let simp compute everything, grind closes.
open OMA.S_arxiv_2404_13717 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_13717.main := by
  unfold H R F
  simp (disch := fun_prop) [funext_iff, Fin.forall_fin_succ, ← DifferentiableAt.lineDeriv_eq_fderiv, lineDeriv]
  grind
