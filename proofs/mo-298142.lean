import OMAStatements.S_mo_298142

open OMA.S_mo_298142 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298142.main) := by
  intro h
  have he := h 1 (fun _ => 0) (by decide) (fun a b _ => Subsingleton.elim a b) 1
  simp [g, formula, partialG, G, Fin.prod_univ_succ, Fin.sum_univ_succ] at he
  rw [modByMonic_X] at he
  have hh := congrArg (Polynomial.eval (0 : ℚ)) he
  norm_num at hh
