import OMAStatements.S_mo_332341
open OMA.S_mo_332341

-- A j = R + 1, B = -(R + 1)^2: completing the square shows the symbol is never positive,
-- so it never equals e > 0 and the eigen-equation forces f x = 0 almost everywhere.
theorem OMA.solution : type_of% @OMA.S_mo_332341.main := fun R _ => ⟨fun _ => R+1, -(R+1)^2, by fun_prop, by fun_prop, by simp, by simp [lt_abs], by simp; nlinarith, fun ⟨e,f,_,_,hn,h⟩ => hn (h.mono fun x hx => by
  simp at hx
  exact hx.resolve_left (by simp [symbol, Fin.sum_univ_succ]; nlinarith [sq_nonneg (2*x 0+R+1), sq_nonneg (2*x 1+R+1), sq_nonneg (2*x 2+R+1)]))⟩
