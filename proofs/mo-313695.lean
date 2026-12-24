import OMAStatements.S_mo_313695

/-!
Source: https://mathoverflow.net/questions/313695
Credit: @Kay0k1

Algebraic concordance obstruction for genus-one Seifert matrices: a primitive metabolizer vector forces the negative determinant of the symmetrization to be a square (indeed an odd square). The geometric implication from sliceness is not formalized.
-/

open OMA.S_mo_313695

theorem OMA.solution : type_of% @OMA.S_mo_313695.main := by
  intro a b c x y hp h
  obtain ⟨u,v,hu⟩ := hp
  refine ⟨(2*b+1)*(u*x-v*y) + 2*c*u*y - 2*a*v*x, ?_⟩
  linear_combination -((2*b+1)^2 - 4*a*c)*(u*x+v*y+1)*hu +
    4*((2*b+1)*u*v-c*u^2-a*v^2)*h
