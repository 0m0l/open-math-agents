import OMAStatements.S_mo_450051

/-!
Source: https://mathoverflow.net/questions/450051
Credit: @Kay0k1

Explicit rank two matrix factorization for the given hypersurface. The signed companion matrices compose to the defining polynomial times identity. Only the composition identity is formalized, not the DG category.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450051.main := by
  intro R _ x y z u v
  constructor <;> ring
