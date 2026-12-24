import OMAStatements.S_mo_48576

/-!
Source: https://mathoverflow.net/questions/48576
Credit: @Kay0k1

For the commutator relator, the bicommutant of the two commuting generators is commutative, excluding any noncommutative factor. Algebraic bicommutant argument only, not a classification.
-/

theorem OMA.solution : type_of% @OMA.S_mo_48576.main := by
  intro A _ a b h L x y hx hy
  exact hx y (hy a rfl h) (hy b h.symm rfl)
