import OMAStatements.S_mo_144714
/- Source: https://mathoverflow.net/questions/144714
Credit: @Kay0k1
Rank-two Weil-Deligne linear algebra with nonzero monodromy in Jordan coordinates: the scaling relation forces simultaneous upper triangularity and the diagonal ratio. No p-adic comparison or Langlands claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_144714.main := by
  intro G a c d q
  constructor
  · intro h g
    simpa using And.intro (congrArg Prod.snd (h g 0 1)) (congrArg Prod.fst (h g 0 1))
  intro h g x y
  simp [(h g).1, (h g).2, mul_assoc]
