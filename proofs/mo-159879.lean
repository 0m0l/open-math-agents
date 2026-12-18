import OMAStatements.S_mo_159879

/-! MathOverflow 159879: n = 0, B = 0 gives a zero coefficient; n = 2, B = a a^T with a = (1, -1)
gives coefficient -2 at S = univ (sum over Fin 2 -> Bool rewritten as a sum over Bool x Bool). -/

open Matrix OMA.S_mo_159879

theorem OMA.solution : type_of% @OMA.S_mo_159879.main :=
  ⟨fun h => h 0 0 .zero ∅ (by simp [coefficient]), fun h => absurd (h 2 _ (posSemidef_vecMulVec_self_star ![1, -1]) ⊤) (by
    simp [coefficient, ← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type, signVector, sign, dotProduct])⟩
