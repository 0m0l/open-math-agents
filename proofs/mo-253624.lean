import OMAStatements.S_mo_253624

open OMA.S_mo_253624

-- For the one-dimensional identity matrix only the zero residue contributes.
-- Its contribution is 1 modulo 1 and 2 modulo 3, although both gcds are 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253624.main) := by
  intro h
  have := h 1 1 3 (by decide) (by decide) 1 1 (by simp)
  simp only [weightedSum] at this
  simp_rw [← (Equiv.funUnique (Fin 1) _).symm.sum_comp] at this
  norm_num [Fin.sum_univ_three, ramanujan,
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3)] at this
