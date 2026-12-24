import OMAStatements.S_mo_372989

open OMA.S_mo_372989

theorem OMA.solution : type_of% @OMA.S_mo_372989.main := by
  intro X Y A B hodd heq
  by_contra! h
  have hprod : (A * X).natDegree ≤ A.natDegree + X.natDegree :=
    Polynomial.natDegree_mul_le
  have hsum : (A * X + B).natDegree ≤ max (A * X).natDegree B.natDegree :=
    Polynomial.natDegree_add_le _ _
  have hpow : (X ^ 5).natDegree = 5 * X.natDegree := by
    rw [Polynomial.natDegree_pow]
  have hlt : (A * X + B).natDegree < (X ^ 5).natDegree := by
    have ha := le_max_left A.natDegree B.natDegree
    have hb := le_max_right A.natDegree B.natDegree
    omega
  have hdegree := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_pow, hpow] at hdegree
  obtain ⟨k, hk⟩ := hodd
  omega
