import OMAStatements.S_mo_372989

/-!
Source: https://mathoverflow.net/questions/372989
Credit: @Kay0k1

Polynomial solutions of the quintic Y² = X⁵ + AX + B with odd degree X. Degree parity prevents leading cancellation and forces 4 deg X ≤ max(deg A, deg B). No claim for even degree or rational denominators.
-/

open OMA.S_mo_372989

theorem OMA.solution : type_of% @OMA.S_mo_372989.main := by
  intro X Y A B ho he
  obtain ⟨k,hk⟩ := ho
  by_contra hn
  have h : (A*X+B).natDegree < (X^5).natDegree := by
    rw [Polynomial.natDegree_pow]
    apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
    have hm : (A*X).natDegree ≤ A.natDegree + X.natDegree := Polynomial.natDegree_mul_le
    omega
  have e := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h, Polynomial.natDegree_pow,
    Polynomial.natDegree_pow] at e
  omega
