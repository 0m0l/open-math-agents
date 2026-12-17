import OMAStatements.S_mo_381756

open OMA.S_mo_381756 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_381756.main := by
  intro p n c k b hp hk hb
  letI : Fact p.Prime := ⟨hp⟩
  have he : Int.natAbs ((forestChromatic c n).coeff (c + (n-k))) = n.choose k := by
    unfold forestChromatic
    rw [add_comm c, coeff_X_pow_mul,
      show (X - 1 : Polynomial ℤ) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow]
    simp [hk, Nat.choose_symm hk, Int.natAbs_mul, Int.natAbs_pow]
  rw [he]
  exact padicValNat_choose hk hb
