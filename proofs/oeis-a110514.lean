import OMAStatements.S_oeis_a110514

open PowerSeries OMA.S_oeis_a110514 jacobiSym

theorem OMA.solution : type_of% @OMA.S_oeis_a110514.main := by
  have J m : jacobiSym (2 ^ m) (2 * m + 1) = if m % 4 = 1 then -1 else 1 := by
    rw [pow_left, at_two ⟨m, rfl⟩, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> grind [neg_one_pow_eq_ite]
  suffices h : G = mk _ from fun n => by rw [a, h, coeff_mk]
  rw [G, eq_comm, eq_mul_inv_iff_mul_eq (by simp)]
  ext n
  obtain _ | _ | _ | _ | _ | _ | n := n <;>
    simp [mul_sub, mul_add, coeff_mul_X_pow', coeff_X, J, Finset.sum_range_succ', Nat.add_div_right _ Nat.two_pos] <;> grind

