import OMAStatements.S_mo_265360

-- Problem: MO 265360 (for q > 0, a coprime to q and 0 ≤ x < q, the product a*x is
-- divisible by q only when x = 0)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x hq hcop hx
  constructor
  · intro h
    have hd : q ∣ a * x := Nat.dvd_of_mod_eq_zero h
    have hq' : q ∣ x := hcop.symm.dvd_of_dvd_mul_left hd
    exact Nat.eq_zero_of_dvd_of_lt hq' hx
  · intro h
    subst h
    simp
