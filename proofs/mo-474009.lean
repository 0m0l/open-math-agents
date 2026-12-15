import OMAStatements.S_mo_474009

theorem OMA.solution : type_of% @OMA.S_mo_474009.main := fun p n hp _ hn ⟨f, hf⟩ => by
  have := hp.two_le
  have h1 : p ≤ p ^ (n - 1) := Nat.le_self_pow (by omega) p
  have h2 : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hx := hf (p ^ (n - 1) - p) (by omega)
  have hy := hf _ h2
  have hd := Polynomial.sub_dvd_eval_sub ((p ^ (n - 1) : ℕ) : ℤ) ((p ^ (n - 1) - p : ℕ) : ℤ) f
  rw [Nat.div_eq_of_lt (by omega), Nat.cast_sub h1] at hx
  rw [Nat.div_self (by omega)] at hy
  rw [Nat.cast_sub h1, sub_sub_cancel] at hd
  have := Int.modEq_iff_dvd.1 ((hx.symm.trans (Int.modEq_iff_dvd.2 hd)).trans hy)
  norm_num at this
  exact hp.ne_one (Nat.dvd_one.1 (by exact_mod_cast this))
