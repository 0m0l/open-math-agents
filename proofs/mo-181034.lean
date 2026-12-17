import OMAStatements.S_mo_181034

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hfin hbd g
  have h1 := hbd (Subgroup.zpowers g) (hfin g).finite_zpowers
  rw [Nat.card_zpowers] at h1
  exact orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial (hfin g).orderOf_pos h1)
