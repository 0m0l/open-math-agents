import OMAStatements.S_mo_296699

theorem OMA.solution : type_of% @OMA.S_mo_296699.main := by
  intro p ℓ hℓ hp hne
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes hℓ.out hp).mpr hne.symm
