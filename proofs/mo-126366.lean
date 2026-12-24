import OMAStatements.S_mo_126366

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := fun _ _ hp h => Nat.totient_prime hp ▸ Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.2 h).symm)
