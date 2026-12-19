import OMAStatements.S_oeis_a110408

open OMA.S_oeis_a110408 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110408.main) := by
  intro h
  have d (m : ℕ) : 7 ∣ Nat.ofDigits 10 (List.replicate m [7,7]).flatten := by
    induction m <;> simp_all [List.replicate_succ, Nat.ofDigits] <;> omega
  have := (h 77 (by decide)).mp (fun m _ hp => by
    change (7+10*(7+10*Nat.ofDigits 10 (List.replicate m [7,7]).flatten)).Prime at hp
    have := d m
    rcases hp.eq_one_or_self_of_dvd 7 (by omega) with he | he <;> omega)
  revert this
  decide
