import OMAStatements.S_oeis_a340739
open OMA.S_oeis_a340739

-- k = 1 never occurs: a n = 1 would force f (x n) < x n, but 3 x n + 1 = 2 (2 t + 1),
-- so f (x n) = 2 t + 1 >= x n. Hence the set for k = 1 is empty.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340739.main) := fun h => h 1 le_rfl <| Set.finite_empty.subset fun n ⟨hn, ha⟩ => by
  obtain ⟨t, ht⟩ : ∃ t, 3 * x n + 1 = 2 * (2 * t + 1) := ⟨(3 * x n + 1) / 4, by grind [x]⟩
  have := (Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ ha)).2
  simp_all [a, f, padicValNat.eq_zero_of_not_dvd]
  omega
