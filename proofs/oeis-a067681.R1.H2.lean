import OMAReductions.R_oeis_a067681_R1

theorem OMA.solution : OMA.R_oeis_a067681_R1.H2 := by
  refine ⟨3000, fun k hk => ?_⟩
  have hp : k + 2 ≤ Nat.nth Nat.Prime k := Nat.add_two_le_nth_prime k
  have key := Nat.primeCounting'_add_le (a := 210) (k := 211) (by norm_num) (by norm_num)
    (Nat.nth Nat.Prime k - 211)
  rw [Nat.add_sub_cancel' (by omega), Nat.primeCounting'_nth_eq] at key
  have hπ : Nat.primeCounting' 211 ≤ 211 := Nat.count_le _
  have ht : Nat.totient 210 = 48 := by decide
  rw [ht] at key
  omega
