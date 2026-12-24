import OMAStatements.S_oeis_a372867

theorem OMA.solution : type_of% @OMA.S_oeis_a372867.main := fun n _ h => by
  have lower := (Nat.minFac_prime (n := 2 ^ n + 1) (by simp)).two_le
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨m, by rw [pow_mul]; rfl⟩
  have upper := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3)
    (by simpa using (odd_two_mul_add_one m).nat_add_dvd_pow_add_pow 2 1 : 3 ∣ _)
  -- If the least factor is at most three and differs from three, m = 0 works.
  refine ⟨0, ?_⟩
  change 2 = _
  omega
