import OMAStatements.S_oeis_a087556

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087556.main) := fun h => by
  obtain ⟨a, b, ha, hb, hs, hp⟩ := h 4477 (by norm_num) (by norm_num)
  obtain rfl : a = 4477 - b := by omega
  unfold OMA.S_oeis_a087556.concat at hp
  rw [Nat.ofDigits_digits_append_digits] at hp
  have h1 := (Nat.digits_length_le_iff (b := 10) (k := 4) (by norm_num) b).2 (by omega)
  have h0 := (Nat.lt_digits_length_iff (b := 10) (k := 0) (by norm_num) b).2 (by omega)
  generalize hL : (Nat.digits 10 b).length = L at *
  interval_cases L
  · have := (Nat.digits_length_le_iff (b := 10) (k := 1) (by norm_num) b).1 hL.le
    interval_cases b <;> norm_num at hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by omega) (by norm_num) (by omega) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 37) (by omega) (by norm_num) (by omega) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by omega) (by norm_num) (by omega) hp
