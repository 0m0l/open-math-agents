import OMAReductions.R_oeis_a300752_R1_H2_R2

-- Step oeis-a300752.R1.H2.R2.H1
-- Credit: @lee-pedri

theorem OMA.solution : OMA.R_oeis_a300752_R1_H2_R2.H1 := by
  intro p c s d hp odd hc hd
  have prod : 2 * p ∣ (d - c * s) * (d + c * s) := by
    rw [show (d - c * s) * (d + c * s) = (s ^ 2 + d ^ 2) - (c ^ 2 + 1) * s ^ 2 by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left hc _)
  have parity := Int.prime_two.dvd_or_dvd (dvd_trans (dvd_mul_right 2 p) prod)
  have lift (x : ℤ) (hx : p ∣ x) (he : 2 ∣ x) : 2 * p ∣ x := by
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨m, hm⟩ := (Int.prime_two.dvd_or_dvd he).resolve_left odd
    exact ⟨m, by rw [hm]; ring⟩
  rcases hp.dvd_or_dvd (dvd_trans (dvd_mul_left p 2) prod) with h | h
  · exact Or.inl (lift _ h (by omega))
  · exact Or.inr (lift _ h (by omega))
