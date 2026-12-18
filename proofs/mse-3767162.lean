import OMAStatements.S_mse_3767162

theorem OMA.solution : type_of% @OMA.S_mse_3767162.main := by
  rintro n ⟨a, b, h⟩
  have hs := (@Nat.eq_sq_add_sq_iff (n * (a.den * b.den) ^ 2)).1
    ⟨(a.num * b.den).natAbs, (b.num * a.den).natAbs, by
      zify
      simp only [sq_abs]
      qify
      rw [h, ← a.mul_den_eq_num, ← b.mul_den_eq_num]
      ring⟩
  obtain ⟨x, y, he⟩ := (@Nat.eq_sq_add_sq_iff n).2 fun q hq h3 => by
    obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hq
    have : Fact q.Prime := ⟨hp⟩
    have := hs q (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hd _, by positivity⟩) h3
    rw [padicValNat.mul hn (by positivity), padicValNat.pow] at this
    simpa [parity_simps] using this
  exact ⟨x, y, by exact_mod_cast he⟩
