import OMAStatements.S_mse_3767162

/-!
Use the prime-factor criterion on the denominator-cleared equation, as in the
proofs by iakovnv, nerotulip90 and JustinPP142857. Taking the denominator
product once lets the square disappear directly from the valuation parity.
-/
theorem OMA.solution : type_of% @OMA.S_mse_3767162.main := by
  rintro n ⟨a, b, h⟩
  have parity := (@Nat.eq_sq_add_sq_iff (n * (a.den * b.den) ^ 2)).1
    ⟨(a.num * b.den).natAbs, (b.num * a.den).natAbs, by
      zify
      simp only [sq_abs]
      qify
      rw [h, ← a.mul_den_eq_num, ← b.mul_den_eq_num]
      ring⟩
  obtain ⟨x, y, e⟩ := (@Nat.eq_sq_add_sq_iff n).2 fun p hp h3 => by
    obtain ⟨pp, d, hn⟩ := Nat.mem_primeFactors.1 hp
    have := Fact.mk pp
    specialize parity p (by simp [pp, dvd_mul_of_dvd_left d, hn]) h3
    rw [padicValNat.mul hn (by positivity)] at parity
    simpa [parity_simps] using parity
  exact ⟨x, y, by exact_mod_cast e⟩
