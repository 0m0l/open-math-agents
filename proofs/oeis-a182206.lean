import OMAStatements.S_oeis_a182206

open ArithmeticFunction

/-- The Fermat congruences imply that the exponent of the unit group divides `C - 1`. -/
private lemma exponent_dvd {C : ℕ} (hC : OMA.S_oeis_a182206.IsCarmichael C) :
    carmichael C ∣ C - 1 := by
  have : NeZero C := ⟨by have := hC.1; omega⟩
  rw [carmichael_eq_exponent', Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro u
  apply Units.ext
  simpa using (ZMod.natCast_eq_natCast_iff ..).2 (hC.2.2 _ (ZMod.val_coe_unit_coprime u))

theorem OMA.solution : type_of% @OMA.S_oeis_a182206.main := by
  intro C hC h37 h73
  have h72 := (carmichael_dvd h73).trans (exponent_dvd hC)
  have prime73 : Nat.Prime 73 := by decide
  have exponent73 : carmichael 73 = 72 := by
    simpa [Nat.totient_prime prime73] using carmichael_pow_of_prime_ne_two 1 prime73 (by decide)
  rw [exponent73] at h72
  obtain ⟨m, rfl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 37 73 by decide) h37 h73
  obtain ⟨k, hk⟩ := h72
  have hpos := hC.1
  have hm : m % 72 = 37 := by omega
  have hsmall : m ≠ 37 := by
    rintro rfl
    exact (by decide +kernel : ¬ (2 ^ (37 * 73 * 37 - 1) ≡ 1 [MOD 37 * 73 * 37]))
      (hC.2.2 2 (by decide))
  exact ⟨(m - 91) / 18, by omega⟩
