import OMAStatements.S_oeis_a182381

open ArithmeticFunction

-- Adapted from the proof of A182381 (#13191). Use the full simultaneous
-- residue recorded by Charles R. Greathouse IV on OEIS in 2012.
theorem OMA.solution : type_of% @OMA.S_oeis_a182381.main := by
  rintro C ⟨hc, _, h⟩ a b
  let : NeZero C := ⟨by omega⟩
  have f {p : ℕ} (d : p ∣ C) (q : p.Prime) (r : p ≠ 2) : p-1 ∣ C-1 := by
    have t := carmichael_pow_of_prime_ne_two 1 q r
    simp [Nat.totient_prime q] at t
    rw [← t]
    refine (carmichael_dvd d).trans ?_
    rw [carmichael_eq_exponent']
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u => Units.ext ?_
    simpa using (ZMod.natCast_eq_natCast_iff _ _ C).2 (h _ (ZMod.val_coe_unit_coprime u))
  have := f a (by decide) (by decide)
  have := f b (by decide) (by decide)
  have : C % 55216 = 2465 := by omega
  exact ⟨C/952, by omega⟩
