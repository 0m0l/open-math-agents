import OMAReductions.R_oeis_a251865_R1

theorem OMA.solution : OMA.R_oeis_a251865_R1.H1 := by
  intro p m j hp hp2 hm hj
  have : Fact p.Prime := ⟨hp⟩
  have pp := hp.two_le
  have hpos : 0 < p - 1 := by omega
  have hbig : 0 < p * (p-1) := Nat.mul_pos hp.pos hpos
  have hf := pow_orderOf_eq_one (m : ZMod (p^2))
  rw [hm] at hf
  let f := ZMod.castHom (show p ∣ p ^ 2 by simp) (ZMod p)
  have hn : (m : ZMod p) ≠ 0 := by
    intro hz
    have eq := congrArg f hf
    simp only [map_pow, map_natCast, map_one] at eq
    rw [hz, zero_pow hbig.ne'] at eq
    exact zero_ne_one eq
  have hd : (p : ℤ) ∣ (m : ℤ)^(p-1)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one hn)
  obtain ⟨a, ha⟩ := hd
  have eq (q : ℕ) : (m : ZMod q)^(p-1) = 1 + (p : ZMod q) * (a : ZMod q) := by
    have hz : (m : ℤ)^(p-1) = 1 + (p : ℤ)*a := by linarith
    simpa using congrArg (fun z : ℤ => (z : ZMod q)) hz
  have hnd : ¬ (p : ℤ) ∣ a := by
    rintro ⟨b, hb⟩
    have he : (m : ZMod (p ^ 2)) ^ (p-1) = 1 := by
      rw [eq, hb]
      push_cast
      calc
        _ = 1 + ((p ^ 2 : ℕ) : ZMod (p^2)) * (b : ZMod (p^2)) := by push_cast; ring
        _ = 1 := by simp
    have hh := orderOf_dvd_of_pow_eq_one he
    rw [hm] at hh
    have le := Nat.le_of_dvd hpos hh
    exact (by nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)] : ¬ p*(p-1) ≤ p-1) le
  obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
  have hpow : orderOf ((m : ZMod (p ^ (n + 1)))^(p-1)) = p ^ n := by
    rw [eq]
    exact ZMod.orderOf_one_add_mul_prime hp hp2 a hnd n
  let g := ZMod.castHom (pow_dvd_pow p (show 2 ≤ n + 1 by omega)) (ZMod (p^2))
  have hsmall : p-1 ∣ orderOf (m : ZMod (p ^ (n + 1))) := by
    apply dvd_trans (dvd_mul_left (p-1) p)
    rw [← hm]
    have he : g (m : ZMod (p ^ (n+1))) = (m : ZMod (p^2)) := map_natCast g m
    rw [← he]
    exact orderOf_map_dvd g.toMonoidHom (m : ZMod (p ^ (n+1)))
  have hlarge : p^n ∣ orderOf (m : ZMod (p ^ (n+1))) := by
    rw [← hpow]
    exact orderOf_pow_dvd _
  have cop : p.Coprime (p-1) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hpos (by omega))
  rw [← ArithmeticFunction.carmichael_eq_exponent' _, ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hp hp2,
    Nat.totient_prime_pow_succ hp]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, ← hpow]
    exact pow_orderOf_eq_one _
  · exact (cop.pow_left n).mul_dvd_of_dvd_of_dvd hlarge hsmall
