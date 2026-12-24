import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R3

-- Credit: @zy32tang
/- At an odd exponent the geometric sum would be a nontrivial power of
   three. It forces a cubic factor divisible by three exactly once, which
   cannot be a power of three of its size. At an even exponent the two
   neighbours of the square root reduce to consecutive powers of two and
   three. This yields the explicit upper bound 400. -/

private theorem pier_close (u v : ℕ) (eq : 2 ^ u + 1 = 3 ^ v ∨ 3 ^ v + 1 = 2 ^ u) :
    2 ^ u ≤ 9 ∧ 3 ^ v ≤ 9 := by
  by_cases hu : u ≤ 3
  · have : 2 ^ u ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hu
    omega
  have h8 : 8 ∣ 2 ^ u := pow_dvd_pow 2 (show 3 ≤ u by omega)
  obtain ⟨k, hv⟩ := Nat.even_or_odd' v
  have hm := (show 3 ^ 2 ≡ 1 [MOD 8] by decide).pow k
  rw [one_pow] at hm
  change (3 ^ 2) ^ k % 8 = 1 at hm
  have he : v = 2 * k := by
    rcases hv with h | h
    · exact h
    · rw [h, pow_succ, pow_mul] at eq
      omega
  have hs : (3 ^ k) ^ 2 = 2 ^ u + 1 := by
    rw [he, pow_mul] at eq
    rw [← pow_mul, mul_comm k, pow_mul]
    omega
  have prod : (3 ^ k + 1) * (3 ^ k - 1) = 2 ^ u := by
    rw [← sq_tsub_sq, hs, one_pow, Nat.add_sub_cancel]
  have four (a : ℕ) (ha : 2 < a) (hd : a ∣ 2 ^ u) : 4 ∣ a := by
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hj : 2 ≤ j := by
      by_contra! h
      have : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact pow_dvd_pow 2 hj
  have small : 3 ^ k ≤ 3 := by
    by_contra! h
    have hp := four (3 ^ k + 1) (by omega) ⟨_, prod.symm⟩
    have hn := four (3 ^ k - 1) (by omega) ⟨_, prod.symm.trans (mul_comm _ _)⟩
    omega
  have := Nat.pow_le_pow_left small 2
  rw [he, mul_comm 2 k, pow_mul]
  omega

private theorem pier_square (x a b : ℕ) (hx : 2 ≤ x) (eq : x^2 = 2^a * 3^b + 1) :
    x ≤ 20 := by
  have fact : (x - 1) * (x + 1) = 2^a * 3^b := by
    have h : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
    nlinarith
  by_contra! large
  -- Call the neighbor prime to three u. It is a power of two, hence divisible by four.
  have impossible (u v : ℕ) (hu : 20 ≤ u) (adj : u + 2 = v ∨ v + 2 = u)
      (h3 : ¬ 3 ∣ u) (prod : u * v = 2^a * 3^b) : False := by
    have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right b
    have du : u ∣ 2^a := cop.dvd_of_dvd_mul_right (by rw [← prod]; exact dvd_mul_right u v)
    obtain ⟨i, _, ui⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
    have hi : 2 ≤ i := by
      by_contra! h
      interval_cases i <;> norm_num at ui <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    have four : 4 ∣ u := by
      rw [ui]
      exact pow_dvd_pow 2 hi
    -- The other neighbor is twice an odd divisor of 3^b.
    obtain ⟨w, hw⟩ : 2 ∣ v := by omega
    have hw2 : ¬ 2 ∣ w := by omega
    have cop' := (Nat.prime_two.coprime_iff_not_dvd.mpr hw2).symm.pow_right a
    have dw : w ∣ 3^b := by
      apply cop'.dvd_of_dvd_mul_left
      rw [← prod]
      exact dvd_trans (by rw [hw]; exact dvd_mul_left w 2) (dvd_mul_left v u)
    obtain ⟨j, _, wj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dw
    rw [pow_succ] at ui
    have := pier_close (k + 1) j (by omega)
    omega
  by_cases h : 3 ∣ x - 1
  · exact impossible (x + 1) (x - 1) (by omega) (by omega) (by omega)
      ((Nat.mul_comm _ _).trans fact)
  · exact impossible (x - 1) (x + 1) (by omega) (by omega) h fact

private theorem pier_odd (p k a b : ℕ) (hp : p.Prime) (hk : 2 ≤ k) (odd : Odd k)
    (eq : p ^ k = 2 ^ a * 3 ^ b + 1) : False := by
  have hp₂ := hp.two_le
  have hk₀ : k ≠ 0 := by omega
  have prod : p ^ k - 1 = 2 ^ a * 3 ^ b := by omega
  have odd_factor (d : ℕ) (hd : ¬ 2 ∣ d) (fac : d ∣ p ^ k - 1) :
      ∃ j ≤ b, d = 3 ^ j := by
    rw [prod] at fac
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
    exact (Nat.dvd_prime_pow Nat.prime_three).mp (cop.dvd_of_dvd_mul_left fac)
  let S := ∑ i ∈ Finset.range k, p ^ i
  have fac : S * (p - 1) + 1 = p ^ k := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le, S] using geom_sum_mul_add (p - 1) k
  have big : 1 < S := by
    have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : 1 < k))
    exact hp.one_lt.trans_le (by simpa only [pow_one] using h)
  have parity : ¬ 2 ∣ S := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [S, Nat.cast_sum, Nat.cast_pow]
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) p with h | h
    · cases k with
      | zero => contradiction
      | succ l => rw [Finset.sum_range_succ']; simp [h]
    · simp [h, odd.natCast_zmod_two]
  obtain ⟨j, _, hj⟩ := odd_factor S parity ⟨p-1, by omega⟩
  have Smod : (S : ZMod 3) = 0 := by
    have hj₀ : j ≠ 0 := by intro h; simp [hj, h] at big
    rw [hj, Nat.cast_pow, ZMod.natCast_self, zero_pow hj₀]
  -- An odd power is one modulo three only when the base is one.
  have pmod : (p : ZMod 3) = 1 := by
    have h : (p : ZMod 3)^k = 1 := by
      rw [← Nat.cast_pow, ← fac, Nat.cast_add, Nat.cast_mul, Smod, zero_mul, zero_add,
        Nat.cast_one]
    rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 by decide) p with e | e | e
    · rw [e, zero_pow hk₀] at h
      exact (zero_ne_one h).elim
    · exact e
    · rw [e, odd.neg_pow, one_pow] at h
      exact (show (-1 : ZMod 3) ≠ 1 by decide) h |>.elim
  have kmod : 3 ∣ k := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [S, pmod] using Smod
  -- The new factor p²+p+1 is odd and is exactly three modulo nine.
  have cube : p ^ 2 + p + 1 ∣ p ^ k - 1 := by
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one p kmod)
    refine ⟨p - 1, ?_⟩
    apply Nat.sub_eq_of_eq_add
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hu, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have oddCube : ¬ 2 ∣ p ^ 2 + p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact (show ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 by decide) p
  obtain ⟨i, _, hi⟩ := odd_factor _ oddCube cube
  have large : 2 ≤ i := by
    by_contra! h
    interval_cases i <;> norm_num at hi <;> nlinarith
  have nine : 9 ∣ p ^ 2 + p + 1 := hi.symm ▸ (pow_dvd_pow 3 large)
  have rem : p % 3 = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 3).mp (by simpa using pmod)
  obtain ⟨u, hu⟩ : ∃ u, p = 3 * u + 1 := ⟨p / 3, by omega⟩
  rw [hu, show (3 * u + 1)^2 + (3 * u + 1) + 1 = 9 * (u^2 + u) + 3 by ring] at nine
  omega

theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3.H2 := by
  apply (Set.finite_Iic (400 : ℕ)).subset
  rintro n ⟨⟨p,k,hp,hk,rfl⟩,a,b,eq⟩
  change p^k ≤ 400
  rcases Nat.even_or_odd k with ⟨s,rfl⟩ | odd
  · have h : 2 ≤ p^s :=
      hp.two_le.trans (Nat.le_self_pow (by omega) _)
    rw [show s+s = s*2 by omega, pow_mul] at eq ⊢
    have := pier_square (p^s) a b h eq
    nlinarith
  · exact (pier_odd p k a b hp hk odd eq).elim
