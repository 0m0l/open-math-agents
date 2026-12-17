import OMAStatements.S_oeis_a350036

open OMA.S_oeis_a350036

theorem OMA.solution : type_of% @OMA.S_oeis_a350036.main := by
  rintro k ⟨⟨c, hc⟩, hq⟩ p hp hpd
  have hqc : (81 ^ k + 1) / 82 = c := by rw [hc]; omega
  rw [hqc] at hq hpd
  have hpc : p = c := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpd
  subst hpc
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hc; omega
    · exact h
  have hc3 : 3 ≤ p := by
    have h2 := hq.two_le
    rcases Nat.lt_or_ge p 3 with h | h
    · exfalso
      have hp2 : p = 2 := by omega
      subst hp2
      have h81 : 81 ∣ 81 ^ k := dvd_pow_self 81 (by omega)
      have : 81 ^ k = 163 := by omega
      rw [this] at h81
      omega
    · exact h
  haveI := Fact.mk hq
  have hneg : (3 : ZMod p) ^ (4 * k) = -1 := by
    have h0 : ((81 ^ k + 1 : ℕ) : ZMod p) = 0 := by
      rw [hc]; push_cast; simp
    push_cast at h0
    rw [pow_mul]
    norm_num
    linear_combination h0
  have h1 : (-1 : ZMod p) ≠ 1 := by
    haveI : Fact (2 < p) := ⟨by omega⟩
    exact ZMod.neg_one_ne_one
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hneg
    simp at hneg
  have hd8 : orderOf (3 : ZMod p) ∣ 8 * k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 8 * k = 4 * k * 2 by ring, pow_mul, hneg]
    norm_num
  have hd4 : ¬ orderOf (3 : ZMod p) ∣ 4 * k := by
    intro h
    apply h1
    rw [← hneg]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  obtain ⟨t, ht⟩ := hd8
  have htodd : ¬ 2 ∣ t := by
    rintro ⟨s, rfl⟩
    apply hd4
    exact ⟨s, by ring_nf at ht ⊢; linarith⟩
  have hcop : Nat.Coprime t 8 := by
    have h2 : Nat.Coprime t 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact htodd
    have : Nat.Coprime t (2 ^ 3) := Nat.Coprime.pow_right 3 h2
    simpa using this
  have htk : t ∣ k := by
    apply Nat.Coprime.dvd_of_dvd_mul_left hcop
    exact ⟨orderOf (3 : ZMod p), by rw [ht]; ring⟩
  obtain ⟨e, he⟩ := htk
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at htodd
    · exact h
  have hde : orderOf (3 : ZMod p) = 8 * e := by
    apply Nat.eq_of_mul_eq_mul_right ht0
    rw [← ht, he]; ring
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at he; omega
    · exact h
  have ht1 : t = 1 := by
    by_contra htne
    have ht3 : 3 ≤ t := by omega
    have hx : (3 : ZMod p) ^ (4 * e) = -1 := by
      have hsq : (3 : ZMod p) ^ (4 * e) * (3 : ZMod p) ^ (4 * e) = 1 := by
        rw [← pow_add, show 4 * e + 4 * e = 8 * e by ring, ← hde]
        exact pow_orderOf_eq_one _
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · exfalso
        have := orderOf_dvd_of_pow_eq_one h
        rw [hde] at this
        have := Nat.le_of_dvd (by omega) this
        omega
      · exact h
    have hdiv : p ∣ 81 ^ e + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [show (81 : ZMod p) = 3 ^ 4 by norm_num, ← pow_mul, hx]
      ring
    have hle : p ≤ 81 ^ e + 1 := Nat.le_of_dvd (by positivity) hdiv
    have hy : 81 ≤ 81 ^ e := by
      calc 81 = 81 ^ 1 := by norm_num
        _ ≤ 81 ^ e := Nat.pow_le_pow_right (by norm_num) he1
    have hbig : (81 ^ e) ^ 3 ≤ 81 ^ k := by
      rw [← pow_mul, he]
      apply Nat.pow_le_pow_right (by norm_num)
      nlinarith
    generalize 81 ^ e = y at hy hbig hle
    generalize 81 ^ k = z at hc hbig
    have hcube : 6561 * y ≤ y ^ 3 := by
      calc 6561 * y = 81 * 81 * y := by norm_num
        _ ≤ y * y * y := Nat.mul_le_mul_right y (Nat.mul_le_mul hy hy)
        _ = y ^ 3 := by ring
    linarith
  subst ht1
  have hdk : orderOf (3 : ZMod p) = 8 * k := by rw [hde, he]; ring
  have hdvd : 8 * k ∣ p - 1 := by
    rw [← hdk]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h3ne)
  obtain ⟨m, hm⟩ := hdvd
  have hpm : p = 8 * k * m + 1 := by omega
  rw [hpm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)
