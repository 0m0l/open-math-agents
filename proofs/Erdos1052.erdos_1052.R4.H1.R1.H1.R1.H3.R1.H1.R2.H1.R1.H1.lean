import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1
-- Credit: @NathanNT
-- H1 := ∀ a : ℕ, Odd a →     (2 * a).primeFactors.card ≤ 2 +       ((2 ^ a + 1).primeFactors.filter fun p =>         ∃ q : ℕ, q.Prime ∧ 3 < q ∧ orderOf (2 : ZMod p) = 2 * q).card

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1.H1 := by
  classical
  intro a ha
  let T := (2 ^ a + 1).primeFactors.filter fun p =>
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ orderOf (2 : ZMod p) = 2 * q
  let Q := (2 * a).primeFactors \ {2, 3}
  have bound : Q.card ≤ T.card := by
    refine Finset.card_le_card_of_surjOn (fun p : ℕ => orderOf (2 : ZMod p) / 2) ?_
    intro q hq
    obtain ⟨hq0, hex⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨prime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hex
    have big : 3 < q := by have := prime.two_le; omega
    have hqa := (prime.dvd_mul.mp hdiv).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    have ho := prime.odd_of_ne_two (by omega)
    -- Modulo three the alternating quotient reduces to q, so no factor is three.
    obtain ⟨m, hm⟩ : 3 ∣ 2 ^ q + 1 := by
      simpa using ho.nat_add_dvd_pow_add_pow 2 1
    have hml : 1 < m := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) big.le
      norm_num at h
      omega
    have hn3 : ¬ 3 ∣ m := by
      intro hd
      have hs : (∑ i ∈ Finset.range q, (-2 : ℤ) ^ i) = m := by
        have hcast : (2 : ℤ) ^ q + 1 = 3 * m := by exact_mod_cast hm
        apply mul_right_cancel₀ (by decide : (-2 : ℤ) - 1 ≠ 0)
        rw [geom_sum_mul, ho.neg_pow]
        linear_combination -hcast
      have hs' := congrArg (Int.cast : ℤ → ZMod 3) hs
      push_cast at hs'
      have hzero : (q : ZMod 3) = 0 := by
        simpa [show (-2 : ZMod 3) = 1 by decide, (ZMod.natCast_eq_zero_iff m 3).mpr hd] using hs'
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
        ((ZMod.natCast_eq_zero_iff q 3).mp hzero)
      omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hpd : p ∣ 2 ^ q + 1 := hm.symm ▸ dvd_mul_of_dvd_right hpm 3
    have hp3 : p ≠ 3 := by rintro rfl; exact hn3 hpm
    have hp2 : p ≠ 2 := by
      rintro rfl
      have := (Nat.dvd_add_right (dvd_pow_self 2 prime.ne_zero)).mp hpd
      omega
    have hpb : 3 < p := by have := hp.two_le; omega
    have hne (r : ℕ) (hr : 0 < r) (hrp : r ≤ 3) : (r : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd hr ((ZMod.natCast_eq_zero_iff r p).mp h)
      omega
    have hpow : (2 : ZMod p) ^ q = -1 := by
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
      push_cast at h
      exact eq_neg_of_add_eq_zero_left h
    have hord : orderOf (2 : ZMod p) = 2 * q := by
      refine orderOf_eq_of_pow_and_pow_div_prime (by omega) ?_ ?_
      · rw [mul_comm, pow_mul, hpow]; norm_num
      intro r hr hdr
      rcases hr.dvd_mul.mp hdr with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
        rw [Nat.mul_div_cancel_left _ (by decide), hpow]
        intro he
        apply hne 2 (by decide) (by decide)
        push_cast
        linear_combination -he
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr prime).mp h
        rw [Nat.mul_div_cancel _ hr.pos]
        intro he
        apply hne 3 (by decide) (by decide)
        push_cast
        linear_combination he
    have hpA : p ∣ 2 ^ a + 1 := by
      obtain ⟨k, rfl⟩ := hqa
      rw [pow_mul]
      exact hpd.trans (by simpa using (Nat.odd_mul.mp ha).2.nat_add_dvd_pow_add_pow (2 ^ q) 1)
    have hmem : p ∈ T := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpA, Nat.succ_ne_zero _⟩, q, prime, big, hord⟩
    refine ⟨p, hmem, ?_⟩
    simp [hord]
  have h : (2 * a).primeFactors.card ≤ Q.card + ({2, 3} : Finset ℕ).card :=
    Finset.card_le_card_sdiff_add_card
  have two : ({2, 3} : Finset ℕ).card = 2 := by decide
  change (2 * a).primeFactors.card ≤ 2 + T.card
  omega
