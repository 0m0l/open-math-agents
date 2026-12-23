import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1.H1 := by
  intro x q hx3 hxodd hq hq2 hqdvd
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have : Fact q.Prime := ⟨hq⟩
  have hq_dvd_x1 : q ∣ 1 + x := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : ((1 + x ^ q : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (1 + x ^ q) q).mpr hqdvd
    push_cast at h1 ⊢
    rw [ZMod.pow_card] at h1
    exact h1
  obtain ⟨t, ht⟩ := hq_dvd_x1
  let S : ℤ := ∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i
  have hS_mul : ((1 + x : ℕ) : ℤ) * S = ((1 + x ^ q : ℕ) : ℤ) := by
    have hgeom := geom_sum_mul (-(x : ℤ)) q
    have hneg : (-(x : ℤ)) ^ q = -((x : ℤ) ^ q) := hqodd.neg_pow (x : ℤ)
    rw [hneg] at hgeom
    push_cast
    linarith [hgeom]
  have hS_pos : 0 < S := by
    have h1x_pos : (0 : ℤ) < ((1 + x : ℕ) : ℤ) := by positivity
    have hpow_pos : (0 : ℤ) < ((1 + x ^ q : ℕ) : ℤ) := by positivity
    exact pos_of_mul_pos_right (hS_mul.symm ▸ hpow_pos) h1x_pos.le
  let M : ℕ := S.toNat
  have hM_coe : (M : ℤ) = S := Int.toNat_of_nonneg (le_of_lt hS_pos)
  have hM_mul : (1 + x) * M = 1 + x ^ q := by
    have hZ : (((1 + x) * M : ℕ) : ℤ) = ((1 + x ^ q : ℕ) : ℤ) := by
      calc
        (((1 + x) * M : ℕ) : ℤ) = ((1 + x : ℕ) : ℤ) * (M : ℤ) := by push_cast; rfl
        _ = ((1 + x : ℕ) : ℤ) * S := by rw [hM_coe]
        _ = ((1 + x ^ q : ℕ) : ℤ) := hS_mul
    exact_mod_cast hZ
  have hM_odd : ¬ 2 ∣ M := by
    intro h2M
    have h2Z : (M : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff M 2).mpr h2M
    have hZ2 : (M : ZMod 2) = (q : ZMod 2) := by
      have hcast : ((M : ℤ) : ZMod 2) = (S : ZMod 2) := by rw [hM_coe]
      rw [Int.cast_natCast] at hcast
      rw [hcast]
      dsimp only [S]
      push_cast
      obtain ⟨k, rfl⟩ := hxodd
      have hx2 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast
        have : (2 : ZMod 2) = 0 := by decide
        rw [this]
        ring
      simp only [hx2]
      have hm1 : (-1 : ZMod 2) = 1 := by decide
      simp [hm1]
    rw [h2Z] at hZ2
    have h2q : 2 ∣ q := (ZMod.natCast_eq_zero_iff q 2).mp hZ2.symm
    have : 2 = q := (Nat.dvd_prime hq).mp h2q |>.resolve_left (by decide)
    exact hq2 this.symm
  have h_binom : ∃ R : ℤ, (M : ℤ) = (q : ℤ) + (q : ℤ) ^ 2 * R := by
    have hadd : ((1 + x ^ q : ℕ) : ℤ) = 1 + (((1 + x : ℕ) : ℤ) + (-1 : ℤ)) ^ q := by
      push_cast
      ring
    rw [add_pow] at hadd
    have hsplit : ∑ k ∈ Finset.range (q + 1),
        ((1 + x : ℕ) : ℤ) ^ k * (-1 : ℤ) ^ (q - k) * (q.choose k : ℤ) =
        (∑ k ∈ Finset.range (q - 1),
          ((1 + x : ℕ) : ℤ) ^ (k + 2) * (-1 : ℤ) ^ (q - (k + 2)) * (q.choose (k + 2) : ℤ)) +
        ((1 + x : ℕ) : ℤ) * (q : ℤ) + (-1 : ℤ) := by
      have hq1 : q = (q - 1) + 1 := by omega
      rw [Finset.sum_range_succ']
      conv_lhs =>
        lhs
        rw [hq1, Finset.sum_range_succ']
        simp only [← hq1]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hneg1 : (-1 : ℤ) ^ q = -1 := hqodd.neg_one_pow
      have hneg2 : (-1 : ℤ) ^ (q - 1) = 1 := by
        obtain ⟨m, hm⟩ := hqodd
        have : q - 1 = 2 * m := by omega
        rw [this]
        exact (even_two_mul m).neg_one_pow
      rw [hneg1, hneg2]
      have hshift : ∑ k ∈ Finset.range (q - 1),
          ((1 + x : ℕ) : ℤ) ^ (k + 1 + 1) * (-1 : ℤ) ^ (q - (k + 1 + 1)) * (q.choose (k + 1 + 1) : ℤ) =
          ∑ k ∈ Finset.range (q - 1),
          ((1 + x : ℕ) : ℤ) ^ (k + 2) * (-1 : ℤ) ^ (q - (k + 2)) * (q.choose (k + 2) : ℤ) := by
        rfl
      rw [hshift, Nat.choose_one_right]
      ring
    rw [hsplit] at hadd
    have hdvd_sum : ((q : ℤ) ^ 2 * ((1 + x : ℕ) : ℤ)) ∣
        ∑ k ∈ Finset.range (q - 1),
          ((1 + x : ℕ) : ℤ) ^ (k + 2) * (-1 : ℤ) ^ (q - (k + 2)) * (q.choose (k + 2) : ℤ) := by
      apply Finset.dvd_sum
      intro k _
      rcases k with _ | k
      · obtain ⟨m, hm⟩ := hqodd
        have hch2 : q.choose 2 = q * m := by
          rw [Nat.choose_two_right]
          have hmul_eq : q * (q - 1) = (q * m) * 2 := by
            rw [hm]
            have : 2 * m + 1 - 1 = 2 * m := by omega
            rw [this]
            ring
          rw [hmul_eq, Nat.mul_div_cancel _ (by decide)]
        simp only [Nat.zero_add]
        rw [hch2]
        have htZ : ((1 + x : ℕ) : ℤ) = (q : ℤ) * (t : ℤ) := by exact_mod_cast ht
        have hpow2 : ((1 + x : ℕ) : ℤ) ^ 2 = ((1 + x : ℕ) : ℤ) * ((q : ℤ) * (t : ℤ)) := by
          rw [pow_two, htZ]
        refine ⟨(t : ℤ) * (m : ℤ) * (-1 : ℤ) ^ (q - 2), ?_⟩
        rw [hpow2]
        push_cast
        ring
      · have htZ : ((1 + x : ℕ) : ℤ) = (q : ℤ) * (t : ℤ) := by exact_mod_cast ht
        refine ⟨(q : ℤ) ^ k * (t : ℤ) ^ (k + 2) * (-1 : ℤ) ^ (q - (k + 3)) * (q.choose (k + 3) : ℤ), ?_⟩
        have hpow : ((1 + x : ℕ) : ℤ) ^ (k + 1 + 2) =
            ((1 + x : ℕ) : ℤ) * ((q : ℤ) ^ 2 * ((q : ℤ) ^ k * (t : ℤ) ^ (k + 2))) := by
          calc
            ((1 + x : ℕ) : ℤ) ^ (k + 1 + 2)
                = ((1 + x : ℕ) : ℤ) * ((1 + x : ℕ) : ℤ) ^ (k + 2) := by ring
            _ = ((1 + x : ℕ) : ℤ) * ((q : ℤ) * (t : ℤ)) ^ (k + 2) := by rw [htZ]
            _ = ((1 + x : ℕ) : ℤ) * ((q : ℤ) ^ 2 * ((q : ℤ) ^ k * (t : ℤ) ^ (k + 2))) := by ring
        rw [hpow]
        ring
    obtain ⟨R, hR⟩ := hdvd_sum
    refine ⟨R, ?_⟩
    have hmulZ : ((1 + x : ℕ) : ℤ) * (M : ℤ) = ((1 + x ^ q : ℕ) : ℤ) := by exact_mod_cast hM_mul
    rw [hR] at hadd
    have hmul2 : ((1 + x : ℕ) : ℤ) * (M : ℤ) = ((1 + x : ℕ) : ℤ) * ((q : ℤ) + (q : ℤ) ^ 2 * R) := by
      linarith [hadd, hmulZ]
    have hpos1x : ((1 + x : ℕ) : ℤ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos1x hmul2
  obtain ⟨R, hR⟩ := h_binom
  have hq_dvd_M : q ∣ M := by
    have : (q : ℤ) ∣ (M : ℤ) := ⟨1 + (q : ℤ) * R, by linarith [hR]⟩
    exact_mod_cast this
  obtain ⟨N, hN⟩ := hq_dvd_M
  have hq_ndvd_N : ¬ q ∣ N := by
    intro hqN
    have h1 : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hqN
    have hN_eq : (N : ℤ) = 1 + (q : ℤ) * R := by
      have hMN : (M : ℤ) = (q : ℤ) * (N : ℤ) := by exact_mod_cast hN
      have hq0 : (q : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hq0
      linarith [hR, hMN]
    rw [hN_eq] at h1
    have hq_dvd_1 : (q : ℤ) ∣ 1 := by
      obtain ⟨c, hc⟩ := h1
      exact ⟨c - R, by linarith⟩
    have : q ≤ 1 := by
      have : q ∣ 1 := by exact_mod_cast hq_dvd_1
      exact Nat.le_of_dvd one_pos this
    omega
  have h_gt : q * (1 + x) < 1 + x ^ q := by
    have h2q_lt : ∀ n : ℕ, 3 ≤ n → 2 * n < 3 ^ (n - 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have h3pow : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
        have hsub : k + 1 - 1 = k - 1 + 1 := by omega
        rw [hsub, pow_succ]
        omega
    have h1x_lt : 1 + x < 2 * x := by omega
    have h1 : q * (1 + x) < q * (2 * x) := Nat.mul_lt_mul_of_pos_left h1x_lt (by omega)
    have h2 : q * (2 * x) = 2 * q * x := by ring
    have h3 : 2 * q * x < 3 ^ (q - 1) * x := Nat.mul_lt_mul_of_pos_right (h2q_lt q hq3) (by omega)
    have h4 : 3 ^ (q - 1) * x ≤ x ^ (q - 1) * x :=
      Nat.mul_le_mul_right x (Nat.pow_le_pow_left hx3 (q - 1))
    have h5 : x ^ (q - 1) * x = x ^ q := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have hN_gt1 : 1 < N := by
    by_contra hN1
    have hle : N ≤ 1 := by omega
    have hmul_le : (1 + x) * (q * N) ≤ (1 + x) * (q * 1) :=
      Nat.mul_le_mul_left (1 + x) (Nat.mul_le_mul_left q hle)
    rw [← hN, hM_mul] at hmul_le
    linarith [h_gt]
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  have hpq : p ≠ q := by
    rintro rfl
    exact hq_ndvd_N hpN
  have hpM : p ∣ M := hpN.trans ⟨q, by rw [hN, mul_comm]⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hM_odd hpM
  have hp_ndvd_1x : ¬ p ∣ 1 + x := by
    intro hp1x
    have : Fact p.Prime := ⟨hp⟩
    have hx_mod : (x : ZMod p) = -1 := by
      have h0 : ((1 + x : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (1 + x) p).mpr hp1x
      push_cast at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hM_mod : (M : ZMod p) = (q : ZMod p) := by
      have hcast : ((M : ℤ) : ZMod p) = (S : ZMod p) := by rw [hM_coe]
      rw [Int.cast_natCast] at hcast
      rw [hcast]
      dsimp only [S]
      push_cast
      rw [hx_mod]
      simp
    have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpM
    rw [hM0] at hM_mod
    have hpq_dvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hM_mod.symm
    exact hpq ((Nat.dvd_prime hq).mp hpq_dvd |>.resolve_left hp.ne_one)
  have hp_dvd_pow : p ∣ 1 + x ^ q := hpM.trans ⟨1 + x, by rw [← hM_mul, mul_comm]⟩
  have hq2_dvd_pow : q ^ 2 ∣ 1 + x ^ q := by
    rw [pow_two, ← hM_mul]
    exact Nat.mul_dvd_mul ⟨t, ht⟩ ⟨N, hN⟩
  have h_ord : 2 * q ∣ p - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hxp_q : (x : ZMod p) ^ q = -1 := by
      have h0 : ((1 + x ^ q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (1 + x ^ q) p).mpr hp_dvd_pow
      push_cast at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hxp_2q : (x : ZMod p) ^ (2 * q) = 1 := by
      rw [mul_comm, pow_mul, hxp_q]
      norm_num
    have hd_dvd : orderOf (x : ZMod p) ∣ 2 * q := orderOf_dvd_of_pow_eq_one hxp_2q
    have hm1_ne1 : (-1 : ZMod p) ≠ 1 := by
      intro heq
      have h20 : (2 : ZMod p) = 0 := by
        calc
          (2 : ZMod p) = 1 - (-1 : ZMod p) := by ring
          _ = 1 - 1 := by rw [heq]
          _ = 0 := sub_self 1
      have hp2_dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2_dvd |>.resolve_left hp.ne_one)
    have hnd_q : ¬ orderOf (x : ZMod p) ∣ q := by
      intro hdq
      have h1 : (x : ZMod p) ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp hdq
      rw [hxp_q] at h1
      exact hm1_ne1 h1
    have hnd_2 : ¬ orderOf (x : ZMod p) ∣ 2 := by
      intro hd2
      have h1 : (x : ZMod p) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
      obtain ⟨m, hm⟩ := hqodd
      have hxq : (x : ZMod p) ^ q = (x : ZMod p) := by
        rw [hm, pow_add, pow_mul, h1, one_pow, one_mul, pow_one]
      rw [hxq] at hxp_q
      have h0 : ((1 + x : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [hxp_q]
        ring
      exact hp_ndvd_1x ((ZMod.natCast_eq_zero_iff (1 + x) p).mp h0)
    have hd_eq : orderOf (x : ZMod p) = 2 * q := by
      by_cases hqd : q ∣ orderOf (x : ZMod p)
      · obtain ⟨k, hk⟩ := hqd
        have hk2 : k ∣ 2 := (Nat.mul_dvd_mul_iff_left hq.pos).mp (by
          rw [← hk, mul_comm q 2]
          exact hd_dvd)
        have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk2
        have hk_ne0 : k ≠ 0 := by
          rintro rfl
          simp at hk2
        interval_cases k
        · contradiction
        · simp only [mul_one] at hk
          rw [hk] at hnd_q
          exact absurd dvd_rfl hnd_q
        · rw [hk, mul_comm]
      · have hcop : Nat.Coprime (orderOf (x : ZMod p)) q := (hq.coprime_iff_not_dvd.mpr hqd).symm
        have hd2 : orderOf (x : ZMod p) ∣ 2 := hcop.dvd_of_dvd_mul_right hd_dvd
        exact absurd hd2 hnd_2
    have hx_ne0 : (x : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne_zero] at hxp_q
      have : (1 : ZMod p) = 0 := by
        calc
          (1 : ZMod p) = -(-1 : ZMod p) := by ring
          _ = -0 := by rw [← hxp_q]
          _ = 0 := neg_zero
      exact one_ne_zero this
    rw [← hd_eq]
    exact ZMod.orderOf_dvd_card_sub_one hx_ne0
  have hcop_q2p : Nat.Coprime (q ^ 2) p := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left 2
  exact ⟨p, hp, h_ord, hcop_q2p.mul_dvd_of_dvd_of_dvd hq2_dvd_pow hp_dvd_pow⟩
