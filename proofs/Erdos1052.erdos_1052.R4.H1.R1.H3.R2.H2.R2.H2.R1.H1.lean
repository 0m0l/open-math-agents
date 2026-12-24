import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1.H1 := by
  intro n q d hn0 hq1 hd0
  let S := n.primeFactors.filter (fun p => orderOf (q : ZMod p) = d)
  let g := Nat.gcd n (q ^ d - 1)
  have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
  have hqd_gt1 : 1 < q ^ d := Nat.one_lt_pow hd0.ne' hq1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hn0
  have hp_props : ∀ p ∈ S, p ∣ g ∧ d + 1 ≤ p := by
    intro p hp
    obtain ⟨hp_mem, hord⟩ := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp_prime⟩
    have hpow1 : (q : ZMod p) ^ d = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (q : ZMod p)
    have hp_qd : p ∣ q ^ d - 1 := by
      refine (ZMod.natCast_eq_zero_iff (q ^ d - 1) p).mp ?_
      rw [Nat.cast_sub hqd1, Nat.cast_pow, Nat.cast_one, hpow1, sub_self]
    have hp_g : p ∣ g := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp_mem) hp_qd
    have hq0 : (q : ZMod p) ≠ 0 := fun hz => by
      rw [hz, zero_pow hd0.ne'] at hpow1
      exact zero_ne_one hpow1
    have hd_dvd : d ∣ p - 1 :=
      hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hq0)
    have hle : d ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_prime.one_lt) hd_dvd
    have hp_one : 1 ≤ p := hp_prime.one_lt.le
    exact ⟨hp_g, by omega⟩
  have hprod_dvd : ∏ p ∈ S, p ∣ g := by
    have hsub : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ g) → ∏ p ∈ T, p ∣ g := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        obtain ⟨ha_p, ha_g⟩ := hT a (Finset.mem_insert_self a T)
        have hT' : ∀ p ∈ T, p.Prime ∧ p ∣ g := fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha_p (hT' p hp).1).mpr fun heq => ha (heq ▸ hp)
        exact hcop.mul_dvd_of_dvd_of_dvd ha_g (ih hT')
    exact hsub S fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (hp_props p hp).1⟩
  calc (d + 1) ^ S.card
      = ∏ _p ∈ S, (d + 1) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (hp_props p hp).2
    _ ≤ g := Nat.le_of_dvd hg_pos hprod_dvd
