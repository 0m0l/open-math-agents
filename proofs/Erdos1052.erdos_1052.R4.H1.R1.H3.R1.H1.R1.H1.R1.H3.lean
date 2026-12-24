import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R4.H1.R1.H3.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R4.H1.R1.H3.R1.H1.R1.H1.R1
-- Credit: @NathanNT
-- H3 := ∀ n x : ℕ,     let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p     1 < Nat.gcd s (1 + x ^ 2) →       ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ s ∧ p ∣ 1 + x ^ 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro n x s h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h.ne'
  have hs : p ∣ s := hd.trans (Nat.gcd_dvd_left _ _)
  have hx : p ∣ 1 + x ^ 2 := hd.trans (Nat.gcd_dvd_right _ _)
  refine ⟨p, hp, ?_, hs, hx⟩
  have hp2 : p ≠ 2 := by
    unfold s at hs
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hs
    obtain ⟨hq0, hq2, _⟩ := Finset.mem_filter.mp hq
    have e := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq0)).mp hpq
    exact e.symm ▸ hq2
  have : Fact p.Prime := ⟨hp⟩
  have hsq : (x : ZMod p) ^ 2 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hx
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega
