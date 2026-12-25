import OMAStatements.S_mo_37212

open OMA.S_mo_37212
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_37212.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S N hN hs h2 h3 hlarge
    have hn : N ≠ 0 := by omega
    have hb : 2 ^ 8 * 3 ^ 5 * (∏ p ∈ S.filter (fun p ↦ p.Prime ∧ 5 ≤ p), p) ^ 2 ≠ 0 := by
      exact mul_ne_zero (by decide) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1.ne_zero)))
    apply (Nat.factorization_le_iff_dvd hn hb).mp
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      by_cases hd : p ∣ N
      · rcases lt_trichotomy p 3 with hlt | rfl | hgt
        · have he : p = 2 := by have := hp.two_le; omega
          subst p
          refine h2.trans ?_
          exact (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hb).mp (dvd_mul_of_dvd_left
            (dvd_mul_right (2 ^ 8) (3 ^ 5)) _)
        · refine h3.trans ?_
          exact (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hb).mp (dvd_mul_of_dvd_left
            (dvd_mul_left (3 ^ 5) (2 ^ 8)) _)
        · have h5 : 5 ≤ p := by
            by_contra h
            have he : p = 4 := by omega
            subst p
            norm_num at hp
          refine (hlarge p (hs p hp hd) hp h5).trans ?_
          exact (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hb).mp (dvd_mul_of_dvd_right
            (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
              ⟨hs p hp hd, hp, h5⟩)) 2) _)
      · rw [padicValNat.eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
    · simpa [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro B hB
    have he : {N : ℕ | N ∣ B} = ↑B.divisors := by
      ext n
      simp [Nat.mem_divisors, show B ≠ 0 by omega]
    rw [he]
    exact ⟨B.divisors.finite_toSet, Nat.card_eq_finsetCard _⟩
  · intro S b hS hb hs
    have hb0 : b ≠ 0 := by omega
    calc
      b = ∏ p ∈ b.factorization.support, p ^ b.factorization p :=
        (Nat.factorization_prod_pow_eq_self hb0).symm
      _ = ∏ p ∈ S, p ^ b.factorization p := by
        apply Finset.prod_subset
        · intro p hp
          exact hs p (Nat.prime_of_mem_primeFactors hp) ((Nat.mem_primeFactors.mp hp).2.1)
        · intro p _ hp
          rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
      _ = ∏ p ∈ S, p ^ padicValNat p b := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [Nat.factorization_def _ (hS p hp)]
  · intro A B a b u v hu hv ha hb he p hp
    have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
    have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
    have hQ : (b : ℚ)^2 * (u : ℚ)^3 =
        (v : ℚ)^2 * ((a : ℚ)^3 + A * a * (u : ℚ)^2 + B * (u : ℚ)^3) := by
      field_simp at he
      linear_combination he
    have hZ : b^2 * (u : ℤ)^3 =
        (v : ℤ)^2 * (a^3 + A * a * (u : ℤ)^2 + B * (u : ℤ)^3) := by
      exact_mod_cast hQ
    have hcop : Nat.Coprime (a^3 + A * a * (u : ℤ)^2 + B * (u : ℤ)^3).natAbs (u^3) := by
      have hbase : Nat.Coprime (a^3 + A * a * (u : ℤ)^2 + B * (u : ℤ)^3).natAbs u := by
        rw [Nat.coprime_comm]
        apply Nat.coprime_of_dvd
        intro q hq hqu hqsum
        have hquZ : (q : ℤ) ∣ (u : ℤ) := by exact_mod_cast hqu
        have hqsumZ : (q : ℤ) ∣ a^3 + A * a * (u : ℤ)^2 + B * (u : ℤ)^3 := by
          exact Int.natCast_dvd.mpr hqsum
        have hqa3 := dvd_sub (dvd_sub hqsumZ
          (dvd_mul_of_dvd_right (dvd_pow hquZ (by decide : 3 ≠ 0)) B))
          (dvd_mul_of_dvd_right (dvd_pow hquZ (by decide : 2 ≠ 0)) (A * a))
        ring_nf at hqa3
        have hqaN : q ∣ a.natAbs ^ 3 := by
          simpa using Int.natCast_dvd.mp hqa3
        apply hq.not_dvd_one
        rw [← ha.gcd_eq_one]
        exact Nat.dvd_gcd (hq.dvd_of_dvd_pow hqaN) hqu
      exact hbase.pow_right 3
    have habs := congrArg Int.natAbs hZ
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
    have huv : u^3 ∣ v^2 := hcop.symm.dvd_of_dvd_mul_right (by
      rw [← habs]
      exact dvd_mul_left _ _)
    have hvu : v^2 ∣ u^3 := (hb.pow 2 2).symm.dvd_of_dvd_mul_left (by
      rw [habs]
      exact dvd_mul_right _ _)
    have heq := Nat.dvd_antisymm huv hvu
    have hpu : p ∣ u ↔ p ∣ v := by
      constructor
      · intro h
        exact hp.dvd_of_dvd_pow (heq ▸ dvd_pow h (by decide : 3 ≠ 0))
      · intro h
        exact hp.dvd_of_dvd_pow (heq.symm ▸ dvd_pow h (by decide : 2 ≠ 0))
    have hval := congrArg (padicValNat p) heq
    letI : Fact p.Prime := ⟨hp⟩
    rw [padicValNat.pow u 3, padicValNat.pow v 2] at hval
    refine ⟨hpu, hval, padicValNat p u / 2, ?_, ?_⟩ <;> omega
