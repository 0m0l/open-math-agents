import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

namespace AlmostPerfectR1H1R2H2Proof

private lemma odd_sigma_implies_isSquare {m : ℕ} (hm0 : 0 < m) (hm_odd : Odd m)
    (hsig_odd : Odd (ArithmeticFunction.sigma 1 m)) : ∃ s : ℕ, m = s ^ 2 := by
  by_contra hnsq
  push Not at hnsq
  have hcard_even : Even m.divisors.card := by
    let lo := m.divisors.filter (fun d => d < m / d)
    let hi := m.divisors.filter (fun d => m / d < d)
    have hdisj : Disjoint lo hi := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [lo, hi, Finset.mem_filter] at hd1 hd2
      omega
    have hunion : lo ∪ hi = m.divisors := by
      ext d
      simp only [lo, hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hd
        have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
        have hne : d ≠ m / d := by
          intro heq
          apply hnsq d
          calc m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
            _ = d * d := by rw [← heq]
            _ = d ^ 2 := (pow_two d).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hd, hlt⟩
        · exact Or.inr ⟨hd, hgt⟩
    have hbij : lo.card = hi.card := by
      refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
      · intro d hd
        simp only [lo, hi, Finset.mem_filter] at hd ⊢
        have hdvd : d ∣ m := (Nat.mem_divisors.mp hd.1).1
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
        have hdiv : m / (m / d) = d := Nat.div_eq_of_eq_mul_left (by omega) (by linarith)
        refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩, ?_⟩
        rw [hdiv]; exact hd.2
      · intro d1 hd1 d2 hd2 heq
        simp only [lo, Finset.mem_filter] at hd1 hd2
        have hd1' : d1 ∣ m := (Nat.mem_divisors.mp hd1.1).1
        have hd2' : d2 ∣ m := (Nat.mem_divisors.mp hd2.1).1
        have h1 : d1 * (m / d1) = m := Nat.mul_div_cancel' hd1'
        have h2 : d2 * (m / d2) = m := Nat.mul_div_cancel' hd2'
        have hpos : 0 < m / d1 := by
          have : 0 < d1 := Nat.pos_of_dvd_of_pos hd1' hm0
          omega
        rw [← heq] at h2
        exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
      · intro d hd
        simp only [lo, hi, Finset.mem_filter] at hd ⊢
        have hdvd : d ∣ m := (Nat.mem_divisors.mp hd.1).1
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
        have hq_pos : 0 < m / d := by nlinarith
        have hdiv : m / (m / d) = d := Nat.div_eq_of_eq_mul_left hq_pos (by linarith)
        refine ⟨m / d, ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩, ?_⟩, hdiv⟩
        rw [hdiv]; exact hd.2
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
    exact ⟨hi.card, rfl⟩
  have hsig_even : Even (ArithmeticFunction.sigma 1 m) := by
    rw [ArithmeticFunction.sigma_apply]
    have hmod : (∑ d ∈ m.divisors, d ^ 1) % 2 = m.divisors.card % 2 := by
      have h1 : ∀ d ∈ m.divisors, d ^ 1 % 2 = 1 := by
        intro d hd
        have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
        have hd_odd : Odd d := hm_odd.of_dvd_nat hdvd
        simpa [pow_one] using Nat.odd_iff.mp hd_odd
      have hsum_mod : (∑ d ∈ m.divisors, d ^ 1) % 2 = (∑ _d ∈ m.divisors, 1) % 2 := by
        rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [h1 d hd]
      simpa using hsum_mod
    rw [Nat.even_iff, hmod, ← Nat.even_iff]
    exact hcard_even
  exact (Nat.not_odd_iff_even.mpr hsig_even) hsig_odd

private theorem target_proof :
    ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m →
      1 + (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 m = 2 * (2 ^ a * m) →
        ∃ s : ℕ, m = s ^ 2 ∧ Odd s ∧ 1 < s ∧ ¬ s.Prime := by
  intro a m ha hm_odd hm1 heq
  have h2pow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, mul_comm]
  have hpow_ge4 : 4 ≤ 2 ^ (a + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsig_odd : Odd (ArithmeticFunction.sigma 1 m) := by
    rw [Nat.odd_iff]
    have hq_odd : (2 ^ (a + 1) - 1) % 2 = 1 := by omega
    have hmod := congrArg (· % 2) heq
    rw [Nat.add_mod, Nat.mul_mod, hq_odd, Nat.mul_mod_right] at hmod
    have := Nat.mod_lt (ArithmeticFunction.sigma 1 m) (by decide : 0 < 2)
    omega
  obtain ⟨s, rfl⟩ := odd_sigma_implies_isSquare (by omega) hm_odd hsig_odd
  have hs_odd : Odd s := by
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | h
    · exfalso
      have hev : Even ((k + k) ^ 2) := ⟨2 * k ^ 2, by ring⟩
      exact (Nat.not_odd_iff_even.mpr hev) hm_odd
    · exact h
  have hs1 : 1 < s := by
    by_contra hle
    have : s ≤ 1 := by omega
    interval_cases s <;> norm_num at hm1
  have hs_nprime : ¬ s.Prime := by
    intro hsp
    have hsig_p2 : ArithmeticFunction.sigma 1 (s ^ 2) = 1 + s + s ^ 2 := by
      rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hsp]
      simp [Finset.sum_range_succ]
    rw [hsig_p2] at heq
    have h1 : 1 ≤ 2 ^ (a + 1) := by omega
    have hZ : (1 : ℤ) + ((2 ^ (a + 1) : ℤ) - 1) * (1 + (s : ℤ) + (s : ℤ) ^ 2) =
        2 * ((2 ^ a : ℤ) * (s : ℤ) ^ 2) := by
      have := congrArg (Nat.cast (R := ℤ)) heq
      push_cast [Nat.cast_sub h1] at this
      exact this
    have h2powZ : (2 ^ (a + 1) : ℤ) = 2 * (2 ^ a : ℤ) := by push_cast [pow_succ]; ring
    have hfac : ((2 ^ (a + 1) : ℤ) - (s : ℤ)) * ((s : ℤ) + 1) = 0 := by
      nlinarith
    have hs_eq : (s : ℤ) = (2 ^ (a + 1) : ℤ) := by
      have hpos : (s : ℤ) + 1 ≠ 0 := by omega
      have h0 := (mul_eq_zero.mp hfac).resolve_right hpos
      linarith
    have hs_nat : s = 2 ^ (a + 1) := by exact_mod_cast hs_eq
    have hs_even : Even s := by rw [hs_nat, h2pow]; exact ⟨2 ^ a, by ring⟩
    exact (Nat.not_odd_iff_even.mpr hs_even) hs_odd
  exact ⟨s, rfl, hs_odd, hs1, hs_nprime⟩

end AlmostPerfectR1H1R2H2Proof

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H2 :=
  AlmostPerfectR1H1R2H2Proof.target_proof
