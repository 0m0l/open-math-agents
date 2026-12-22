import OMAReductions.R_oeis_a379240_R1_H2_R1

/-! The valuation proof is reused from the parent reduction. -/

open OMA.S_oeis_a379240

private theorem summand_dvd {n p q k : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hq : q ∈ n.primeFactors) (hk : k + q.factorization p ≤ n.factorization p) :
    p ^ k ∣ n.factorization q * (n / q) := by
  have hqdiv := Nat.dvd_of_mem_primeFactors hq
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hquot : n / q ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hn hqdiv) hqprime.pos).ne'
  apply dvd_mul_of_dvd_right _ _
  apply (hp.pow_dvd_iff_le_factorization hquot).mpr
  rw [Nat.factorization_div hqdiv, Finsupp.coe_tsub, Pi.sub_apply]
  omega

private theorem derivative_low {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    p ^ (n.factorization p - 1) ∣ OMA.S_oeis_a379240.deriv n := by
  by_cases he : n.factorization p = 0
  · simp [he]
  unfold OMA.S_oeis_a379240.deriv
  refine Finset.dvd_sum fun q hq => summand_dvd hn hp hq ?_
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqbound : q.factorization p ≤ 1 := by
    rw [hqprime.factorization, Finsupp.single_apply]
    split <;> omega
  omega

private theorem derivative_high {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (he : 0 < n.factorization p) :
    p ^ n.factorization p ∣ OMA.S_oeis_a379240.deriv n ↔ p ∣ n.factorization p := by
  have hpd := (hp.dvd_iff_one_le_factorization hn.ne').mpr he
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.ne'⟩
  have hquot : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos).ne'
  have htail : p ^ n.factorization p ∣
      ∑ q ∈ n.primeFactors.erase p, n.factorization q * (n / q) := by
    refine Finset.dvd_sum fun q hq => summand_dvd hn hp (Finset.mem_erase.mp hq).2 ?_
    have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    have hqp := (Finset.mem_erase.mp hq).1
    have hqzero : q.factorization p = 0 := by
      rw [hqprime.factorization, Finsupp.single_apply, if_neg hqp]
    simp [hqzero]
  have hfac : (n / p).factorization p = n.factorization p - 1 := by
    rw [Nat.factorization_div hpd, Finsupp.coe_tsub, Pi.sub_apply, hp.factorization_self]
  unfold OMA.S_oeis_a379240.deriv
  rw [← Finset.sum_erase_add _ _ hpm, ← Nat.dvd_add_iff_right htail,
    hp.pow_dvd_iff_le_factorization (mul_ne_zero he.ne' hquot),
    Nat.factorization_mul he.ne' hquot, Finsupp.add_apply, hfac,
    hp.dvd_iff_one_le_factorization he.ne']
  omega

/-- The gcd loses one occurrence of p precisely when p fails to divide the
original exponent. -/
private theorem gcd_exponent {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (A085731 n).factorization p =
      n.factorization p - if p ∣ n.factorization p then 0 else 1 := by
  let g := A085731 n
  have hgd : g ∣ n := Nat.gcd_dvd_left _ _
  have hg : g ≠ 0 := by
    intro he
    rw [he, zero_dvd_iff] at hgd
    exact hn.ne' hgd
  have upper : g.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hg hn.ne').mpr hgd p
  have low : n.factorization p - 1 ≤ g.factorization p :=
    (hp.pow_dvd_iff_le_factorization hg).mp
      (Nat.dvd_gcd
        ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (Nat.sub_le _ _))
        (derivative_low hn hp))
  change g.factorization p = n.factorization p - if p ∣ n.factorization p then 0 else 1
  by_cases he : 0 < n.factorization p
  · have at_exponent : n.factorization p ≤ g.factorization p ↔ p ∣ n.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hg]
      constructor
      · intro h
        exact (derivative_high hn hp he).mp (h.trans (Nat.gcd_dvd_right _ _))
      · intro h
        exact Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
          ((derivative_high hn hp he).mpr h)
    by_cases hd : p ∣ n.factorization p
    · rw [if_pos hd, Nat.sub_zero]
      exact le_antisymm upper (at_exponent.mpr hd)
    · rw [if_neg hd]
      have hlt := Nat.lt_of_not_ge (mt at_exponent.mp hd)
      omega
  · omega

theorem OMA.solution : OMA.R_oeis_a379240_R1_H2_R1.H1 := by
  intro n p hn hp
  exact gcd_exponent hn hp
