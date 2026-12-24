import OMAReductions.R_oeis_a066919_R1_H1_R1_H2_R1

open OMA.S_oeis_a066919 (sigma)

/-- The terms after the first group into even sums. -/
private lemma odd_geom (p m : ℕ) :
    Odd (∑ i ∈ Finset.range (2*m+1), p^i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, add_assoc]
    apply ih.add_even
    rcases Nat.even_or_odd p with h|h
    · exact (h.pow_of_ne_zero (by omega)).add (h.pow_of_ne_zero (by omega))
    · exact h.pow.add_odd h.pow

theorem OMA.solution : OMA.R_oeis_a066919_R1_H1_R1_H2_R1.H2 := by
  intro n B M hn square smooth fail
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at fail
  push Not at fail
  obtain ⟨p,k,hp,pk,nd⟩ := fail
  have hk : 1 ≤ k := by
    by_contra! h
    exact nd (by simp [show k = 0 by omega])
  have pn := Nat.dvd_of_pow_dvd hk pk
  have pB := Nat.dvd_factorial hp.pos (smooth p hp pn)
  have large : M < k := by
    by_contra! h
    exact nd ((pow_dvd_pow p h).trans (pow_dvd_pow_of_dvd pB M))
  have mem := Nat.mem_primeFactors.mpr ⟨hp, pn, hn.ne'⟩
  refine ⟨p, n.factorization p, hp,
    lt_of_lt_of_le large ((hp.pow_dvd_iff_le_factorization hn.ne').mp pk), ?_, ?_⟩
  · obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq n).mp square
    rw [hr, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact odd_geom p _
  · unfold sigma
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    simp only [mul_one]
    exact Finset.dvd_prod_of_mem
      (fun a => ∑ i ∈ Finset.range (n.factorization a + 1), a^i) mem
