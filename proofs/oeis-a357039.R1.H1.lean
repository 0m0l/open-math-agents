import OMAReductions.R_oeis_a357039_R1

open OMA.S_oeis_a357039

private def goldbachP : List ℕ :=
  [2, 2, 2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3,
   3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11,
   13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5,
   7, 11, 11, 3, 3, 5, 3]

private lemma ad_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ad (p * q) = p + q := by
  unfold ad
  by_cases hpq : p = q
  · subst hpq
    have hpf : (p * p).primeFactors = {p} := by
      rw [← sq, Nat.primeFactors_pow p (by decide), hp.primeFactors]
    have hfac : (p * p).factorization p = 2 := by
      rw [← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
    rw [hpf, Finset.sum_singleton, hfac, Nat.mul_div_cancel _ hp.pos]
    omega
  · have hpf : (p * q).primeFactors = {p, q} := by
      rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
      rfl
    have hfp : (p * q).factorization p = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hp.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)), add_zero]
    have hfq : (p * q).factorization q = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm),
        hq.factorization_self, zero_add]
    rw [hpf, Finset.sum_pair hpq, hfp, hfq, mul_one, mul_one,
      Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
    omega

private lemma check_goldbach :
    ∀ n : Fin 101, 2 ≤ n.val →
      let p := goldbachP.getD n.val 0
      p ≤ 2 * n.val ∧ p.Prime ∧ (2 * n.val - p).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hhi hlo
  have h := check_goldbach ⟨n, by omega⟩ hlo
  dsimp only at h
  rcases h with ⟨hle, hp, hq⟩
  refine ⟨goldbachP.getD n 0 * (2 * n - goldbachP.getD n 0), ?_⟩
  rw [ad_prime_mul hp hq]
  omega
