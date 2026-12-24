import OMAStatements.S_oeis_a006972

open OMA.S_oeis_a006972 in
theorem OMA.solution : type_of% @OMA.S_oeis_a006972.main := by
  intro p q r a b c d hp hq hr _ _ _ hpq hpr hqr ha hb hc _ hdiv
  have := hp.two_le
  have := hq.two_le
  have := hr.two_le
  have hpq' : 1 < p * q := by nlinarith
  refine ⟨?_, by nlinarith, Nat.not_prime_mul hpq'.ne' hr.one_lt.ne', fun s hs hsd => ?_⟩
  · simp [Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left, Nat.coprime_primes,
      hp.squarefree, hq.squarefree, hr.squarefree, *]
  · simp [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq, hp, hq, hr, hs] at hsd
    rcases hsd with (rfl | rfl) | rfl <;> simp only [ha, hb, hc] <;>
      refine dvd_trans (mul_dvd_mul_right ?_ d) hdiv <;>
      solve_by_elim only [dvd_mul_left, dvd_mul_right, dvd_mul_of_dvd_left]