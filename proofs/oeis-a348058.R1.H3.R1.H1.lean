import OMAReductions.R_oeis_a348058_R1_H3_R1

/-! Use the odd prime m+2 or the semiprime p*q as the odd part of an even
witness for the step in @kimu3-slime's reduction of OEIS A348058. -/

theorem OMA.solution : OMA.R_oeis_a348058_R1_H3_R1.H1 := by
  intro m hm family
  rcases family with hp | ⟨p, q, hp, hq, hp2, hpq, he⟩
  · refine ⟨m+2, by omega, by omega, ?_⟩
    rw [hp.primeFactors, Finset.sum_singleton, Nat.div_self hp.pos]
    simp [Nat.add_comm]
  · have hp0 := hp.pos
    have hq0 := hq.pos
    have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
    refine ⟨p*q, by simp [Nat.mul_mod, hpo, hqo], by omega, ?_⟩
    have hsum : (∑ r ∈ (p*q).primeFactors, (p*q)/r) = p+q := by
      rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
        Finset.singleton_union, Finset.sum_insert (by simpa using ne_of_lt hpq),
        Finset.sum_singleton, Nat.mul_div_cancel_left _ hp0, Nat.mul_div_cancel _ hq0]
      exact Nat.add_comm _ _
    rw [hsum, Nat.add_comm, he]
