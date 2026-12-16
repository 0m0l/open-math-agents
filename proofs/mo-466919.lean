import OMAStatements.S_mo_466919

theorem OMA.solution : type_of% @OMA.S_mo_466919.main := by
  intro p q hp hq hpq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hdiv : (p * q).divisors = {1, p, q, p * q} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hdvd, _⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
        rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨dvd_mul_right _ _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨dvd_mul_left _ _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨dvd_refl _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
  refine ⟨hdiv, ?_, ?_⟩
  · rw [hdiv]
    have hp1 : 1 ≠ p := hp.ne_one.symm
    have hq1 : 1 ≠ q := hq.ne_one.symm
    have hpq1 : 1 ≠ p * q := by
      intro h
      have := Nat.eq_one_of_mul_eq_one_left h.symm
      exact hq.ne_one this
    have hp_pq : p ≠ p * q := by
      intro h
      have h1 : p * 1 = p * q := by simpa using h
      exact hq.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos h1).symm
    have hq_pq : q ≠ p * q := by
      intro h
      have h1 : 1 * q = p * q := by simpa using h
      exact hp.ne_one (Nat.eq_of_mul_eq_mul_right hq.pos h1).symm
    simp [Finset.card_insert_of_notMem, hp1, hq1, hpq1, hpq, hp_pq, hq_pq]
  · rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
