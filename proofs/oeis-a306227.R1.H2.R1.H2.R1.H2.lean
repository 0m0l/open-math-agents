import OMAReductions.R_oeis_a306227_R1_H2_R1_H2_R1

theorem OMA_a306227_aux_key (r a b : ℕ) (hba : b ≤ a) (h : 4*r+1 = a^2+b^2) (hns : ¬ IsSquare (4*r+1)) :
    ∃ y z : ℕ, y < z ∧ r = y*(y+1)/2 + z*(z+1)/2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
  rcases Nat.even_or_odd d with ⟨e, rfl⟩ | ⟨m, rfl⟩
  · exfalso
    have key : (b + (e+e))^2 + b^2 = 2*(b*b+2*b*e+2*e*e) := by ring
    rw [key] at h
    generalize b*b+2*b*e+2*e*e = X at h
    omega
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · exfalso
      subst hb
      exact hns ⟨2*m+1, by rw [h]; ring⟩
    refine ⟨m, b+m, by omega, ?_⟩
    obtain ⟨t1, ht1⟩ := Nat.even_mul_succ_self m
    obtain ⟨t2, ht2⟩ := Nat.even_mul_succ_self (b+m)
    have key : (b + (2*m+1))^2 + b^2 = 2*((m*(m+1)) + (b+m)*(b+m+1)) + 1 := by ring
    rw [key, ht1, ht2] at h
    rw [ht1, ht2]
    omega

theorem OMA.solution : OMA.R_oeis_a306227_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a306227_R1_H2_R1_H2_R1.H2
  intro r hr
  obtain ⟨hns, hp⟩ := hr
  have hsq : ∃ x y : ℕ, 4*r+1 = x^2+y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hq3
    have hqp : q.Prime := by
      first
        | exact hq
        | exact Nat.prime_of_mem_primeFactors hq
    have hh := hp q hqp hq3
    rwa [Nat.factorization_def _ hqp] at hh
  obtain ⟨x, y, hxy⟩ := hsq
  rcases le_total y x with h | h
  · exact OMA_a306227_aux_key r x y h hxy hns
  · exact OMA_a306227_aux_key r y x h (by rw [hxy]; ring) hns
