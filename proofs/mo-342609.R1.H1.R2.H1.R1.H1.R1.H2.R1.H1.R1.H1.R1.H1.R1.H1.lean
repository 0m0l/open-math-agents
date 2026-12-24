import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @GusEllerm

theorem OMA.solution :
    OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u hodd hsq _ h3 _ _ _ _ _ _ _ hj h27 _ _
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have h3mem : 3 ∈ u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hu0⟩
  have hge1 : 1 ≤ u.factorization 3 :=
    Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hu0 |>.mp h3
  have heven : Even (u.factorization 3) := by
    rcases hsq with ⟨r, rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hu0 (by simp)
    rw [Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
    exact ⟨r.factorization 3, rfl⟩
  have hlt3 : u.factorization 3 < 3 := by
    by_contra hge3
    push Not at hge3
    have hpow : 3 ^ 3 ∣ u :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hu0).mpr hge3
    exact h27 hpow
  have hf3 : u.factorization 3 = 2 := by
    rcases heven with ⟨k, hk⟩
    omega
  exact False.elim (hj 3 h3mem (Or.inl ⟨by decide, by rw [hf3]⟩))
