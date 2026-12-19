import OMAReductions.R_oeis_a174341_R1_H2_R1

-- Step oeis-a174341.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a174341.R1.H2.R1
-- Credit: @sonyafarmer54-art
-- H1 := ∀ n p : ℕ, 0 < n → Even n → p.Prime → p ∣ (bernoulli' n).den → (p - 1) ∣ n

/-- The denominator of a finite sum of unit fractions divides the product of the
denominators. -/
theorem OMA.a174341_sum_den (S : Finset ℕ) :
    (∑ q ∈ S, (1 : ℚ) / q).den ∣ ∏ q ∈ S, q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul ?_ ih)
    have h := Rat.den_dvd 1 (a : ℤ)
    rw [Rat.divInt_eq_div] at h
    simp only [Int.cast_one, Int.cast_natCast] at h
    exact_mod_cast h

/-- By von Staudt–Clausen, `bernoulli (2k)` is an integer minus the sum of `1 / q` over the
primes `q` with `(q - 1) ∣ 2k`, so every prime in its denominator is one of those `q`. -/
theorem OMA.solution : OMA.R_oeis_a174341_R1_H2_R1.H1 := by
  intro n p hn he hp hdvd
  obtain ⟨k, hk⟩ := he
  have hn2 : n = 2 * k := by omega
  subst hn2
  rw [← bernoulli_eq_bernoulli'_of_ne_one (n := 2 * k) (by omega)] at hdvd
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
  have hB := eq_sub_of_add_eq hm.symm
  rw [hB] at hdvd
  have hpd := hdvd.trans ((Rat.sub_den_dvd _ _).trans
    (Nat.mul_dvd_mul (dvd_refl _) (OMA.a174341_sum_den _)))
  have hm1 : ((m : ℚ)).den = 1 := by simp
  rw [hm1, one_mul] at hpd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).1 hpd
  obtain ⟨-, hqp, hqd⟩ := Finset.mem_filter.1 hq
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).1 hpq
  rw [hpq']
  exact hqd
