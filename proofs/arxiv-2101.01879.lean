import OMAStatements.S_arxiv_2101_01879

/-!
Proof: `ζ(1 − k) / 2 = −B_k / (2k)` (`riemannZeta_neg_nat_eq_bernoulli`). By von Staudt–Clausen
(`Bernoulli.vonStaudt_clausen`), `B_k = n − ∑ 1/q` over the primes `q` with `q − 1 ∣ k`, and `p` is
not among them, so the denominator of `B_k / (2k)` divides `(∏ q) · 2k`, which `p` does not divide
(`p` is odd since `p − 1 ∤ k`, and `p ∤ k`).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01879.main := by
  intro p hp k hk4 hke hpk1 hpk
  have hp2 : p ≠ 2 := by
    rintro rfl; exact hpk1 (by simp)
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := by
    obtain ⟨m, hm⟩ := hke; exact ⟨m, by omega⟩
  obtain ⟨n, hn⟩ := Bernoulli.vonStaudt_clausen m
  set P := (Finset.range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m) with hP
  have hB : bernoulli (2 * m) = -(∑ q ∈ P, (1 : ℚ) / q) + (n : ℚ) := by
    rw [hn]; ring
  refine ⟨-bernoulli (2 * m) * (1 / (2 * (2 * m : ℕ) : ℚ)), ?_, ?_⟩
  · -- p-integrality
    intro hdvd
    have h1 : (-bernoulli (2 * m) * (1 / (2 * (2 * m : ℕ) : ℚ))).den ∣
        (bernoulli (2 * m)).den * (1 / (2 * (2 * m : ℕ) : ℚ)).den := by
      have := Rat.mul_den_dvd (-bernoulli (2 * m)) (1 / (2 * (2 * m : ℕ) : ℚ))
      simpa [Rat.neg_den] using this
    have h2 : (bernoulli (2 * m)).den ∣ ∏ q ∈ P, ((1 : ℚ) / q).den := by
      rw [hB, Rat.add_intCast_den, Rat.neg_den]
      exact Finset.Rat.den_sum_dvd_prod_den _ _
    have h3 : (1 / (2 * (2 * m : ℕ) : ℚ)).den ∣ 2 * (2 * m) := by
      have hne : ((2 * (2 * m) : ℕ) : ℤ) ≠ 0 := by
        have : 4 ≤ 2 * m := hk4
        omega
      have : (1 / (2 * (2 * m : ℕ) : ℚ)) = (((2 * (2 * m) : ℕ) : ℤ) : ℚ)⁻¹ := by
        push_cast; ring
      rw [this, Rat.inv_intCast_den, if_neg hne, Int.natAbs_natCast]
    have hpp : Prime p := hp.prime
    have hd := hdvd.trans (h1.trans (Nat.mul_dvd_mul (h2) h3))
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp _).1 h
      simp only [hP, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨-, hqp, hq1⟩ := hq
      rw [show ((1 : ℚ) / q).den = q by simp [hqp.ne_zero]] at hpq
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).1 hpq
      subst this
      exact hpk1 hq1
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
      · exact hpk h
  · -- the value
    obtain ⟨j, hj⟩ : ∃ j, 2 * m = j + 1 := ⟨2 * m - 1, by omega⟩
    have hjo : Odd j := by
      refine Nat.odd_iff.2 ?_; omega
    have hz : (1 - ((2 * m : ℕ) : ℂ)) = -(j : ℂ) := by
      rw [hj]; push_cast; ring
    rw [hz, riemannZeta_neg_nat_eq_bernoulli, hjo.neg_one_pow, ← hj]
    have hm0 : ((2 * m : ℕ) : ℂ) ≠ 0 := by
      have : 0 < 2 * m := by omega
      exact_mod_cast this.ne'
    have hcast : ((j : ℂ) + 1) = ((2 * m : ℕ) : ℂ) := by rw [hj]; push_cast; ring
    rw [hcast]
    push_cast
    field_simp
