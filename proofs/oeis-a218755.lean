import OMAStatements.S_oeis_a218755

open Finset

/-- Adding one half to a rational with odd denominator introduces exactly one factor of two. -/
private lemma half_add_den {s : ℚ} (hs : ¬ 2 ∣ s.den) :
    ((1 / 2 : ℚ) + s).den % 4 = 2 := by
  let t := (1 / 2 : ℚ) + s
  have upper : t.den ∣ 2 * s.den := by
    simpa [t] using Rat.add_den_dvd (1 / 2 : ℚ) s
  have lower : 2 ∣ t.den * s.den := by
    have h := Rat.sub_den_dvd t s
    simpa [t] using h
  have even := (Nat.prime_two.dvd_mul.mp lower).resolve_right hs
  have h4 : ¬ 4 ∣ t.den := by
    intro h
    obtain ⟨k, hk⟩ := h.trans upper
    exact hs ⟨k, by omega⟩
  change t.den % 4 = 2
  omega

private lemma even_bernoulli_den (k : ℕ) (hk : 0 < k) :
    (bernoulli (2 * k)).den % 4 = 2 := by
  let primes := (range (2 * k + 2)).filter fun p => p.Prime ∧ p - 1 ∣ 2 * k
  let rest := ∑ p ∈ primes.erase 2, (1 : ℚ) / p
  have hodd : rest.den.Coprime 2 := by
    apply Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _)
    apply Nat.Coprime.prod_left
    intro p hp
    have hp' := (mem_filter.mp (mem_erase.mp hp).2).2.1
    simpa [hp'.ne_zero] using (Nat.coprime_primes hp' Nat.prime_two).mpr (mem_erase.mp hp).1
  have htwo : 2 ∈ primes := by
    simp [primes, Nat.prime_two]
    omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ primes, (1 : ℚ) / p at hz
  rw [← add_sum_erase _ _ htwo] at hz
  have hb : bernoulli (2 * k) = z - (1 / 2 + rest) := by
    dsimp [rest]
    push_cast at hz
    linarith
  rw [hb, Rat.intCast_sub_den]
  exact half_add_den (Nat.prime_two.coprime_iff_not_dvd.mp hodd.symm)

private lemma den_residue (n : ℕ) (h : (bernoulli n).den % 9 = 6) :
    (bernoulli n).den % 36 = 6 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | odd
  · cases k with
    | zero => norm_num [bernoulli_zero] at h
    | succ k =>
      rw [← two_mul] at h ⊢
      have := even_bernoulli_den (k + 1) (by omega)
      omega
  · by_cases hn : 1 < n
    · simp [bernoulli_eq_zero_of_odd odd hn] at h
    · interval_cases n <;> norm_num [bernoulli_zero, bernoulli_one] at h

theorem OMA.solution : type_of% @OMA.S_oeis_a218755.main := by
  intro i j hi hj
  have := den_residue i hi
  have := den_residue j hj
  omega
