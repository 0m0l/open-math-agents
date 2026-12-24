import OMAStatements.S_oeis_a182088

-- Problem: A182088: Carmichael numbers of the form C = (30n-29)*(60n-59)*(90n-89)*(180n-179), where n is a natural number.
-- Upstream: formal-conjectures statements/oeis-a182088.lean:0 (declaration OMA.S_oeis_a182088.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea (Korselt, the easy direction): if c is a product of distinct primes p with p - 1
-- dividing c - 1, then b^(c-1) == 1 mod each p by Fermat, hence mod c. With n = m + 1 the
-- factors are 30m+1, 60m+1, 90m+1, 180m+1 and their product is 180m*K + 1 with
-- K = 6(30m)^3 + 12(30m)^2 + 235m + 2. For the converse, n = 2 gives
-- C = 31146661 = 7 * 13 * 31 * 61 * 181, a Carmichael number, while 90*2 - 89 = 91 = 7 * 13.

open OMA.S_oeis_a182088 in
theorem OMA.solution : type_of% @OMA.S_oeis_a182088.main := by
  -- @agchua's argument (merged version by @colorcatalyst):
  -- Korselt for each prime factor, combined by CRT.
  have kor : ∀ c p : ℕ, p.Prime → p ∣ c → (p - 1) ∣ (c - 1) →
      ∀ b : ℕ, Nat.Coprime b c → b ^ (c - 1) ≡ 1 [MOD p] := by
    intro c p hp hpc ⟨t, ht⟩ b hb
    rw [ht, pow_mul]
    simpa [Nat.totient_prime hp] using (Nat.ModEq.pow_totient (hb.coprime_dvd_right hpc)).pow t
  have comb : ∀ {x a q : ℕ}, x ≡ 1 [MOD a] → x ≡ 1 [MOD q] → Nat.Coprime a q →
      x ≡ 1 [MOD a * q] := fun h1 h2 h3 => (Nat.modEq_and_modEq_iff_modEq_mul h3).mp ⟨h1, h2⟩
  refine ⟨fun n hn h => ?_, 2, by norm_num, ?_, fun ⟨_, _, h, _⟩ => by norm_num at h⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold C AllPrime at *
    rw [show 30 * (m + 1) - 29 = 30 * m + 1 by omega, show 60 * (m + 1) - 59 = 60 * m + 1 by omega,
      show 90 * (m + 1) - 89 = 90 * m + 1 by omega, show 180 * (m + 1) - 179 = 180 * m + 1 by omega] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := h1.one_lt
    have hsub : (30 * m + 1) * (60 * m + 1) * (90 * m + 1) * (180 * m + 1) - 1 =
        180 * m * (6 * (30 * m) ^ 3 + 12 * (30 * m) ^ 2 + 235 * m + 2) :=
      Nat.sub_eq_of_eq_add (by ring)
    have c := fun {p q} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) =>
      (Nat.coprime_primes hp hq).2 h
    refine ⟨h4.one_lt.trans_le (Nat.le_mul_of_pos_left _ (by positivity)),
      Nat.not_prime_mul (by simp [mul_eq_one]; omega) (by omega), fun b hb => ?_⟩
    have k := fun p (hp : Nat.Prime (p * m + 1)) (hd : p ∣ 180) hc => kor _ _ hp hc (by
      rw [hsub, Nat.add_sub_cancel]; exact (mul_dvd_mul_right hd m).mul_right _) b hb
    exact comb (comb (comb
      (k 30 h1 (by norm_num) ⟨(60 * m + 1) * (90 * m + 1) * (180 * m + 1), by ring⟩)
      (k 60 h2 (by norm_num) ⟨(30 * m + 1) * (90 * m + 1) * (180 * m + 1), by ring⟩)
      (c h1 h2 (by omega)))
      (k 90 h3 (by norm_num) ⟨(30 * m + 1) * (60 * m + 1) * (180 * m + 1), by ring⟩)
      (Nat.Coprime.mul_left (c h1 h3 (by omega)) (c h2 h3 (by omega))))
      (k 180 h4 (by norm_num) (dvd_mul_left _ _))
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (c h1 h4 (by omega)) (c h2 h4 (by omega)))
        (c h3 h4 (by omega)))
  · rw [show C 2 = 7 * 13 * 31 * 61 * 181 by rfl]
    refine ⟨by norm_num, by norm_num, fun b hb => ?_⟩
    have k := fun p hp hd hd' => kor _ p hp hd hd' b hb
    exact comb (comb (comb (comb (k 7 (by norm_num) (by norm_num) (by norm_num))
      (k 13 (by norm_num) (by norm_num) (by norm_num)) (by decide))
      (k 31 (by norm_num) (by norm_num) (by norm_num)) (by decide))
      (k 61 (by norm_num) (by norm_num) (by norm_num)) (by decide))
      (k 181 (by norm_num) (by norm_num) (by norm_num)) (by decide)
