import OMAReductions.R_oeis_a335653_R1

lemma a335_xor {j n : ℕ} (h : n < 2 ^ j) : 2 ^ j ^^^ n = 2 ^ j + n := by
  have e : 2 ^ j + n = 2 ^ j * 1 ||| n := by
    rw [← Nat.two_pow_add_eq_or_of_lt h 1, mul_one]
  rw [e, mul_one]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hk : j = k
  · subst hk; rw [Nat.testBit_lt_two_pow h]; simp
  · simp [hk]

lemma a335_mod (d q r n : ℕ) (h : 2 ^ 24 % d = 1) :
    (2 ^ (24 * q + r) + n) % d = (2 ^ r + n) % d := by
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h, one_pow,
    Nat.one_mod_eq_one.mpr ?_ , one_mul, Nat.mod_mod, ← Nat.add_mod]
  rintro rfl; simp at h

theorem a335_H1 : ∀ p j : ℕ, p.Prime → p ^^^ 2131099 ≠ 2 ^ j := by
  intro p j hp h
  have hp' : p = 2 ^ j ^^^ 2131099 := by
    rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  subst hp'
  rcases Nat.lt_or_ge j 22 with hj | hj
  · interval_cases j <;> simp only [Nat.reducePow, Nat.reduceXor] at hp <;> norm_num at hp
  · have hlt : 2131099 < 2 ^ j :=
      lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
    rw [a335_xor hlt] at hp
    obtain ⟨d, hd, hdl, hdvd⟩ : ∃ d, d.Prime ∧ d < 2 ^ j + 2131099 ∧ d ∣ 2 ^ j + 2131099 := by
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 24 ∧ j = 24 * q + r :=
        ⟨j / 24, j % 24, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 24).symm⟩
      have big : 2131099 < 2 ^ (24 * q + r) + 2131099 := by
        have : 0 < 2 ^ (24 * q + r) := by positivity
        omega
      have k : ∀ d, d.Prime → d ≤ 241 → 2 ^ 24 % d = 1 → (2 ^ r + 2131099) % d = 0 →
          ∃ d, d.Prime ∧ d < 2 ^ (24 * q + r) + 2131099 ∧ d ∣ 2 ^ (24 * q + r) + 2131099 :=
        fun d hd hd2 h1 h2 => ⟨d, hd, by omega, Nat.dvd_of_mod_eq_zero (by rw [a335_mod d q r _ h1, h2])⟩
      interval_cases r
      · exact k 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 241 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact k 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1
    · exact hd.one_lt.ne' h1
    · omega

theorem OMA.solution : OMA.R_oeis_a335653_R1.H1 := a335_H1
