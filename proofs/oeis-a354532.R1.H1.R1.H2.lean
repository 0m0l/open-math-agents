import OMAReductions.R_oeis_a354532_R1_H1_R1

-- Step oeis-a354532.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a354532.R1.H1.R1
-- Credit: @markgoho

namespace OMAaux

theorem pow_period (a n P b : ℕ) (h : a ^ P ≡ 1 [MOD n]) : a ^ b % n = a ^ (b % P) % n := by
  have h2 : (a ^ P) ^ (b / P) * a ^ (b % P) ≡ 1 ^ (b / P) * a ^ (b % P) [MOD n] :=
    (h.pow _).mul_right _
  rw [one_pow, one_mul] at h2
  conv_lhs => rw [← Nat.div_add_mod b P, pow_add, pow_mul]
  exact h2

theorem p1 : 7 ^ 256 ≡ 1 [MOD 2048] := by norm_num [Nat.ModEq]

theorem p2 : 7 ^ 256 ≡ 1 [MOD 257] := by norm_num [Nat.ModEq]

theorem p3 : 2 ^ 16 ≡ 1 [MOD 257] := by norm_num [Nat.ModEq]

theorem p4 : 2 ^ 6 ≡ 1 [MOD 9] := by norm_num [Nat.ModEq]

theorem p5 : 7 ^ 1 ≡ 1 [MOD 3] := by norm_num [Nat.ModEq]

theorem hall : ∀ r : ℕ, r < 256 → 3 * (7 ^ r % 2048) % 2048 = 5 → r = 131 := by decide +kernel

theorem hall2 : ∀ r : ℕ, r < 16 → (2 ^ r % 257 + 5) % 257 ≠ 256 := by decide +kernel

theorem v131 : 7 ^ 131 % 257 = 171 := by norm_num

theorem key (k b : ℕ) (hk : 15 ≤ k) (h : 2 ^ (k + 1) + 5 = 3 * 7 ^ b) : False := by
  have h11 : 2 ^ 11 ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (show 11 ≤ k + 1 by omega)
  have e11 : (2 : ℕ) ^ 11 = 2048 := by norm_num
  rw [e11] at h11
  have hd : 2 ^ (k + 1) % 2048 = 0 := Nat.mod_eq_zero_of_dvd h11
  have h1 : (3 * 7 ^ b) % 2048 = 5 := by
    rw [← h]
    omega
  have h7 : 7 ^ b % 2048 = 7 ^ (b % 256) % 2048 := pow_period 7 2048 256 b p1
  have hr : b % 256 = 131 := by
    apply hall (b % 256) (Nat.mod_lt _ (by norm_num))
    rw [← h7]
    omega
  have h257 : 7 ^ b % 257 = 171 := by
    rw [pow_period 7 257 256 b p2, hr]
    exact v131
  have h2p : 2 ^ (k + 1) % 257 = 2 ^ ((k + 1) % 16) % 257 := pow_period 2 257 16 (k + 1) p3
  have h3 : (2 ^ (k + 1) + 5) % 257 = (3 * 7 ^ b) % 257 := by rw [h]
  have h4 : ∀ X Y : ℕ, Y % 257 = 171 → (X + 5) % 257 = (3 * Y) % 257 →
      (X % 257 + 5) % 257 = 256 := by
    intro X Y hY hX
    omega
  have h5 := h4 _ _ h257 h3
  rw [h2p] at h5
  exact hall2 ((k + 1) % 16) (Nat.mod_lt _ (by norm_num)) h5

end OMAaux

theorem OMA.solution : OMA.R_oeis_a354532_R1_H1_R1.H2 := by
  intro k hodd h3 hk hsm
  exfalso
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ (k + 1) + 5 := ⟨_, rfl⟩
  rw [← hN] at hsm
  have hNpos : N ≠ 0 := by rw [hN]; omega
  have hN2 : N % 2 = 1 := by rw [hN, pow_succ]; omega
  have hp5 : 2 ^ (k + 1) % 5 ≠ 0 := by
    intro h0
    have h5 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hN5 : N % 5 ≠ 0 := by rw [hN]; omega
  obtain ⟨a, n1, h3n, hNa⟩ := Nat.exists_eq_pow_mul_and_not_dvd hNpos 3 (by norm_num)
  have hn1 : n1 ≠ 0 := by
    rintro rfl
    exact hNpos (by simpa using hNa)
  obtain ⟨b, n2, h7n, hn1b⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn1 7 (by norm_num)
  have hn2 : n2 = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqN : q ∣ N := by
      rw [hNa, hn1b]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hqd _) _
    have hq7 := hsm q hq hqN
    have h2 : 2 ≤ q := hq.two_le
    interval_cases q <;> first
      | omega
      | exact h7n hqd
      | exact h3n (Dvd.dvd.trans (Dvd.dvd.mul_left hqd (7 ^ b)) (dvd_of_eq hn1b.symm))
  subst hn2
  rw [mul_one] at hn1b
  subst hn1b
  have hk6 : (k + 1) % 6 = 4 := by
    obtain ⟨t, rfl⟩ := hodd
    omega
  have hp9 : 2 ^ (k + 1) % 9 = 7 := by
    rw [OMAaux.pow_period 2 9 6 (k + 1) OMAaux.p4, hk6]
    norm_num
  have hN9 : N % 9 = 3 := by rw [hN]; omega
  have ha : a = 1 := by
    rcases a with _ | _ | a
    · exfalso
      have h71 : 7 ^ b % 3 = 1 := by
        rw [OMAaux.pow_period 7 3 1 b OMAaux.p5, Nat.mod_one]
        norm_num
      rw [pow_zero, one_mul] at hNa
      omega
    · rfl
    · exfalso
      have h9 : 9 ∣ N := ⟨3 ^ a * 7 ^ b, by rw [hNa]; ring⟩
      omega
  subst ha
  exact OMAaux.key k b hk (by rw [← hN, hNa]; ring)
