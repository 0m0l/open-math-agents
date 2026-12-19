import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H1_R1

/-!
Put `x = 2 ^ (3 ^ (j - 1))`. The exponent is odd, so `x ≡ 2 (mod 3)`; write `x = 3 t + 2`
(and `t ≥ 2` since `x ≥ 8`). Then `2 ^ (3 ^ j) + 1 = x ^ 3 + 1 = (x + 1) * (3 * M)` with
`M = 3 t² + 3 t + 1`. `M` is odd, `M ≡ 1 (mod 3)` and `M > 1`, so its least prime factor `q`
is greater than `3` and divides `2 ^ (3 ^ j) + 1`. If `q ∣ x + 1 = 3 (t + 1)`, then `q ∣ t + 1`,
so `q ∣ 3 t (t + 1) = M - 1`, giving `q ∣ 1`: impossible.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H1_R1.H1 := by
  intro j hj
  have hodd : Odd (3 ^ (j - 1)) := Odd.pow (by decide)
  obtain ⟨k, hk⟩ := hodd
  have hx3 : 2 ^ (3 ^ (j - 1)) % 3 = 2 := by
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hx8 : 8 ≤ 2 ^ (3 ^ (j - 1)) := by
    have h3 : 3 ≤ 3 ^ (j - 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 ^ (j - 1)) := Nat.pow_le_pow_right (by norm_num) h3
  have hpow : 2 ^ (3 ^ j) = (2 ^ (3 ^ (j - 1))) ^ 3 := by
    rw [← pow_mul, ← pow_succ]
    congr 2
    omega
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ (3 ^ (j - 1)) = 3 * t + 2 := ⟨2 ^ (3 ^ (j - 1)) / 3, by omega⟩
  rw [hpow, ht]
  have ht2 : 2 ≤ t := by omega
  have hfac : (3 * t + 2) ^ 3 + 1 = (3 * t + 2 + 1) * (3 * (3 * t * t + 3 * t + 1)) := by ring
  have hM3 : (3 * t * t + 3 * t + 1) % 3 = 1 := by
    have e : 3 * t * t + 3 * t + 1 = 3 * (t * t + t) + 1 := by ring
    rw [e]; omega
  have hMpar : (3 * t * t + 3 * t + 1) % 2 = 1 := by
    obtain ⟨u, hu⟩ := Nat.even_mul_succ_self t
    have e : 3 * t * t + 3 * t + 1 = 3 * (t * (t + 1)) + 1 := by ring
    rw [e, hu]; omega
  have hM1 : 3 * t * t + 3 * t + 1 ≠ 1 := by
    have e : 3 * t * t + 3 * t + 1 = 3 * (t * t + t) + 1 := by ring
    rw [e]; omega
  have hq := Nat.minFac_prime hM1
  have hqM := Nat.minFac_dvd (3 * t * t + 3 * t + 1)
  have hq3 : Nat.minFac (3 * t * t + 3 * t + 1) ≠ 3 := by
    intro h; rw [h] at hqM; omega
  have hq2 : Nat.minFac (3 * t * t + 3 * t + 1) ≠ 2 := by
    intro h; rw [h] at hqM; omega
  refine ⟨Nat.minFac (3 * t * t + 3 * t + 1), hq, ?_, ?_, ?_⟩
  · have := hq.two_le; omega
  · rw [hfac]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hqM 3) _
  · intro hdvd
    have h1 : Nat.minFac (3 * t * t + 3 * t + 1) ∣ 3 * (t + 1) := by
      have e : 3 * t + 2 + 1 = 3 * (t + 1) := by ring
      rw [← e]; exact hdvd
    rcases (Nat.Prime.dvd_mul hq).mp h1 with h | h
    · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
    · have h2 : Nat.minFac (3 * t * t + 3 * t + 1) ∣ 3 * t * (t + 1) := Dvd.dvd.mul_left h _
      have hqM' : Nat.minFac (3 * t * t + 3 * t + 1) ∣ 3 * t * (t + 1) + 1 := by
        have e : 3 * t * (t + 1) + 1 = 3 * t * t + 3 * t + 1 := by ring
        rw [e]; exact hqM
      have h4 := (Nat.dvd_add_right h2).mp hqM'
      exact hq.one_lt.ne' (Nat.dvd_one.mp h4)
