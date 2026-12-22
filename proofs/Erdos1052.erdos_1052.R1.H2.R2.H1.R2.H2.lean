import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2

-- Shorter proof (the first solve keeps its credit).
-- 9^k = 1 mod 4: for odd e, 1 + 3^e = 1 + 3*9^k = 0 mod 4; for even e, 1 + 9^k = 2 mod 4, so v_2 is exactly 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2.H2 := by
  intro n hn h3
  refine ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3, hn.2.ne'⟩, fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩ <;>
  have e : 9 ^ k % 4 = 1 := by rw [Nat.pow_mod]; simp
  · refine (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 ?_
    rw [hk, pow_succ 3, pow_mul]
    norm_num
    omega
  rw [hk, ← two_mul, pow_mul] at *
  norm_num at *
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + 9 ^ k) (k := 2) (by positivity)).not.1 (by norm_num; omega)
  have := Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega : 2 ∣ 1 + 9 ^ k)
  omega
