import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

open Filter

theorem OMA.solution :
    OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  intro hcore a ha M
  obtain ⟨K, hK⟩ := hcore a ha (2 * M)
  have hmono : StrictMono a := OMA.R_Erdos342_erdos_342_parts_iii_R1.ulam_strictMono ha
  refine eventually_atTop.mpr ⟨2 ^ K, fun n hn => ?_⟩
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hn
  set k : ℕ := Nat.log 2 n
  have hkK : K ≤ k := (Nat.le_log_iff_pow_le (by norm_num) hnpos.ne').mpr hn
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hnpos.ne'
  have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have ha_ge : (2 * M) * 2 ^ k ≤ a (2 ^ k) := hK k hkK
  have ha_mono : a (2 ^ k) ≤ a n := hmono.monotone hle
  have hpow : n ≤ 2 * 2 ^ k := by rw [pow_succ'] at hlt; omega
  calc M * n ≤ M * (2 * 2 ^ k) := Nat.mul_le_mul_left M hpow
    _ = (2 * M) * 2 ^ k := by ring
    _ ≤ a (2 ^ k) := ha_ge
    _ ≤ a n := ha_mono
