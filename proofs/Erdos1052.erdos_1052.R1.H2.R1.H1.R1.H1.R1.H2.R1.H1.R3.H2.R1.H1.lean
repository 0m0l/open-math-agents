import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1

/-! Residue certificates using odd-power divisibility.
Shortened by @P46V using Codex; the original solve keeps its credit. -/

lemma OMA.half_period_dvd (k : ℕ) {a c : ℕ} (h : a % (2 * k) = k)
    (d : c ∣ 2 ^ k + 1) : c ∣ 2 ^ a + 1 := by
  have he : a = k * (2 * (a / (2 * k)) + 1) := by
    nlinarith [Nat.div_add_mod a (2 * k)]
  rw [he, pow_mul]
  exact d.trans (by simpa using
    (show Odd (2 * (a / (2 * k)) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ k) 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1.H1 := by
  intro a
  exact ⟨fun h => OMA.half_period_dvd 4 h (by norm_num),
    fun h => OMA.half_period_dvd 33 h (by norm_num),
    fun h => OMA.half_period_dvd 41 h (by norm_num),
    fun h => OMA.half_period_dvd 15 h (by norm_num)⟩
