import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2

lemma key (A M r i : ℕ) (hi : i < A) :
    A * M ≤ 2 * (A * r + i) ↔ M ≤ 2 * r + (if A ≤ 2 * i then 1 else 0) := by
  constructor
  · intro h
    by_cases hM : M ≤ 2 * r
    · split_ifs <;> omega
    · by_cases hM2 : 2 * r + 2 ≤ M
      · exfalso
        have : A * (2 * r + 2) ≤ A * M := Nat.mul_le_mul_left A hM2
        nlinarith
      · have hMe : M = 2 * r + 1 := by omega
        subst hMe
        have : A ≤ 2 * i := by nlinarith
        simp [this]
  · intro h
    split_ifs at h with hA
    · by_cases hM : M ≤ 2 * r
      · have : A * M ≤ A * (2 * r) := Nat.mul_le_mul_left A hM
        nlinarith
      · have hMe : M = 2 * r + 1 := by omega
        subst hMe
        nlinarith
    · have : A * M ≤ A * (2 * r) := Nat.mul_le_mul_left A (by omega)
      nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2.H1 := by
  intro p n i e q j hp hi he hn hj
  have hpe : p ≤ p ^ e := Nat.le_self_pow (by omega) p
  by_cases hje : j ≤ e
  · have hmod : n % p ^ j = i := by
      have hdiv : p ^ j ∣ p ^ e * q := Dvd.dvd.mul_right (Nat.pow_dvd_pow p hje) q
      obtain ⟨c, hc⟩ := hdiv
      rw [hn, hc, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hi (Nat.le_self_pow (by omega) p))
    rw [hmod]
    constructor
    · intro h
      left
      by_contra hc
      have hj2 : 2 ≤ j := by
        rcases Nat.lt_or_ge j 2 with h2 | h2
        · exfalso; apply hc; refine ⟨by omega, ?_⟩
          have : j = 1 := by omega
          subst this; simpa using h
        · exact h2
      have : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj2
      nlinarith
    · rintro (⟨rfl, h⟩ | ⟨h, _⟩)
      · simpa using h
      · omega
  · push_neg at hje
    have hsplit : p ^ j = p ^ e * p ^ (j - e) := by
      rw [← pow_add]; congr 1; omega
    have hmod : n % p ^ j = i + p ^ e * (q % p ^ (j - e)) := by
      rw [hsplit, Nat.mod_mul]
      have h1 : n % p ^ e = i := by
        rw [hn, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le hi hpe)
      have h2 : n / p ^ e = q := by
        rw [hn, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (lt_of_lt_of_le hi hpe)]
        simp
      rw [h1, h2]
    rw [hmod, hsplit]
    have := key (p ^ e) (p ^ (j - e)) (q % p ^ (j - e)) i (lt_of_lt_of_le hi hpe)
    constructor
    · intro h
      right
      refine ⟨hje, this.1 (by linarith)⟩
    · rintro (⟨rfl, _⟩ | ⟨_, h⟩)
      · omega
      · have := this.2 h
        linarith
