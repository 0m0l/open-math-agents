import OMAReductions.R_oeis_a128760_R1

namespace OMA.P_oeis_a128760_R1_H2

lemma pow_mod_periodic {a m d : ℕ} (hper : a ^ d % m = 1 % m) (n : ℕ) :
    a ^ n % m = a ^ (n % d) % m := by
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, hper]
  have h1 : (1 % m) ^ (n / d) % m = 1 % m := by
    rw [← Nat.pow_mod, one_pow]
  rw [h1, ← Nat.mul_mod, one_mul]

lemma pow_mod_split {a m d : ℕ} (n : ℕ) :
    a ^ n % m = ((a ^ d % m) ^ (n / d) % m * (a ^ (n % d) % m)) % m := by
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]

lemma pow2_eq_pow3_sub_one {k m : ℕ} (h : 2 ^ k = 3 ^ (2 * m) - 1) :
    m = 1 := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    simp at h
  have h3m_ge : 3 ≤ 3 ^ m := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm_pos
  have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ k := by
    have h1 : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
    have hsq : (3 ^ m - 1) * (3 ^ m + 1) + 1 = 3 ^ (2 * m) := by
      have hmul : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by rw [two_mul, pow_add]
      rw [hmul]
      zify [show 1 ≤ 3 ^ m by omega]
      ring
    omega
  have hdvd1 : 3 ^ m - 1 ∣ 2 ^ k := ⟨3 ^ m + 1, hfac.symm⟩
  have hdvd2 : 3 ^ m + 1 ∣ 2 ^ k := ⟨3 ^ m - 1, by rw [mul_comm]; exact hfac.symm⟩
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
  have hab : a < b := by
    by_contra hle
    have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ha1 : a ≤ 1 := by
    by_contra h2
    have h4a : 4 ∣ 2 ^ a := by
      have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have h4b : 4 ∣ 2 ^ b := by
      have : 2 ^ 2 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have hdiff : 2 ^ b - 2 ^ a = 2 := by omega
    have h42 : 4 ∣ 2 := by
      rw [← hdiff]
      exact Nat.dvd_sub h4b h4a
    exact (by decide : ¬ 4 ∣ 2) h42
  have ha_eq : a = 1 := by
    by_contra hne
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at ha
    omega
  rw [ha_eq, pow_one] at ha
  have h3m : 3 ^ m = 3 := by omega
  have h3m' : 3 ^ m = 3 ^ 1 := by simpa using h3m
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) h3m'

end OMA.P_oeis_a128760_R1_H2

theorem OMA.solution : OMA.R_oeis_a128760_R1.H2 := by
  refine ⟨36, fun k j l hk hj hl heq => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hl1 : 1 ≤ l := by omega
    have h3 : 3 ∣ 3 ^ l := dvd_pow_self 3 (by omega)
    have h2k : 3 + 2 ^ k = 3 ^ l := by norm_num at heq; omega
    have h3dvd : 3 ∣ 2 ^ k := (Nat.dvd_add_right (dvd_refl 3)).mp (h2k ▸ h3)
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
    exact absurd h32 (by decide)
  · by_cases hl1 : l = 1
    · subst hl1
      obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      have h2k : 2 ^ k = 3 ^ (2 * m) - 1 := by
        have : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
        norm_num at heq
        omega
      have hm1 := OMA.P_oeis_a128760_R1_H2.pow2_eq_pow3_sub_one h2k
      subst hm1
      norm_num
    · have hl3 : 3 ≤ l := by omega
      by_cases hj2 : j = 2
      · subst hj2
        by_cases hl3eq : l = 3
        · subst hl3eq; norm_num
        · have hl5 : 5 ≤ l := by omega
          have h2k_eq : 2 ^ k = 5 + 3 ^ l := by norm_num at heq; omega
          have hmod243 : 2 ^ k % 243 = 5 := by
            rw [h2k_eq, Nat.add_mod]
            have hd : 243 ∣ 3 ^ l := by
              have : 3 ^ 5 ∣ 3 ^ l := Nat.pow_dvd_pow 3 hl5
              simpa using this
            rw [Nat.mod_eq_zero_of_dvd hd]
          have hper243 : 2 ^ 162 % 243 = 1 % 243 := by norm_num
          rw [OMA.P_oeis_a128760_R1_H2.pow_mod_periodic hper243 k,
            OMA.P_oeis_a128760_R1_H2.pow_mod_split (d := 18) (k % 162)] at hmod243
          have hk162 : k % 162 = 23 := by
            have hq : k % 162 / 18 < 9 := by omega
            have hr : k % 162 % 18 < 18 := Nat.mod_lt _ (by decide)
            have htab : ∀ q : Fin 9, ∀ r : Fin 18,
                ((2 ^ 18 % 243) ^ q.val % 243 * (2 ^ r.val % 243)) % 243 = 5 →
                18 * q.val + r.val = 23 := by decide
            have hres := htab ⟨k % 162 / 18, hq⟩ ⟨k % 162 % 18, hr⟩ hmod243
            dsimp at hres
            omega
          have hmod163 : 2 ^ k % 163 = (5 + 3 ^ l) % 163 := congr_arg (· % 163) h2k_eq
          have hper2_163 : 2 ^ 162 % 163 = 1 % 163 := by norm_num
          have hper3_163 : 3 ^ 162 % 163 = 1 % 163 := by norm_num
          rw [OMA.P_oeis_a128760_R1_H2.pow_mod_periodic hper2_163 k, hk162,
            Nat.add_mod,
            OMA.P_oeis_a128760_R1_H2.pow_mod_periodic hper3_163 l,
            OMA.P_oeis_a128760_R1_H2.pow_mod_split (d := 18) (l % 162)] at hmod163
          have hq : l % 162 / 18 < 9 := by omega
          have hr : l % 162 % 18 < 18 := Nat.mod_lt _ (by decide)
          have hrodd : (l % 162 % 18) % 2 = 1 := by omega
          have h163 : ∀ q : Fin 9, ∀ r : Fin 18, r.val % 2 = 1 →
              2 ^ 23 % 163 ≠
                (5 % 163 + ((3 ^ 18 % 163) ^ q.val % 163 * (3 ^ r.val % 163)) % 163) % 163 := by
            decide
          exact absurd hmod163 (h163 ⟨l % 162 / 18, hq⟩ ⟨l % 162 % 18, hr⟩ hrodd)
      · have hj4 : 4 ≤ j := by omega
        have hmod27 : (4 + 2 ^ k) % 27 = 0 := by
          rw [heq]
          have hd1 : 27 ∣ 3 ^ j := by
            have : 3 ^ 3 ∣ 3 ^ j := Nat.pow_dvd_pow 3 (by omega)
            simpa using this
          have hd2 : 27 ∣ 3 ^ l := by
            have : 3 ^ 3 ∣ 3 ^ l := Nat.pow_dvd_pow 3 hl3
            simpa using this
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hd1 hd2)
        have hper27 : 2 ^ 18 % 27 = 1 % 27 := by norm_num
        rw [Nat.add_mod, OMA.P_oeis_a128760_R1_H2.pow_mod_periodic hper27 k] at hmod27
        have hk18 : k % 18 = 11 := by
          have htab : ∀ r : Fin 18, (4 % 27 + 2 ^ r.val % 27) % 27 = 0 → r.val = 11 := by decide
          exact htab ⟨k % 18, Nat.mod_lt k (by decide)⟩ hmod27
        have hk9 : k % 9 = 2 := by omega
        have hmod73 : (4 + 2 ^ k) % 73 = (3 ^ j + 3 ^ l) % 73 := congr_arg (· % 73) heq
        have hper2_73 : 2 ^ 9 % 73 = 1 % 73 := by norm_num
        have hper3_73 : 3 ^ 12 % 73 = 1 % 73 := by norm_num
        rw [Nat.add_mod, OMA.P_oeis_a128760_R1_H2.pow_mod_periodic hper2_73 k, hk9,
          Nat.add_mod (3 ^ j) (3 ^ l) 73,
          OMA.P_oeis_a128760_R1_H2.pow_mod_periodic hper3_73 j,
          OMA.P_oeis_a128760_R1_H2.pow_mod_periodic hper3_73 l] at hmod73
        have h73 : ∀ a b : Fin 12, a.val % 2 = 0 → b.val % 2 = 1 →
            (4 % 73 + 2 ^ 2 % 73) % 73 ≠ (3 ^ a.val % 73 + 3 ^ b.val % 73) % 73 := by decide
        exact absurd hmod73 (h73 ⟨j % 12, Nat.mod_lt j (by decide)⟩
          ⟨l % 12, Nat.mod_lt l (by decide)⟩
          (by dsimp; rw [Nat.mod_mod_of_dvd j (by decide : 2 ∣ 12)]; exact hj)
          (by dsimp; rw [Nat.mod_mod_of_dvd l (by decide : 2 ∣ 12)]; exact hl))
