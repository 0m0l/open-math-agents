import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Proof: q g = a + e and p e + 1 = a q give p q g + 1 = a (p + q), so s = p + q and
-- s ^ 2 - 4 p q = (q - p) ^ 2. The bounds follow from p g = a + d < 2 a, c (q - 1) < a,
-- a / g < p < q, and p q (p q g ^ 2 + 2 g) + 1 = a ^ 2 (p + q) ^ 2 ≥ 4 a ^ 2 p q + 1.

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2
  intro a g p q d e c hg hc hpq hd hda hcq hpg hqg hpe
  have ha : 0 < a := by omega
  have hzg : p * q * g + 1 = a * (p + q) := by
    have h1 : p * q * g = p * (q * g) := by ring
    rw [h1, hqg, mul_add, add_assoc, hpe]
    ring
  have hs : (p * q * g + 1) / a = p + q := by
    rw [hzg, Nat.mul_div_cancel_left _ ha]
  dsimp only
  obtain ⟨k, rfl⟩ : ∃ k, q = p + k + 1 := ⟨q - p - 1, by omega⟩
  have hS2 : (p + (p + k + 1)) ^ 2 = 4 * (p * (p + k + 1)) + (k + 1) ^ 2 := by ring
  have hdelta : (p + (p + k + 1)) ^ 2 - 4 * (p * (p + k + 1)) = (k + 1) ^ 2 := by omega
  rw [hs, hdelta, Nat.sqrt_eq' (k + 1)]
  have hpdiv : a / g < p := (Nat.div_lt_iff_lt_mul hg).2 (by omega)
  have hpM : p ≤ (2 * a - 1) / g := (Nat.le_div_iff_mul_le hg).2 (by omega)
  have hcq' : c * (p + k) < a := by
    have h : p + k + 1 - 1 = p + k := by omega
    rw [h] at hcq
    exact hcq
  have hqM : p + k + 1 ≤ (a - 1) / c + 1 := by
    have h : p + k ≤ (a - 1) / c := (Nat.le_div_iff_mul_le hc).2 (by rw [Nat.mul_comm]; omega)
    omega
  refine ⟨?_, ?_, Dvd.intro _ hzg.symm, rfl, by omega, by omega⟩
  · show max ((a / g + 1) * (a / g + 2)) ((4 * a * a - 2 * g) ⌈/⌉ (g * g)) ≤ p * (p + k + 1)
    apply max_le
    · exact Nat.mul_le_mul (by omega) (by omega)
    · apply (ceilDiv_le_iff_le_mul (Nat.mul_pos hg hg)).2
      have e1 : p * (p + k + 1) * (g * g * (p * (p + k + 1)) + 2 * g) + 1 =
          (a * (p + (p + k + 1))) ^ 2 := by
        rw [← hzg]; ring
      have e2 : (a * (p + (p + k + 1))) ^ 2 = 4 * a * a * (p * (p + k + 1)) + a * a * (k + 1) ^ 2 := by
        rw [mul_pow, hS2]; ring
      have e3 : 0 < a * a * (k + 1) ^ 2 := by positivity
      have hZ : 0 < p * (p + k + 1) := by
        have : 0 < p := by
          rcases Nat.eq_zero_or_pos p with h | h
          · subst h; omega
          · exact h
        positivity
      have key : p * (p + k + 1) * (4 * a * a) ≤ p * (p + k + 1) * (g * g * (p * (p + k + 1)) + 2 * g) := by
        nlinarith [e1, e2, e3]
      have h4 := Nat.le_of_mul_le_mul_left key hZ
      omega
  · show p * (p + k + 1) ≤
      min ((2 * a - 1) / g * ((a - 1) / c + 1)) ((a * ((2 * a - 1) / g + ((a - 1) / c + 1)) - 1) / g)
    apply le_min
    · exact Nat.mul_le_mul hpM hqM
    · apply (Nat.le_div_iff_mul_le hg).2
      have h := Nat.mul_le_mul_left a (Nat.add_le_add hpM hqM)
      omega
