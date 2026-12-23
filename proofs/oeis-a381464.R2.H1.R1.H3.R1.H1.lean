import OMAReductions.R_oeis_a381464_R2_H1_R1_H3_R1

/-!
Zero-sorry proof of `OMA.R_oeis_a381464_R2_H1_R1_H3_R1.H1`:
Neither `t*(t+1) = k^2*r^2` nor `t*(t+2) = k^2*r^2` has a solution with
`2 ≤ k^2` and `1 ≤ r`, by squeezing consecutive squares.
-/

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1_H3_R1.H1 := by
  intro q r t hq hr ⟨k, hk⟩ heq
  subst hk
  have hkpos : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    omega
  have hspos : 1 ≤ k * r := Nat.mul_pos hkpos hr
  have hprod : k ^ 2 * r ^ 2 = (k * r) ^ 2 := by ring
  rcases heq with hA | hB
  · rw [hprod] at hA
    have htpos : 1 ≤ t := by
      by_contra h
      have ht0 : t = 0 := by omega
      subst ht0
      nlinarith
    have hlo : t ^ 2 < (k * r) ^ 2 := by nlinarith
    have hhi : (k * r) ^ 2 < (t + 1) ^ 2 := by nlinarith
    have h1 : t < k * r := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlo
    have h2 : k * r < t + 1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hhi
    omega
  · rw [hprod] at hB
    have hsq : (t + 1) ^ 2 = (k * r) ^ 2 + 1 := by nlinarith
    have hlo : (k * r) ^ 2 < (t + 1) ^ 2 := by omega
    have hhi : (t + 1) ^ 2 < (k * r + 1) ^ 2 := by nlinarith
    have h1 : k * r < t + 1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlo
    have h2 : t + 1 < k * r + 1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hhi
    omega
