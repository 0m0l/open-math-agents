import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R4.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H2.R3.H2.R2
-- Credit: @MatEE404

/-!
Proof idea. `W r` is completely additive on positive numbers. For `a ∣ b` with `b` odd, the quotient
`x a = (N ^ a + 1) / (N + 1)` (with `N = 2 ^ 2 ^ k`) divides `x b`, with cofactor `Q = (N ^ b + 1) / (N ^ a + 1)`.
So `W r (x a) ≤ W r (x b)`, which gives the odd-prime condition. For the 2-condition we use the expansion bound
`m ≤ 2 ^ W 2 m` for every `m > 0` (strong induction: for an odd prime `p`, `W 2 p = 1 + W 2 ((p + 1) / 2)`),
applied to the cofactor `Q`.
-/

namespace OMA.P_Erdos1052_R2_H2_R4_H2_R3_H2_R2_H1

theorem expand (W : ℕ → ℕ → ℕ)
    (h1 : ∀ r, W r 1 = 0)
    (hm : ∀ r a b, 0 < a → 0 < b → W r (a * b) = W r a + W r b)
    (h2 : ∀ r, W r 2 = if r = 2 then 1 else 0)
    (hp : ∀ r p, Nat.Prime p → 3 ≤ p → W r p = (if p = r then 1 else 0) + W r (1 + p)) :
    ∀ m : ℕ, 0 < m → m ≤ 2 ^ W 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · have hm1 : m = 1 := by omega
      subst hm1
      simp [h1]
    · obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      obtain ⟨t, rfl⟩ := hpm
      have hp2 := hpp.two_le
      have ht0 : 0 < t := Nat.pos_of_mul_pos_left hm0
      rcases Nat.lt_or_ge 1 t with ht1 | ht1
      · have hpt : p < p * t := by nlinarith
        have htt : t < p * t := by nlinarith
        rw [hm 2 p t hpp.pos ht0, pow_add]
        exact Nat.mul_le_mul (ih p hpt hpp.pos) (ih t htt ht0)
      · have ht : t = 1 := by omega
        subst ht
        rw [mul_one]
        rcases hpp.eq_two_or_odd' with rfl | hodd
        · simp [h2]
        · obtain ⟨j, hj⟩ := hodd
          have hp3 : 3 ≤ p := by omega
          rw [hp 2 p hpp hp3, if_neg (by omega), zero_add]
          have h1p : 1 + p = 2 * (j + 1) := by omega
          rw [h1p, hm 2 2 (j + 1) (by norm_num) (by omega), h2, if_pos rfl, pow_add]
          have := ih (j + 1) (by omega) (by omega)
          rw [pow_one]
          omega

theorem quot_dvd (N a t : ℕ) (ha : Odd a) (ht : Odd t) :
    ∃ Q : ℕ, 0 < Q ∧ 0 < (N ^ a + 1) / (N + 1) ∧
      (N ^ (a * t) + 1) / (N + 1) = (N ^ a + 1) / (N + 1) * Q := by
  have hd1 : N + 1 ∣ N ^ a + 1 := by
    simpa [one_pow] using ha.nat_add_dvd_pow_add_pow N 1
  have hd2 : N ^ a + 1 ∣ N ^ (a * t) + 1 := by
    simpa [one_pow, pow_mul] using ht.nat_add_dvd_pow_add_pow (N ^ a) 1
  obtain ⟨x, hx⟩ := hd1
  obtain ⟨Q, hQ⟩ := hd2
  have hN : 0 < N + 1 := by omega
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, mul_zero] at hx; omega
    · exact h
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · rw [h, mul_zero] at hQ; omega
    · exact h
  refine ⟨Q, hQ0, ?_, ?_⟩
  · rw [hx, Nat.mul_div_cancel_left _ hN]; exact hx0
  · rw [hQ, hx, Nat.mul_div_cancel_left _ hN, mul_assoc, Nat.mul_div_cancel_left _ hN]

end OMA.P_Erdos1052_R2_H2_R4_H2_R3_H2_R2_H1

open OMA.P_Erdos1052_R2_H2_R4_H2_R3_H2_R2_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3_H2_R2.H1 := by
  intro W h1 hm h2 hp c k P a b hb hab hPb
  obtain ⟨t, rfl⟩ := hab
  have ha : Odd a := (Nat.odd_mul.mp hb).1
  have ht : Odd t := (Nat.odd_mul.mp hb).2
  obtain ⟨Q, hQ0, hxa0, hx⟩ := quot_dvd (2 ^ (2 ^ k)) a t ha ht
  simp only [P] at hPb ⊢
  have e1 : (2 : ℕ) ^ ((2 ^ k) * (a * t)) = (2 ^ (2 ^ k)) ^ (a * t) := pow_mul _ _ _
  have e2 : (2 : ℕ) ^ ((2 ^ k) * a) = (2 ^ (2 ^ k)) ^ a := pow_mul _ _ _
  rw [e1, hx] at hPb
  rw [e2]
  generalize ((2 ^ 2 ^ k) ^ a + 1) / (2 ^ 2 ^ k + 1) = xa at hPb hxa0 ⊢
  obtain ⟨hb1, hb2⟩ := hPb
  rw [hm 2 xa Q hxa0 hQ0, pow_add] at hb1
  have hQ := expand W h1 hm h2 hp Q hQ0
  refine ⟨?_, fun r hr hr3 => ?_⟩
  · have h3 : 2 ^ W 2 xa * Q ≤ (2 * 2 ^ W 2 c * xa) * Q := by
      calc 2 ^ W 2 xa * Q ≤ 2 ^ W 2 xa * 2 ^ W 2 Q := Nat.mul_le_mul_left _ hQ
        _ ≤ 2 * 2 ^ W 2 c * (xa * Q) := hb1
        _ = (2 * 2 ^ W 2 c * xa) * Q := by ring
    exact Nat.le_of_mul_le_mul_right h3 hQ0
  · have h4 := hb2 r hr hr3
    rw [hm r xa Q hxa0 hQ0] at h4
    omega
