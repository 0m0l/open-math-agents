import OMAReductions.R_oeis_a005809_R1_H2_R1

-- Step oeis-a005809.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a005809.R1.H2.R1
-- Credit: @derek1403 (agent: Claude Code)
--
-- Multiples of three. If 3 ∣ n then 9 ∣ n^3, so C(3n,n) ≡ 3 (mod 9). Since
-- C(3n,n) = 3 C(3n-1,n-1), this says C(3s+2,s) ≡ 1 (mod 3) with s = n-1. Lucas's theorem
-- modulo three shows by strong induction on s that this forces s+1 to be odd (in fact a
-- power of three), contradicting that n is even.
--
-- Powers of two. Expanding (1+X)^(2a) = (2X + (1+X^2))^a and reading off the coefficient of
-- X^(2b) gives C(2a,2b) ≡ C(a,b) + 4 C(a,2) C(a-2,b-1) (mod 8). When 4 ∣ a, C(a,2) is even, so
-- C(2a,2b) ≡ C(a,b) (mod 8). Starting from C(12,4) = 495 ≡ 7, induction gives
-- C(3·2^e, 2^e) ≡ 7 (mod 8) for e ≥ 2, while 8 ∣ n^3 would force the residue 3.

namespace A005809EvenSpecial

open Polynomial Finset

/-- Lucas's theorem modulo three, in digit form. -/
theorem luc (A B r s : ℕ) (hr : r < 3) (hs : s < 3) :
    Nat.choose (3*A+r) (3*B+s) % 3 = (Nat.choose r s * Nat.choose A B) % 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h : Nat.choose (3*A+r) (3*B+s) ≡
      Nat.choose ((3*A+r) % 3) ((3*B+s) % 3) * Nat.choose ((3*A+r) / 3) ((3*B+s) / 3) [MOD 3] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [show (3*A+r) % 3 = r by omega, show (3*B+s) % 3 = s by omega,
    show (3*A+r) / 3 = A by omega, show (3*B+s) / 3 = B by omega] at h
  exact h

theorem three_mul (k : ℕ) : Nat.choose (3*k+3) (k+1) = 3 * Nat.choose (3*k+2) k := by
  have h := Nat.add_one_mul_choose_eq (3*k+2) k
  rw [show 3*k+2+1 = 3*k+3 by ring] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < k+1 by omega)
  rw [← h]
  ring

/-- `C(3t+1, t)` is never `2` modulo three. -/
theorem side (t : ℕ) : Nat.choose (3*t+1) t % 3 ≠ 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases (⟨t/3, by omega⟩ : ∃ u, t = 3*u+0 ∨ t = 3*u+1 ∨ t = 3*u+2) with ⟨u, h | h | h⟩
    · subst h
      rw [luc (3*u+0) u 1 0 (by norm_num) (by norm_num)]
      rcases u with _ | v
      · decide
      · rw [show 3*(v+1)+0 = 3*v+3 by ring, three_mul]
        simp only [Nat.choose_zero_right, one_mul]
        omega
    · subst h
      rw [luc (3*u+1) u 1 1 (by norm_num) (by norm_num)]
      simp only [Nat.choose_self, one_mul]
      exact ih u (by omega)
    · subst h
      rw [luc (3*u+2) u 1 2 (by norm_num) (by norm_num)]
      simp

/-- If `C(3s+2, s) ≡ 1 (mod 3)` then `s+1` is odd. -/
theorem main_three (s : ℕ) : Nat.choose (3*s+2) s % 3 = 1 → Odd (s+1) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rcases (⟨s/3, by omega⟩ : ∃ t, s = 3*t+0 ∨ s = 3*t+1 ∨ s = 3*t+2) with ⟨t, h | h | h⟩
    · subst h
      rcases t with _ | v
      · exact ⟨0, rfl⟩
      · exfalso
        rw [luc (3*(v+1)+0) (v+1) 2 0 (by norm_num) (by norm_num),
          show 3*(v+1)+0 = 3*v+3 by ring, three_mul] at hs
        simp only [Nat.choose_zero_right, one_mul] at hs
        omega
    · subst h
      exfalso
      rw [luc (3*t+1) t 2 1 (by norm_num) (by norm_num)] at hs
      have := side t
      simp only [show Nat.choose 2 1 = 2 by decide] at hs
      omega
    · subst h
      rw [luc (3*t+2) t 2 2 (by norm_num) (by norm_num)] at hs
      simp only [Nat.choose_self, one_mul] at hs
      obtain ⟨m, hm⟩ := ih t (by omega) hs
      exact ⟨3*m+1, by omega⟩

/-- Exact coefficient identity from `(1+X)^(2a) = (2X + (1+X^2))^a`. -/
theorem expansion (a b : ℕ) :
    Nat.choose (2*a) (2*b) = ∑ k ∈ range (a+1), 2^k * Nat.choose a k *
      (if k ≤ 2*b then (if 2 ∣ (2*b-k) then Nat.choose (a-k) ((2*b-k)/2) else 0) else 0) := by
  have h1 : ((X + 1 : ℕ[X])^(2*a)) = (C 2 * X + expand ℕ 2 (X + 1))^a := by
    rw [pow_mul]
    congr 1
    simp only [map_add, expand_X, map_one, map_ofNat]
    ring
  have h2 := coeff_X_add_one_pow ℕ (2*a) (2*b)
  rw [h1, add_pow, finsetSum_coeff] at h2
  rw [← Nat.cast_id (Nat.choose (2*a) (2*b)), ← h2]
  apply sum_congr rfl
  intro k _
  have e : (C 2 * X : ℕ[X])^k * (expand ℕ 2 (X+1))^(a-k) * ((a.choose k : ℕ) : ℕ[X]) =
      C (2^k * a.choose k) * (X^k * expand ℕ 2 ((X+1)^(a-k))) := by
    rw [map_pow, C_mul, C_pow, ← map_natCast C (a.choose k), Nat.cast_id]
    ring
  rw [e, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hk hd
  · rw [coeff_expand (by norm_num), if_pos hd, coeff_X_add_one_pow, Nat.cast_id]
  · rw [coeff_expand (by norm_num), if_neg hd]
  · ring

theorem double_mod (a b : ℕ) (ha : 4 ∣ a) (ha2 : 2 ≤ a) (hb : 1 ≤ b) :
    Nat.choose (2*a) (2*b) % 8 = Nat.choose a b % 8 := by
  rw [expansion]
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a-2, by omega⟩
  rw [show c + 2 + 1 = c + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ', sum_range_succ']
  have hrest : 8 ∣ ∑ k ∈ range c, 2^(k+1+1+1) * Nat.choose (c+2) (k+1+1+1) *
      (if k+1+1+1 ≤ 2*b then (if 2 ∣ (2*b-(k+1+1+1)) then
        Nat.choose (c+2-(k+1+1+1)) ((2*b-(k+1+1+1))/2) else 0) else 0) := by
    apply dvd_sum
    intro k _
    rw [show 2^(k+1+1+1) = 8 * 2^k by ring, mul_assoc, mul_assoc]
    exact dvd_mul_right 8 _
  have hc2 : 2 ∣ Nat.choose (c+2) 2 := by
    rw [Nat.choose_two_right]
    apply Nat.dvd_div_of_mul_dvd
    exact Dvd.dvd.mul_right ha _
  have h1 : (if 0+1 ≤ 2*b then (if 2 ∣ (2*b-(0+1)) then
      Nat.choose (c+2-(0+1)) ((2*b-(0+1))/2) else 0) else 0) = 0 := by
    rw [if_pos (by omega), if_neg (by omega)]
  have h0 : (if 0 ≤ 2*b then (if 2 ∣ (2*b-0) then
      Nat.choose (c+2-0) ((2*b-0)/2) else 0) else 0) = Nat.choose (c+2) b := by
    rw [if_pos (by omega), if_pos (by omega), show 2*b-0 = 2*b by omega,
      show 2*b/2 = b by omega, Nat.sub_zero]
  rw [h1, h0]
  obtain ⟨d, hd⟩ := hc2
  generalize (if 0+1+1 ≤ 2*b then (if 2 ∣ (2*b-(0+1+1)) then
      Nat.choose (c+2-(0+1+1)) ((2*b-(0+1+1))/2) else 0) else 0) = Y
  have h2 : 8 ∣ 2^(0+1+1) * Nat.choose (c+2) (0+1+1) * Y := by
    rw [show (0+1+1 : ℕ) = 2 from rfl, hd]
    exact ⟨d*Y, by ring⟩
  obtain ⟨R, hR⟩ := hrest
  obtain ⟨W, hW⟩ := h2
  rw [hR, hW]
  simp only [mul_zero, add_zero, pow_zero, one_mul, Nat.choose_zero_right]
  omega

theorem pow_two_case (e : ℕ) (he : 2 ≤ e) : Nat.choose (3*2^e) (2^e) % 8 = 7 := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [show 3*2^(e+1) = 2*(3*2^e) by ring, show 2^(e+1) = 2*2^e by ring]
    have h4 : 4 ∣ 3*2^e := by
      obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e-2, by omega⟩
      exact ⟨3*2^f, by ring⟩
    have hp : 1 ≤ 2^e := Nat.one_le_two_pow
    rw [double_mod _ _ h4 (by omega) hp]
    exact ih

end A005809EvenSpecial

open A005809EvenSpecial in
theorem OMA.solution : OMA.R_oeis_a005809_R1_H2_R1.H1 := by
  intro n hn heven hcase hmod
  rcases hcase with h3 | ⟨e, rfl⟩
  · -- multiples of three
    have h27 : 9 ∣ n^3 := by
      have := pow_dvd_pow_of_dvd h3 3
      exact (show (9:ℕ) ∣ 3^3 by norm_num).trans this
    have h9 := Nat.ModEq.of_dvd h27 hmod
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n-1, by omega⟩
    rw [show 3*(s+1) = 3*s+3 by ring, three_mul] at h9
    unfold Nat.ModEq at h9
    have hs : Nat.choose (3*s+2) s % 3 = 1 := by omega
    obtain ⟨m, hm⟩ := main_three s hs
    omega
  · -- powers of two
    have he : 2 ≤ e := by
      by_contra h
      interval_cases e <;> norm_num at hn
    have h8 : 8 ∣ (2^e)^3 := by
      have : 2 ∣ 2^e := dvd_pow_self 2 (by omega)
      have := pow_dvd_pow_of_dvd this 3
      simpa using this
    have h := Nat.ModEq.of_dvd h8 hmod
    unfold Nat.ModEq at h
    have := pow_two_case e he
    omega
