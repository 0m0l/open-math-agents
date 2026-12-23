import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H1.R1.H2
-- Credit: @njridings
-- Clears rational denominators on Siksek's genus-2 curve y^2 = 3 * (x^5 - 1) (y != 0)
-- completely over N: proves 1 < x, exact 3-adic denominator dichotomy (x.den = t^2, y.den = t^5
-- giving t^10 + 3 * c^2 = a^5 with 3 nmid t, or x.den = 3 * t^2, y.den = 9 * t^5 giving
-- b^2 + 243 * t^10 = a^5 with 3 nmid a and 3 nmid b), rules out even a modulo 8 in both
-- branches, proves every prime factor p of a satisfies p % 6 = 1 via order-3 cyclotomic
-- splitting in ZMod p, and splits into four disjoint primitive N walls:
--   H1: unramified, t even, c odd  (a % 24 = 19, 19 <= a)
--   H2: unramified, t odd,  c even (a % 12 = 1,  13 <= a)
--   H3: ramified,   t even, b odd  (a % 24 = 1,  49 <= a)
--   H4: ramified,   t odd,  b even (a % 12 = 7,   7 <= a)

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem prime_mod_six_of_dvd_sq_add_three_sq {x y p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpy : ¬ p ∣ y)
    (hdvd : p ∣ x ^ 2 + 3 * y ^ 2) : p % 6 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : (x : ZMod p) ^ 2 + 3 * (y : ZMod p) ^ 2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ 2 + 3 * y ^ 2) p).mpr hdvd
    push_cast at h
    exact h
  have hy_ne : (y : ZMod p) ≠ 0 := by
    intro h
    exact hpy ((ZMod.natCast_eq_zero_iff y p).mp h)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h2 with h1 | h2'
    · exact hp.ne_one h1
    · exact hp2 h2'
  have h2y_ne : (2 : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero h2_ne hy_ne
  have hne : (x : ZMod p) - (y : ZMod p) ≠ 2 * (y : ZMod p) := by
    intro hxy
    have hx_eq : (x : ZMod p) = 3 * (y : ZMod p) := by linear_combination hxy
    rw [hx_eq] at h0
    have h12 : (12 : ZMod p) * (y : ZMod p) ^ 2 = 0 := by linear_combination h0
    have h12z : (12 : ZMod p) = 0 := (mul_eq_zero.mp h12).resolve_right (pow_ne_zero 2 hy_ne)
    have hp12 : p ∣ 2 ^ 2 * 3 := by
      simpa only [show (2 ^ 2 * 3 : ℕ) = 12 by decide] using
        (ZMod.natCast_eq_zero_iff 12 p).mp h12z
    rcases hp.dvd_mul.mp hp12 with hp4 | hp3'
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow hp4) with h1 | h2'
      · exact hp.ne_one h1
      · exact hp2 h2'
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3' with h1 | h3'
      · exact hp.ne_one h1
      · exact hp3 h3'
  have hcube : ((x : ZMod p) - (y : ZMod p)) ^ 3 = (2 * (y : ZMod p)) ^ 3 := by
    linear_combination ((x : ZMod p) - 3 * (y : ZMod p)) * h0
  have h3dvd : 3 ∣ p - 1 :=
    (equal_or_split (by decide : Nat.Prime 3) h2y_ne hcube).resolve_left hne
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := h3dvd
  omega

private theorem odd_sq_mod_eight {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h1 | h1 | h1 | h1 <;> rw [Nat.pow_mod, h1]

private theorem even_sq_mod_four {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  have h4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases h4 with h1 | h1 <;> rw [Nat.pow_mod, h1]

private theorem odd_pow5_mod_eight {n : ℕ} (h : n % 2 = 1) : n ^ 5 % 8 = n % 8 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h1 | h1 | h1 | h1
  · calc n ^ 5 % 8 = (n % 8) ^ 5 % 8 := Nat.pow_mod n 5 8
      _ = 1 ^ 5 % 8 := by rw [h1]
      _ = 1 := by decide
      _ = n % 8 := h1.symm
  · calc n ^ 5 % 8 = (n % 8) ^ 5 % 8 := Nat.pow_mod n 5 8
      _ = 3 ^ 5 % 8 := by rw [h1]
      _ = 3 := by decide
      _ = n % 8 := h1.symm
  · calc n ^ 5 % 8 = (n % 8) ^ 5 % 8 := Nat.pow_mod n 5 8
      _ = 5 ^ 5 % 8 := by rw [h1]
      _ = 5 := by decide
      _ = n % 8 := h1.symm
  · calc n ^ 5 % 8 = (n % 8) ^ 5 % 8 := Nat.pow_mod n 5 8
      _ = 7 ^ 5 % 8 := by rw [h1]
      _ = 7 := by decide
      _ = n % 8 := h1.symm

private theorem even_pow5_mod_eight {n : ℕ} (h : n % 2 = 0) : n ^ 5 % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k) ^ 5 = 8 * (4 * k ^ 5) := by ring
  rw [h1]
  omega

private theorem odd_pow10_mod_eight {n : ℕ} (h : n % 2 = 1) : n ^ 10 % 8 = 1 := by
  have hsq : n ^ 2 % 8 = 1 := odd_sq_mod_eight h
  calc n ^ 10 % 8 = (n ^ 2) ^ 5 % 8 := by rw [← pow_mul]
    _ = (n ^ 2 % 8) ^ 5 % 8 := Nat.pow_mod (n ^ 2) 5 8
    _ = 1 ^ 5 % 8 := by rw [hsq]
    _ = 1 := by decide

private theorem even_pow10_mod_eight {n : ℕ} (h : n % 2 = 0) : n ^ 10 % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k) ^ 10 = 8 * (128 * k ^ 10) := by ring
  rw [h1]
  omega

private theorem sq_mod_eight_cases (n : ℕ) :
    n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h8 : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · left; rw [Nat.pow_mod, h]
  · right; left; rw [Nat.pow_mod, h]
  · right; right; rw [Nat.pow_mod, h]
  · right; left; rw [Nat.pow_mod, h]
  · left; rw [Nat.pow_mod, h]
  · right; left; rw [Nat.pow_mod, h]
  · right; right; rw [Nat.pow_mod, h]
  · right; left; rw [Nat.pow_mod, h]

private theorem mod3_eq_one_of_pow5_mod3 {n : ℕ} (h : n ^ 5 % 3 = 1) : n % 3 = 1 := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · have h5 : n ^ 5 % 3 = 0 := by rw [Nat.pow_mod, h0]
    omega
  · exact h1
  · have h5 : n ^ 5 % 3 = 2 := by rw [Nat.pow_mod, h2]
    omega

private theorem pow5_gt_one_imp_gt_one {x : ℚ} (h : 1 < x ^ 5) : 1 < x := by
  by_contra hle
  have hx1 : x ≤ 1 := le_of_not_gt hle
  by_cases hx0 : x ≤ 0
  · have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx4 : 0 ≤ x ^ 4 := by
      have : x ^ 4 = (x ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_nonneg (x ^ 2)
    have hx5 : x ^ 5 ≤ 0 := by
      have : x ^ 5 = x ^ 4 * x := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hx4 hx0
    linarith
  · have hxpos : 0 ≤ x := le_of_not_ge hx0
    have h2 : x ^ 2 ≤ 1 := by nlinarith
    have h4 : x ^ 4 ≤ 1 := by nlinarith
    have h5 : x ^ 5 ≤ 1 := by nlinarith
    linarith

private theorem pow5_eq_sq_imp_pow2_pow5 {d e : ℕ} (hdpos : 0 < d) (h : d ^ 5 = e ^ 2) :
    ∃ t : ℕ, 0 < t ∧ d = t ^ 2 ∧ e = t ^ 5 := by
  have hd2_dvd : d ^ 2 ∣ e := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← h]
    exact ⟨d, by ring⟩
  obtain ⟨t, ht⟩ := hd2_dvd
  have hd_eq : d = t ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hdpos 4)
    calc d ^ 4 * d = d ^ 5 := by ring
      _ = e ^ 2 := h
      _ = (d ^ 2 * t) ^ 2 := by rw [ht]
      _ = d ^ 4 * t ^ 2 := by ring
  have htpos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at hd_eq
    norm_num at hd_eq
    omega
  have he_eq : e = t ^ 5 := by
    calc e = d ^ 2 * t := ht
      _ = (t ^ 2) ^ 2 * t := by rw [hd_eq]
      _ = t ^ 5 := by ring
  exact ⟨t, htpos, hd_eq, he_eq⟩

private theorem clear_siksek_H2 {x y : ℚ} (heq : y ^ 2 = 3 * (x ^ 5 - 1)) (hy0 : y ≠ 0) :
    (∃ a t c : ℕ, 0 < t ∧ 0 < c ∧ t ^ 2 < a ∧ a.Coprime t ∧ c.Coprime t ∧ a.Coprime c ∧
      ¬ 3 ∣ t ∧ a % 3 = 1 ∧ t ^ 10 + 3 * c ^ 2 = a ^ 5) ∨
    (∃ a t b : ℕ, 0 < t ∧ 0 < b ∧ 3 * t ^ 2 < a ∧ a.Coprime t ∧ b.Coprime t ∧ a.Coprime b ∧
      ¬ 3 ∣ b ∧ a % 3 = 1 ∧ b ^ 2 + 243 * t ^ 10 = a ^ 5) := by
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
  have hx5_gt : 1 < x ^ 5 := by linarith
  have hx_gt : 1 < x := pow5_gt_one_imp_gt_one hx5_gt
  set a : ℕ := x.num.natAbs
  set d : ℕ := x.den
  set b : ℕ := y.num.natAbs
  set e : ℕ := y.den
  have hdpos : 0 < d := x.den_pos
  have hepos : 0 < e := y.den_pos
  have had : a.Coprime d := x.reduced
  have hbe : b.Coprime e := y.reduced
  have hxnum_pos : 0 < x.num := by
    have hq : (0 : ℚ) < (x.num : ℚ) := by
      have h1 : (x.num : ℚ) = x * (d : ℚ) :=
        (div_eq_iff (by exact_mod_cast hdpos.ne')).mp x.num_div_den
      rw [h1]
      exact mul_pos (by linarith) (by exact_mod_cast hdpos)
    exact_mod_cast hq
  have hxnum_eq : x.num = (a : ℤ) := by
    dsimp only [a]
    rw [Int.natCast_natAbs, abs_of_pos hxnum_pos]
  have hxeq : x = (a : ℚ) / (d : ℚ) := by
    calc x = (x.num : ℚ) / (d : ℚ) := x.num_div_den.symm
      _ = ((a : ℤ) : ℚ) / (d : ℚ) := by rw [hxnum_eq]
      _ = (a : ℚ) / (d : ℚ) := by rw [Int.cast_natCast]
  have hd_lt_a : d < a := by
    have hq : (d : ℚ) < (a : ℚ) := by
      have h1 : (1 : ℚ) < (a : ℚ) / (d : ℚ) := by rw [← hxeq]; exact hx_gt
      have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdpos
      have h2 := (lt_div_iff₀ hdQ).mp h1
      linarith
    exact_mod_cast hq
  have hbpos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    have hynum0 : y.num = 0 := Int.natAbs_eq_zero.mp hb0
    have hyz : y = 0 := by
      rw [← y.num_div_den, hynum0]
      simp
    exact hy0 hyz
  have hynum_sq : (y.num : ℚ) ^ 2 = (b : ℚ) ^ 2 := by
    have hZ : y.num ^ 2 = (b : ℤ) ^ 2 := by
      dsimp only [b]
      exact (Int.natAbs_sq y.num).symm
    exact_mod_cast hZ
  have hysq : y ^ 2 = (b : ℚ) ^ 2 / (e : ℚ) ^ 2 := by
    rw [← y.num_div_den, div_pow, hynum_sq]
  have hQeq : (b : ℚ) ^ 2 / (e : ℚ) ^ 2 = 3 * (((a : ℚ) / (d : ℚ)) ^ 5 - 1) := by
    rw [← hysq, ← hxeq]
    exact heq
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have heQ : (e : ℚ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hd5Q : (d : ℚ) ^ 5 ≠ 0 := pow_ne_zero 5 hdQ
  have he2Q : (e : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 heQ
  have hclear : (b : ℚ) ^ 2 * (d : ℚ) ^ 5 + 3 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 =
      3 * (a : ℚ) ^ 5 * (e : ℚ) ^ 2 := by
    have hmul := congrArg (fun z : ℚ => z * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2)) hQeq
    have hlhs : (b : ℚ) ^ 2 / (e : ℚ) ^ 2 * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2) =
        (b : ℚ) ^ 2 * (d : ℚ) ^ 5 := by
      calc (b : ℚ) ^ 2 / (e : ℚ) ^ 2 * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2)
          = (b : ℚ) ^ 2 / (e : ℚ) ^ 2 * (e : ℚ) ^ 2 * (d : ℚ) ^ 5 := by ring
        _ = (b : ℚ) ^ 2 * (d : ℚ) ^ 5 := by rw [div_mul_cancel₀ _ he2Q]
    have hrhs : 3 * (((a : ℚ) / (d : ℚ)) ^ 5 - 1) * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2) =
        3 * (a : ℚ) ^ 5 * (e : ℚ) ^ 2 - 3 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 := by
      rw [div_pow]
      calc 3 * ((a : ℚ) ^ 5 / (d : ℚ) ^ 5 - 1) * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2)
          = 3 * ((a : ℚ) ^ 5 / (d : ℚ) ^ 5 * (d : ℚ) ^ 5) * (e : ℚ) ^ 2 -
            3 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 := by ring
        _ = 3 * (a : ℚ) ^ 5 * (e : ℚ) ^ 2 - 3 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 := by
            rw [div_mul_cancel₀ _ hd5Q]
    rw [hlhs, hrhs] at hmul
    linarith
  have hN : b ^ 2 * d ^ 5 + 3 * d ^ 5 * e ^ 2 = 3 * a ^ 5 * e ^ 2 := by
    exact_mod_cast hclear
  have he2_dvd : e ^ 2 ∣ d ^ 5 := by
    have hsum : e ^ 2 ∣ b ^ 2 * d ^ 5 + 3 * d ^ 5 * e ^ 2 := by
      rw [hN]
      exact ⟨3 * a ^ 5, by ring⟩
    have hprod : e ^ 2 ∣ b ^ 2 * d ^ 5 :=
      (Nat.dvd_add_left (dvd_mul_left (e ^ 2) (3 * d ^ 5))).mp hsum
    have hcop : (e ^ 2).Coprime (b ^ 2) := (hbe.symm.pow_left 2).pow_right 2
    exact hcop.dvd_of_dvd_mul_left hprod
  have hd5_dvd : d ^ 5 ∣ 3 * e ^ 2 := by
    have hsum : d ^ 5 ∣ a ^ 5 * (3 * e ^ 2) := by
      have h1 : a ^ 5 * (3 * e ^ 2) = d ^ 5 * (b ^ 2 + 3 * e ^ 2) := by
        calc a ^ 5 * (3 * e ^ 2) = 3 * a ^ 5 * e ^ 2 := by ring
          _ = b ^ 2 * d ^ 5 + 3 * d ^ 5 * e ^ 2 := hN.symm
          _ = d ^ 5 * (b ^ 2 + 3 * e ^ 2) := by ring
      exact ⟨b ^ 2 + 3 * e ^ 2, h1⟩
    have hcop : (d ^ 5).Coprime (a ^ 5) := (had.symm.pow_left 5).pow_right 5
    exact hcop.dvd_of_dvd_mul_left hsum
  obtain ⟨k, hk⟩ := he2_dvd
  obtain ⟨m, hm⟩ := hd5_dvd
  have hkm : k * m = 3 := by
    apply Nat.mul_left_cancel (pow_pos hepos 2)
    calc e ^ 2 * (k * m) = (e ^ 2 * k) * m := by ring
      _ = d ^ 5 * m := by rw [← hk]
      _ = 3 * e ^ 2 := hm.symm
      _ = e ^ 2 * 3 := by ring
  have hk13 : k = 1 ∨ k = 3 := by
    have hm_ne : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hkm; omega
    have hk_le : k ≤ 3 := by
      have h1 : k * 1 ≤ k * m := Nat.mul_le_mul_left k (Nat.pos_of_ne_zero hm_ne)
      omega
    interval_cases k
    · norm_num at hkm
    · left; rfl
    · omega
    · right; rfl
  rcases hk13 with rfl | rfl
  · left
    have hd5_eq : d ^ 5 = e ^ 2 := by simpa using hk
    obtain ⟨t, htpos, hd_eq, he_eq⟩ := pow5_eq_sq_imp_pow2_pow5 hdpos hd5_eq
    have hmain : b ^ 2 + 3 * t ^ 10 = 3 * a ^ 5 := by
      have h1 : b ^ 2 + 3 * d ^ 5 = 3 * a ^ 5 := by
        apply Nat.mul_right_cancel (pow_pos hdpos 5)
        calc (b ^ 2 + 3 * d ^ 5) * d ^ 5 = b ^ 2 * d ^ 5 + 3 * d ^ 5 * d ^ 5 := by ring
          _ = b ^ 2 * d ^ 5 + 3 * d ^ 5 * e ^ 2 := by rw [hd5_eq]
          _ = 3 * a ^ 5 * e ^ 2 := hN
          _ = 3 * a ^ 5 * d ^ 5 := by rw [← hd5_eq]
      rw [hd_eq] at h1
      calc b ^ 2 + 3 * t ^ 10 = b ^ 2 + 3 * (t ^ 2) ^ 5 := by ring
        _ = 3 * a ^ 5 := h1
    have h3b2 : 3 ∣ b ^ 2 := by
      have hsum : 3 ∣ b ^ 2 + 3 * t ^ 10 := by rw [hmain]; exact ⟨a ^ 5, by ring⟩
      exact (Nat.dvd_add_left (dvd_mul_right 3 (t ^ 10))).mp hsum
    obtain ⟨c, hc⟩ := Nat.prime_three.dvd_of_dvd_pow h3b2
    have hcpos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc
      omega
    have heq_nat : t ^ 10 + 3 * c ^ 2 = a ^ 5 := by
      have h1 : 3 * (t ^ 10 + 3 * c ^ 2) = 3 * a ^ 5 := by
        calc 3 * (t ^ 10 + 3 * c ^ 2) = (3 * c) ^ 2 + 3 * t ^ 10 := by ring
          _ = b ^ 2 + 3 * t ^ 10 := by rw [← hc]
          _ = 3 * a ^ 5 := hmain
      omega
    have hat : a.Coprime t := by
      rw [hd_eq] at had
      exact had.coprime_dvd_right (dvd_pow_self t (by decide : 2 ≠ 0))
    have hct : c.Coprime t := by
      rw [hc, he_eq] at hbe
      exact (hbe.coprime_dvd_left ⟨3, by ring⟩).coprime_dvd_right (dvd_pow_self t (by decide : 5 ≠ 0))
    have hac : a.Coprime c := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpa hpc
      have hpt10 : p ∣ t ^ 10 := by
        have hsum : p ∣ t ^ 10 + 3 * c ^ 2 := by rw [heq_nat]; exact dvd_pow hpa (by decide : 5 ≠ 0)
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hpc (by decide : 2 ≠ 0)) 3)).mp hsum
      have hpt : p ∣ t := hp.dvd_of_dvd_pow hpt10
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hat.gcd_eq_one ▸ Nat.dvd_gcd hpa hpt))
    have h3t : ¬ 3 ∣ t := by
      intro h3
      have h3e : 3 ∣ e := by rw [he_eq]; exact dvd_pow h3 (by decide : 5 ≠ 0)
      have h3b : 3 ∣ b := ⟨c, hc⟩
      have hg := Nat.dvd_gcd h3b h3e
      rw [hbe.gcd_eq_one] at hg
      omega
    have ha3 : a % 3 = 1 := by
      have ht3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
      have ht10 : t ^ 10 % 3 = 1 := by
        rcases ht3 with h1 | h2
        · rw [Nat.pow_mod, h1]
        · rw [Nat.pow_mod, h2]
      have ha5 : a ^ 5 % 3 = 1 := by omega
      exact mod3_eq_one_of_pow5_mod3 ha5
    exact ⟨a, t, c, htpos, hcpos, by rw [← hd_eq]; exact hd_lt_a, hat, hct, hac, h3t, ha3, heq_nat⟩
  · right
    have hd5_eq : d ^ 5 = 3 * e ^ 2 := by linarith only [hk]
    have h3d : 3 ∣ d := Nat.prime_three.dvd_of_dvd_pow ⟨e ^ 2, hd5_eq⟩
    obtain ⟨d', hd'⟩ := h3d
    have hd'pos : 0 < d' := by
      by_contra h0
      have hd'0 : d' = 0 := by omega
      rw [hd'0, mul_zero] at hd'
      omega
    have he2_eq : 81 * d' ^ 5 = e ^ 2 := by
      have h1 : 3 * (81 * d' ^ 5) = 3 * e ^ 2 := by
        calc 3 * (81 * d' ^ 5) = (3 * d') ^ 5 := by ring
          _ = d ^ 5 := by rw [← hd']
          _ = 3 * e ^ 2 := hd5_eq
      omega
    have h9e : 9 ∣ e := by
      apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      rw [← he2_eq]
      exact ⟨d' ^ 5, by ring⟩
    obtain ⟨e', he'⟩ := h9e
    have hd'5_eq : d' ^ 5 = e' ^ 2 := by
      have h1 : 81 * d' ^ 5 = 81 * e' ^ 2 := by
        calc 81 * d' ^ 5 = e ^ 2 := he2_eq
          _ = (9 * e') ^ 2 := by rw [he']
          _ = 81 * e' ^ 2 := by ring
      omega
    obtain ⟨t, htpos, hd'_eq, he'_eq⟩ := pow5_eq_sq_imp_pow2_pow5 hd'pos hd'5_eq
    have hd_eq : d = 3 * t ^ 2 := by rw [hd', hd'_eq]
    have he_eq : e = 9 * t ^ 5 := by rw [he', he'_eq]
    have heq_nat : b ^ 2 + 243 * t ^ 10 = a ^ 5 := by
      have h1 : b ^ 2 + d ^ 5 = a ^ 5 := by
        apply Nat.mul_right_cancel (Nat.mul_pos (by decide : 0 < 3) (pow_pos hepos 2))
        calc (b ^ 2 + d ^ 5) * (3 * e ^ 2) = b ^ 2 * (3 * e ^ 2) + 3 * d ^ 5 * e ^ 2 := by ring
          _ = b ^ 2 * d ^ 5 + 3 * d ^ 5 * e ^ 2 := by rw [← hd5_eq]
          _ = 3 * a ^ 5 * e ^ 2 := hN
          _ = a ^ 5 * (3 * e ^ 2) := by ring
      rw [hd_eq] at h1
      calc b ^ 2 + 243 * t ^ 10 = b ^ 2 + (3 * t ^ 2) ^ 5 := by ring
        _ = a ^ 5 := h1
    have hat : a.Coprime t := by
      rw [hd_eq] at had
      exact had.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self t (by decide : 2 ≠ 0)) 3)
    have hbt : b.Coprime t := by
      rw [he_eq] at hbe
      exact hbe.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self t (by decide : 5 ≠ 0)) 9)
    have hab : a.Coprime b := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpa hpb
      have hp3t : p ∣ 243 * t ^ 10 := by
        have hsum : p ∣ b ^ 2 + 243 * t ^ 10 := by rw [heq_nat]; exact dvd_pow hpa (by decide : 5 ≠ 0)
        exact (Nat.dvd_add_right (dvd_pow hpb (by decide : 2 ≠ 0))).mp hsum
      rcases hp.dvd_mul.mp hp3t with hp243 | hpt10
      · have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow (by rwa [show (243 : ℕ) = 3 ^ 5 by decide] at hp243)
        have hpd : p ∣ d := by rw [hd_eq]; exact dvd_mul_of_dvd_left hp3 (t ^ 2)
        exact hp.ne_one (Nat.eq_one_of_dvd_one (had.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd))
      · have hpt : p ∣ t := hp.dvd_of_dvd_pow hpt10
        exact hp.ne_one (Nat.eq_one_of_dvd_one (hat.gcd_eq_one ▸ Nat.dvd_gcd hpa hpt))
    have h3b : ¬ 3 ∣ b := by
      intro h3
      have h3e : 3 ∣ e := by rw [he_eq]; exact ⟨3 * t ^ 5, by ring⟩
      have hg := Nat.dvd_gcd h3 h3e
      rw [hbe.gcd_eq_one] at hg
      omega
    have ha3 : a % 3 = 1 := by
      have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by omega
      have hb2 : b ^ 2 % 3 = 1 := by
        rcases hb3 with h1 | h2
        · rw [Nat.pow_mod, h1]
        · rw [Nat.pow_mod, h2]
      have ha5 : a ^ 5 % 3 = 1 := by omega
      exact mod3_eq_one_of_pow5_mod3 ha5
    exact ⟨a, t, b, htpos, hbpos, by rw [← hd_eq]; exact hd_lt_a, hat, hbt, hab, h3b, ha3, heq_nat⟩

/-- Unramified denominator branch (`3 ∤ x.den`), `t` even and `c` odd, forcing `a % 24 = 19`
and every prime factor of `a` congruent to `1 (mod 6)`. -/
def H1 : Prop :=
  ∀ a t c : ℕ, 0 < t → 0 < c → t ^ 2 < a → 19 ≤ a →
    a.Coprime t → c.Coprime t → a.Coprime c → ¬ 3 ∣ t →
    a % 24 = 19 → t % 2 = 0 → c % 2 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    t ^ 10 + 3 * c ^ 2 ≠ a ^ 5

/-- Unramified denominator branch (`3 ∤ x.den`), `t` odd and `c` even, forcing `a % 12 = 1`,
`13 ≤ a`, and every prime factor of `a` congruent to `1 (mod 6)`. -/
def H2 : Prop :=
  ∀ a t c : ℕ, 0 < t → 0 < c → t ^ 2 < a → 13 ≤ a →
    a.Coprime t → c.Coprime t → a.Coprime c → ¬ 3 ∣ t →
    a % 12 = 1 → t % 2 = 1 → c % 2 = 0 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    t ^ 10 + 3 * c ^ 2 ≠ a ^ 5

/-- Ramified denominator branch (`3 ∣ x.den`), `t` even and `b` odd, forcing `a % 24 = 1`,
`49 ≤ a`, and every prime factor of `a` congruent to `1 (mod 6)`. -/
def H3 : Prop :=
  ∀ a t b : ℕ, 0 < t → 0 < b → 3 * t ^ 2 < a → 49 ≤ a →
    a.Coprime t → b.Coprime t → a.Coprime b → ¬ 3 ∣ b →
    a % 24 = 1 → t % 2 = 0 → b % 2 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    b ^ 2 + 243 * t ^ 10 ≠ a ^ 5

/-- Ramified denominator branch (`3 ∣ x.den`), `t` odd and `b` even, forcing `a % 12 = 7`,
`7 ≤ a`, and every prime factor of `a` congruent to `1 (mod 6)`. -/
def H4 : Prop :=
  ∀ a t b : ℕ, 0 < t → 0 < b → 3 * t ^ 2 < a → 7 ≤ a →
    a.Coprime t → b.Coprime t → a.Coprime b → ¬ 3 ∣ b →
    a % 12 = 7 → t % 2 = 1 → b % 2 = 0 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    b ^ 2 + 243 * t ^ 10 ≠ a ^ 5

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 x y heq
  by_contra hy0
  rcases clear_siksek_H2 heq hy0 with
    ⟨a, t, c, htpos, hcpos, hta, hat, hct, hac, h3t, ha3, hnat⟩ |
    ⟨a, t, b, htpos, hbpos, hta, hat, hbt, hab, h3b, ha3, hnat⟩
  · have ha_odd : a % 2 = 1 := by
      by_contra h
      have ha0 : a % 2 = 0 := by omega
      have ht1 : t % 2 = 1 := by
        by_contra ht0
        have hg := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ t by omega)
        rw [hat.gcd_eq_one] at hg
        omega
      have ha5 : a ^ 5 % 8 = 0 := even_pow5_mod_eight ha0
      have ht10 : t ^ 10 % 8 = 1 := odd_pow10_mod_eight ht1
      rcases sq_mod_eight_cases c with hc0 | hc1 | hc4 <;> omega
    have ha_primes : ∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1 := by
      intro p hp hpa
      have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hpa
        omega
      have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hpa
        omega
      have hpc : ¬ p ∣ c := by
        intro hpc
        exact hp.ne_one (Nat.eq_one_of_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa hpc))
      have hdvd : p ∣ (t ^ 5) ^ 2 + 3 * c ^ 2 := by
        have hsq : (t ^ 5) ^ 2 + 3 * c ^ 2 = a ^ 5 := by
          calc (t ^ 5) ^ 2 + 3 * c ^ 2 = t ^ 10 + 3 * c ^ 2 := by ring
            _ = a ^ 5 := hnat
        rw [hsq]
        exact dvd_pow hpa (by decide : 5 ≠ 0)
      exact prime_mod_six_of_dvd_sq_add_three_sq hp hp2 hp3 hpc hdvd
    have ha5_mod8 : a ^ 5 % 8 = a % 8 := odd_pow5_mod_eight ha_odd
    have ht_par : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases ht_par with ht0 | ht1
    · have hc1 : c % 2 = 1 := by
        by_contra hc0
        have hg := Nat.dvd_gcd (show 2 ∣ c by omega) (show 2 ∣ t by omega)
        rw [hct.gcd_eq_one] at hg
        omega
      have ht10 : t ^ 10 % 8 = 0 := even_pow10_mod_eight ht0
      have hc2 : c ^ 2 % 8 = 1 := odd_sq_mod_eight hc1
      have ha24 : a % 24 = 19 := by omega
      exact h1 a t c htpos hcpos hta (by omega) hat hct hac h3t ha24 ht0 hc1 ha_primes hnat
    · have hc0 : c % 2 = 0 := by
        by_contra hc1
        have ht10 : t ^ 10 % 8 = 1 := odd_pow10_mod_eight ht1
        have hc2 : c ^ 2 % 8 = 1 := odd_sq_mod_eight (by omega)
        omega
      have ht10 : t ^ 10 % 8 = 1 := odd_pow10_mod_eight ht1
      have hc2 : c ^ 2 % 4 = 0 := even_sq_mod_four hc0
      have ha12 : a % 12 = 1 := by omega
      have ha13 : 13 ≤ a := by
        have ht2 : 1 ≤ t ^ 2 := by
          have : 1 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega : 1 ≤ t) 2
          simpa using this
        omega
      exact h2 a t c htpos hcpos hta ha13 hat hct hac h3t ha12 ht1 hc0 ha_primes hnat
  · have ha_odd : a % 2 = 1 := by
      by_contra h
      have ha0 : a % 2 = 0 := by omega
      have ht1 : t % 2 = 1 := by
        by_contra ht0
        have hg := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ t by omega)
        rw [hat.gcd_eq_one] at hg
        omega
      have ha5 : a ^ 5 % 8 = 0 := even_pow5_mod_eight ha0
      have ht10 : t ^ 10 % 8 = 1 := odd_pow10_mod_eight ht1
      rcases sq_mod_eight_cases b with hb0 | hb1 | hb4 <;> omega
    have ha_primes : ∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1 := by
      intro p hp hpa
      have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hpa
        omega
      have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hpa
        omega
      have hp9t : ¬ p ∣ 9 * t ^ 5 := by
        intro h9t
        rcases hp.dvd_mul.mp h9t with hp9 | hpt5
        · have hp3' : p ∣ 3 := hp.dvd_of_dvd_pow (by rwa [show (9 : ℕ) = 3 ^ 2 by decide] at hp9)
          rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3' with h1' | h3'
          · exact hp.ne_one h1'
          · exact hp3 h3'
        · have hpt : p ∣ t := hp.dvd_of_dvd_pow hpt5
          exact hp.ne_one (Nat.eq_one_of_dvd_one (hat.gcd_eq_one ▸ Nat.dvd_gcd hpa hpt))
      have hdvd : p ∣ b ^ 2 + 3 * (9 * t ^ 5) ^ 2 := by
        have hsq : b ^ 2 + 3 * (9 * t ^ 5) ^ 2 = a ^ 5 := by
          calc b ^ 2 + 3 * (9 * t ^ 5) ^ 2 = b ^ 2 + 243 * t ^ 10 := by ring
            _ = a ^ 5 := hnat
        rw [hsq]
        exact dvd_pow hpa (by decide : 5 ≠ 0)
      exact prime_mod_six_of_dvd_sq_add_three_sq hp hp2 hp3 hp9t hdvd
    have ha5_mod8 : a ^ 5 % 8 = a % 8 := odd_pow5_mod_eight ha_odd
    have ht_par : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases ht_par with ht0 | ht1
    · have hb1 : b % 2 = 1 := by
        by_contra hb0
        have hg := Nat.dvd_gcd (show 2 ∣ b by omega) (show 2 ∣ t by omega)
        rw [hbt.gcd_eq_one] at hg
        omega
      have ht10 : t ^ 10 % 8 = 0 := even_pow10_mod_eight ht0
      have hb2 : b ^ 2 % 8 = 1 := odd_sq_mod_eight hb1
      have ha24 : a % 24 = 1 := by omega
      have ha_ne25 : a ≠ 25 := by
        rintro rfl
        have h5 := ha_primes 5 (by decide) (by decide)
        omega
      have ht2 : 4 ≤ t ^ 2 := by
        have : 2 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ t) 2
        simpa using this
      exact h3 a t b htpos hbpos hta (by omega) hat hbt hab h3b ha24 ht0 hb1 ha_primes hnat
    · have hb0 : b % 2 = 0 := by
        by_contra hb1
        have ht10 : t ^ 10 % 8 = 1 := odd_pow10_mod_eight ht1
        have hb2 : b ^ 2 % 8 = 1 := odd_sq_mod_eight (by omega)
        omega
      have ht10 : t ^ 10 % 8 = 1 := odd_pow10_mod_eight ht1
      have hb2 : b ^ 2 % 4 = 0 := even_sq_mod_four hb0
      have ha12 : a % 12 = 7 := by omega
      exact h4 a t b htpos hbpos hta (by omega) hat hbt hab h3b ha12 ht1 hb0 ha_primes hnat

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
