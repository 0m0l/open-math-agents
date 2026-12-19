import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1
-- of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H3.R1.H1.R1.H3
-- Credit: @njridings
-- Clears rational denominators on Siksek's genus-2 curve y^2 = x^5 - 3^7 completely over N:
-- proves x > 0, unique denominator scaling x.den = t^2 and y.den = t^5 giving
-- b^2 + 2187 * t^10 = a^5 with a.Coprime t, b.Coprime t, 0 < b, exact 3-adic valuation
-- elimination of 3 | a (so 3 nmid a, 3 nmid b, a % 3 = 1, a.Coprime b), mod-8 parity
-- elimination of even a, and order-3 cyclotomic prime-support descent forcing p % 6 = 1 for
-- every prime p | a. Splits into two disjoint primitive N walls:
--   H1: t even, b odd  (a % 24 = 1, 49 <= a)
--   H2: t odd,  b even (a % 12 = 7,  7 <= a)

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1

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

private theorem dvd_27_of_dvd_243_sq {b : ℕ} (h : 243 ∣ b ^ 2) : 27 ∣ b := by
  have h3 : 3 ∣ b := Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by decide : 3 ∣ 243) h)
  obtain ⟨b1, hb1⟩ := h3
  have h27 : 27 ∣ b1 ^ 2 := by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [hb1] at hm
    have hsq : (3 * b1) ^ 2 = 9 * b1 ^ 2 := by ring
    omega
  have h3b1 : 3 ∣ b1 := Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by decide : 3 ∣ 27) h27)
  obtain ⟨b2, hb2⟩ := h3b1
  have h3b2sq : 3 ∣ b2 ^ 2 := by
    obtain ⟨m, hm⟩ := h27
    refine ⟨m, ?_⟩
    rw [hb2] at hm
    have hsq : (3 * b2) ^ 2 = 9 * b2 ^ 2 := by ring
    omega
  obtain ⟨b3, hb3⟩ := Nat.prime_three.dvd_of_dvd_pow h3b2sq
  exact ⟨b3, by rw [hb1, hb2, hb3]; ring⟩

private theorem dvd_81_of_dvd_2187_sq {b : ℕ} (h : 2187 ∣ b ^ 2) : 81 ∣ b := by
  have h27 : 27 ∣ b := dvd_27_of_dvd_243_sq (dvd_trans (by decide : 243 ∣ 2187) h)
  obtain ⟨b3, hb3⟩ := h27
  have h3sq : 3 ∣ b3 ^ 2 := by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [hb3] at hm
    have hsq : (27 * b3) ^ 2 = 729 * b3 ^ 2 := by ring
    omega
  obtain ⟨b4, hb4⟩ := Nat.prime_three.dvd_of_dvd_pow h3sq
  exact ⟨b4, by rw [hb3, hb4]; ring⟩

private theorem clear_siksek_H3 {x y : ℚ} (heq : y ^ 2 = x ^ 5 - 3 ^ 7) :
    ∃ a t b : ℕ, 0 < t ∧ 0 < b ∧ a.Coprime t ∧ b.Coprime t ∧ a.Coprime b ∧
      ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧ a % 3 = 1 ∧ b ^ 2 + 2187 * t ^ 10 = a ^ 5 := by
  have hx5_pos : 0 < x ^ 5 := by
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h37 : (0 : ℚ) < 3 ^ 7 := by norm_num
    linarith
  have hx_pos : 0 < x := by
    by_contra hle
    have hx0 : x ≤ 0 := le_of_not_gt hle
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx4 : 0 ≤ x ^ 4 := by
      have : x ^ 4 = (x ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_nonneg (x ^ 2)
    have hx5 : x ^ 5 ≤ 0 := by
      have : x ^ 5 = x ^ 4 * x := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hx4 hx0
    linarith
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
      exact mul_pos hx_pos (by exact_mod_cast hdpos)
    exact_mod_cast hq
  have hxnum_eq : x.num = (a : ℤ) := by
    dsimp only [a]
    rw [Int.natCast_natAbs, abs_of_pos hxnum_pos]
  have hxeq : x = (a : ℚ) / (d : ℚ) := by
    calc x = (x.num : ℚ) / (d : ℚ) := x.num_div_den.symm
      _ = ((a : ℤ) : ℚ) / (d : ℚ) := by rw [hxnum_eq]
      _ = (a : ℚ) / (d : ℚ) := by rw [Int.cast_natCast]
  have hynum_sq : (y.num : ℚ) ^ 2 = (b : ℚ) ^ 2 := by
    have hZ : y.num ^ 2 = (b : ℤ) ^ 2 := by
      dsimp only [b]
      exact (Int.natAbs_sq y.num).symm
    exact_mod_cast hZ
  have hysq : y ^ 2 = (b : ℚ) ^ 2 / (e : ℚ) ^ 2 := by
    rw [← y.num_div_den, div_pow, hynum_sq]
  have hQeq : (b : ℚ) ^ 2 / (e : ℚ) ^ 2 = ((a : ℚ) / (d : ℚ)) ^ 5 - 3 ^ 7 := by
    rw [← hysq, ← hxeq]
    exact heq
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have heQ : (e : ℚ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hd5Q : (d : ℚ) ^ 5 ≠ 0 := pow_ne_zero 5 hdQ
  have he2Q : (e : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 heQ
  have hclear : (b : ℚ) ^ 2 * (d : ℚ) ^ 5 + 2187 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 =
      (a : ℚ) ^ 5 * (e : ℚ) ^ 2 := by
    have hmul := congrArg (fun z : ℚ => z * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2)) hQeq
    have hlhs : (b : ℚ) ^ 2 / (e : ℚ) ^ 2 * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2) =
        (b : ℚ) ^ 2 * (d : ℚ) ^ 5 := by
      calc (b : ℚ) ^ 2 / (e : ℚ) ^ 2 * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2)
          = (b : ℚ) ^ 2 / (e : ℚ) ^ 2 * (e : ℚ) ^ 2 * (d : ℚ) ^ 5 := by ring
        _ = (b : ℚ) ^ 2 * (d : ℚ) ^ 5 := by rw [div_mul_cancel₀ _ he2Q]
    have hrhs : (((a : ℚ) / (d : ℚ)) ^ 5 - 3 ^ 7) * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2) =
        (a : ℚ) ^ 5 * (e : ℚ) ^ 2 - 2187 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 := by
      rw [div_pow]
      calc ((a : ℚ) ^ 5 / (d : ℚ) ^ 5 - 3 ^ 7) * ((d : ℚ) ^ 5 * (e : ℚ) ^ 2)
          = (a : ℚ) ^ 5 / (d : ℚ) ^ 5 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 -
            2187 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 := by ring
        _ = (a : ℚ) ^ 5 * (e : ℚ) ^ 2 - 2187 * (d : ℚ) ^ 5 * (e : ℚ) ^ 2 := by
            rw [div_mul_cancel₀ _ hd5Q]
    rw [hlhs, hrhs] at hmul
    linarith
  have hN : b ^ 2 * d ^ 5 + 2187 * d ^ 5 * e ^ 2 = a ^ 5 * e ^ 2 := by
    exact_mod_cast hclear
  have he2_dvd : e ^ 2 ∣ d ^ 5 := by
    have hsum : e ^ 2 ∣ b ^ 2 * d ^ 5 + 2187 * d ^ 5 * e ^ 2 := by
      rw [hN]
      exact ⟨a ^ 5, by ring⟩
    have hprod : e ^ 2 ∣ b ^ 2 * d ^ 5 :=
      (Nat.dvd_add_left (dvd_mul_left (e ^ 2) (2187 * d ^ 5))).mp hsum
    have hcop : (e ^ 2).Coprime (b ^ 2) := (hbe.symm.pow_left 2).pow_right 2
    exact hcop.dvd_of_dvd_mul_left hprod
  have hd5_dvd : d ^ 5 ∣ e ^ 2 := by
    have hsum : d ^ 5 ∣ a ^ 5 * e ^ 2 := by
      rw [← hN]
      exact ⟨b ^ 2 + 2187 * e ^ 2, by ring⟩
    have hcop : (d ^ 5).Coprime (a ^ 5) := (had.symm.pow_left 5).pow_right 5
    exact hcop.dvd_of_dvd_mul_left hsum
  have hd5_eq : d ^ 5 = e ^ 2 := Nat.dvd_antisymm hd5_dvd he2_dvd
  have hd2_dvd : d ^ 2 ∣ e := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← hd5_eq]
    exact ⟨d, by ring⟩
  obtain ⟨t, ht⟩ := hd2_dvd
  have hd_eq : d = t ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hdpos 4)
    calc d ^ 4 * d = d ^ 5 := by ring
      _ = e ^ 2 := hd5_eq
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
  have hnat : b ^ 2 + 2187 * t ^ 10 = a ^ 5 := by
    have h1 : b ^ 2 + 2187 * d ^ 5 = a ^ 5 := by
      apply Nat.mul_right_cancel (pow_pos hdpos 5)
      calc (b ^ 2 + 2187 * d ^ 5) * d ^ 5 = b ^ 2 * d ^ 5 + 2187 * d ^ 5 * d ^ 5 := by ring
        _ = b ^ 2 * d ^ 5 + 2187 * d ^ 5 * e ^ 2 := by rw [hd5_eq]
        _ = a ^ 5 * e ^ 2 := hN
        _ = a ^ 5 * d ^ 5 := by rw [← hd5_eq]
    rw [hd_eq] at h1
    calc b ^ 2 + 2187 * t ^ 10 = b ^ 2 + 2187 * (t ^ 2) ^ 5 := by ring
      _ = a ^ 5 := h1
  have hat : a.Coprime t := by
    rw [hd_eq] at had
    exact had.coprime_dvd_right (dvd_pow_self t (by decide : 2 ≠ 0))
  have hbt : b.Coprime t := by
    rw [he_eq] at hbe
    exact hbe.coprime_dvd_right (dvd_pow_self t (by decide : 5 ≠ 0))
  have hbpos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hnat
    have ha5 : 2187 * t ^ 10 = a ^ 5 := by simpa using hnat
    have ht1 : t = 1 := by
      have ht10_dvd : t ^ 10 ∣ a ^ 5 := ⟨2187, by rw [← ha5]; ring⟩
      have hcop : (t ^ 10).Coprime (a ^ 5) := (hat.symm.pow_left 10).pow_right 5
      have ht10_eq : t ^ 10 = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) ht10_dvd)
      by_contra hne
      have ht2 : 2 ≤ t := by omega
      have h210 : 2 ^ 10 ≤ t ^ 10 := Nat.pow_le_pow_left ht2 10
      norm_num at h210
      omega
    rw [ht1] at ha5
    norm_num at ha5
    by_cases ha4 : a ≤ 4
    · have hle : a ^ 5 ≤ 4 ^ 5 := Nat.pow_le_pow_left ha4 5
      norm_num at hle
      omega
    · have hge : 5 ^ 5 ≤ a ^ 5 := Nat.pow_le_pow_left (by omega : 5 ≤ a) 5
      norm_num at hge
      omega
  have h3a : ¬ 3 ∣ a := by
    intro h3a
    have h3t : ¬ 3 ∣ t := by
      intro h3t
      have hg := Nat.dvd_gcd h3a h3t
      rw [hat.gcd_eq_one] at hg
      omega
    obtain ⟨a1, ha1⟩ := h3a
    by_cases h3a1 : 3 ∣ a1
    · obtain ⟨a2, ha2⟩ := h3a1
      have ha9 : a = 9 * a2 := by rw [ha1, ha2]; ring
      have h2187_b2 : 2187 ∣ b ^ 2 := by
        have hsum : 2187 ∣ b ^ 2 + 2187 * t ^ 10 := by
          rw [hnat, ha9]
          exact ⟨27 * a2 ^ 5, by ring⟩
        exact (Nat.dvd_add_left (dvd_mul_right 2187 (t ^ 10))).mp hsum
      obtain ⟨b4, hb4⟩ := dvd_81_of_dvd_2187_sq h2187_b2
      have h6561_t : 6561 ∣ 2187 * t ^ 10 := by
        have hsum : 6561 ∣ b ^ 2 + 2187 * t ^ 10 := by
          rw [hnat, ha9]
          exact ⟨9 * a2 ^ 5, by ring⟩
        have hb6561 : 6561 ∣ b ^ 2 := by rw [hb4]; exact ⟨b4 ^ 2, by ring⟩
        exact (Nat.dvd_add_right hb6561).mp hsum
      obtain ⟨m, hm⟩ := h6561_t
      have h3t10 : 3 ∣ t ^ 10 := ⟨m, by omega⟩
      exact h3t (Nat.prime_three.dvd_of_dvd_pow h3t10)
    · have h243_b2 : 243 ∣ b ^ 2 := by
        have hsum : 243 ∣ b ^ 2 + 2187 * t ^ 10 := by
          rw [hnat, ha1]
          exact ⟨a1 ^ 5, by ring⟩
        exact (Nat.dvd_add_left ⟨9 * t ^ 10, by ring⟩).mp hsum
      obtain ⟨b3, hb3⟩ := dvd_27_of_dvd_243_sq h243_b2
      have h729_a1 : 729 ∣ 243 * a1 ^ 5 := by
        have h1 : 243 * a1 ^ 5 = b ^ 2 + 2187 * t ^ 10 := by
          calc 243 * a1 ^ 5 = (3 * a1) ^ 5 := by ring
            _ = a ^ 5 := by rw [← ha1]
            _ = b ^ 2 + 2187 * t ^ 10 := hnat.symm
        rw [h1, hb3]
        exact ⟨b3 ^ 2 + 3 * t ^ 10, by ring⟩
      obtain ⟨m, hm⟩ := h729_a1
      have h3a1_5 : 3 ∣ a1 ^ 5 := ⟨m, by omega⟩
      exact h3a1 (Nat.prime_three.dvd_of_dvd_pow h3a1_5)
  have h3b : ¬ 3 ∣ b := by
    intro h3b
    have h3a5 : 3 ∣ a ^ 5 := by
      rw [← hnat]
      exact dvd_add (dvd_pow h3b (by decide : 2 ≠ 0)) ⟨729 * t ^ 10, by ring⟩
    exact h3a (Nat.prime_three.dvd_of_dvd_pow h3a5)
  have ha3 : a % 3 = 1 := by
    have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hb2 : b ^ 2 % 3 = 1 := by
      rcases hb3 with h1 | h2
      · rw [Nat.pow_mod, h1]
      · rw [Nat.pow_mod, h2]
    have ha5 : a ^ 5 % 3 = 1 := by omega
    exact mod3_eq_one_of_pow5_mod3 ha5
  have hab : a.Coprime b := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpa hpb
    have hp3t : p ∣ 2187 * t ^ 10 := by
      have hsum : p ∣ b ^ 2 + 2187 * t ^ 10 := by rw [hnat]; exact dvd_pow hpa (by decide : 5 ≠ 0)
      exact (Nat.dvd_add_right (dvd_pow hpb (by decide : 2 ≠ 0))).mp hsum
    rcases hp.dvd_mul.mp hp3t with hp2187 | hpt10
    · have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow (by rwa [show (2187 : ℕ) = 3 ^ 7 by decide] at hp2187)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 with h1' | h3'
      · exact hp.ne_one h1'
      · subst h3'
        exact h3a hpa
    · have hpt : p ∣ t := hp.dvd_of_dvd_pow hpt10
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hat.gcd_eq_one ▸ Nat.dvd_gcd hpa hpt))
  exact ⟨a, t, b, htpos, hbpos, hat, hbt, hab, h3a, h3b, ha3, hnat⟩

/-- Even-denominator wall (`2 ∣ t`, `b` odd): forces `a % 24 = 1`, `49 ≤ a`, pairwise coprimality,
and every prime factor of `a` congruent to `1 (mod 6)`. -/
def H1 : Prop :=
  ∀ a t b : ℕ, 0 < t → 0 < b → 49 ≤ a →
    a.Coprime t → b.Coprime t → a.Coprime b → ¬ 3 ∣ b →
    a % 24 = 1 → t % 2 = 0 → b % 2 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    b ^ 2 + 2187 * t ^ 10 ≠ a ^ 5

/-- Odd-denominator wall (`t` odd, `2 ∣ b`): forces `a % 12 = 7`, `7 ≤ a`, pairwise coprimality,
and every prime factor of `a` congruent to `1 (mod 6)`. -/
def H2 : Prop :=
  ∀ a t b : ℕ, 0 < t → 0 < b → 7 ≤ a →
    a.Coprime t → b.Coprime t → a.Coprime b → ¬ 3 ∣ b →
    a % 12 = 7 → t % 2 = 1 → b % 2 = 0 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    b ^ 2 + 2187 * t ^ 10 ≠ a ^ 5

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 x y heq
  obtain ⟨a, t, b, htpos, hbpos, hat, hbt, hab, h3a, h3b, ha3, hnat⟩ := clear_siksek_H3 heq
  have ha_odd : a % 2 = 1 := by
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
      exact h3a hpa
    have hp27t : ¬ p ∣ 27 * t ^ 5 := by
      intro h27t
      rcases hp.dvd_mul.mp h27t with hp27 | hpt5
      · have hp3' : p ∣ 3 := hp.dvd_of_dvd_pow (by rwa [show (27 : ℕ) = 3 ^ 3 by decide] at hp27)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3' with h1' | h3'
        · exact hp.ne_one h1'
        · exact hp3 h3'
      · have hpt : p ∣ t := hp.dvd_of_dvd_pow hpt5
        exact hp.ne_one (Nat.eq_one_of_dvd_one (hat.gcd_eq_one ▸ Nat.dvd_gcd hpa hpt))
    have hdvd : p ∣ b ^ 2 + 3 * (27 * t ^ 5) ^ 2 := by
      have hsq : b ^ 2 + 3 * (27 * t ^ 5) ^ 2 = a ^ 5 := by
        calc b ^ 2 + 3 * (27 * t ^ 5) ^ 2 = b ^ 2 + 2187 * t ^ 10 := by ring
          _ = a ^ 5 := hnat
      rw [hsq]
      exact dvd_pow hpa (by decide : 5 ≠ 0)
    exact prime_mod_six_of_dvd_sq_add_three_sq hp hp2 hp3 hp27t hdvd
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
    have ha_gt18 : 18 < a := by
      by_contra hle
      have ha18 : a ≤ 18 := by omega
      have h1 : a ^ 5 ≤ 18 ^ 5 := Nat.pow_le_pow_left ha18 5
      have h2 : 2 ^ 10 ≤ t ^ 10 := Nat.pow_le_pow_left (by omega : 2 ≤ t) 10
      norm_num at h1 h2
      omega
    have ha_ne25 : a ≠ 25 := by
      rintro rfl
      have h5 := ha_primes 5 (by decide) (by decide)
      omega
    exact h1 a t b htpos hbpos (by omega) hat hbt hab h3b ha24 ht0 hb1 ha_primes hnat
  · have hb0 : b % 2 = 0 := by
      by_contra hb1
      have ht10 : t ^ 10 % 8 = 1 := odd_pow10_mod_eight ht1
      have hb2 : b ^ 2 % 8 = 1 := odd_sq_mod_eight (by omega)
      omega
    have ht10 : t ^ 10 % 8 = 1 := odd_pow10_mod_eight ht1
    have hb2 : b ^ 2 % 4 = 0 := even_sq_mod_four hb0
    have ha12 : a % 12 = 7 := by omega
    exact h2 a t b htpos hbpos (by omega) hat hbt hab h3b ha12 ht1 hb0 ha_primes hnat

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
