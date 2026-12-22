import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H1.R1.H2.R1.H3.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H1.R1.H2.R1.H3
-- Credit: @njridings
-- Clears rational denominators on the genus-2 Mulholland curve Y^2 = X^5 + 512 (X < 0)
-- completely over N: proves X.den = t^2, Y.den = t^5, and c^2 + u^5 = 512 * t^10 with 0 < u,
-- 0 < t, u.Coprime t. Rules out even u via exact 2-adic valuation descent (2 | u -> 32 | c^2 ->
-- 64 | c^2 -> 64 | u^5 -> 4 | u -> 1024 | u^5 -> 512 | c^2 -> 32 | c -> 1024 | c^2 -> 2 | t,
-- contradicting u.Coprime t), proving unconditionally u % 8 = 7, 7 <= u, c % 2 = 1, c.Coprime u,
-- c.Coprime t, and 512 | c^2 + u^5, splitting cleanly into:
--   H1: t odd (c^2 + u^5 != 512 * t^10).
--   H2: 2 | t (524288 | c^2 + u^5, c^2 + u^5 != 512 * t^10).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1

private theorem odd_sq_mod_eight {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow5_mod_eight {x : ℕ} (hx : x % 2 = 1) : x ^ 5 % 8 = x % 8 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · calc x ^ 5 % 8 = (x % 8) ^ 5 % 8 := Nat.pow_mod x 5 8
      _ = 1 ^ 5 % 8 := by rw [h]
      _ = 1 := by decide
      _ = x % 8 := h.symm
  · calc x ^ 5 % 8 = (x % 8) ^ 5 % 8 := Nat.pow_mod x 5 8
      _ = 3 ^ 5 % 8 := by rw [h]
      _ = 3 := by decide
      _ = x % 8 := h.symm
  · calc x ^ 5 % 8 = (x % 8) ^ 5 % 8 := Nat.pow_mod x 5 8
      _ = 5 ^ 5 % 8 := by rw [h]
      _ = 5 := by decide
      _ = x % 8 := h.symm
  · calc x ^ 5 % 8 = (x % 8) ^ 5 % 8 := Nat.pow_mod x 5 8
      _ = 7 ^ 5 % 8 := by rw [h]
      _ = 7 := by decide
      _ = x % 8 := h.symm

private theorem rat_to_nat_shift512 {X Y : ℚ} (hX : X < 0) (heq : Y ^ 2 = X ^ 5 + 512) :
    ∃ u t c : ℕ, 0 < u ∧ 0 < t ∧ u.Coprime t ∧ c ^ 2 + u ^ 5 = 512 * t ^ 10 := by
  set u : ℕ := X.num.natAbs
  set b : ℕ := X.den
  set c : ℕ := Y.num.natAbs
  set d : ℕ := Y.den
  have hbpos : 0 < b := X.den_pos
  have hdpos : 0 < d := Y.den_pos
  have hub : u.Coprime b := X.reduced
  have hcd : c.Coprime d := Y.reduced
  have hXnum_neg : X.num < 0 := by
    have hq : (X.num : ℚ) < 0 := by
      have h1 : (X.num : ℚ) = X * (b : ℚ) :=
        (div_eq_iff (by exact_mod_cast hbpos.ne')).mp X.num_div_den
      rw [h1]
      exact mul_neg_of_neg_of_pos hX (by exact_mod_cast hbpos)
    exact_mod_cast hq
  have hXnum_eq : X.num = -(u : ℤ) := by
    have : (u : ℤ) = -X.num := by
      dsimp only [u]
      rw [Int.natCast_natAbs, abs_of_neg hXnum_neg]
    omega
  have hupos : 0 < u := by omega
  have hXeq : X = -(u : ℚ) / (b : ℚ) := by
    calc X = (X.num : ℚ) / (b : ℚ) := X.num_div_den.symm
      _ = ((-(u : ℤ) : ℤ) : ℚ) / (b : ℚ) := by rw [hXnum_eq]
      _ = -(u : ℚ) / (b : ℚ) := by rw [Int.cast_neg, Int.cast_natCast]
  have hYnum_sq : (Y.num : ℚ) ^ 2 = (c : ℚ) ^ 2 := by
    have hZ : Y.num ^ 2 = (c : ℤ) ^ 2 := by
      dsimp only [c]
      exact (Int.natAbs_sq Y.num).symm
    exact_mod_cast hZ
  have hYsq : Y ^ 2 = (c : ℚ) ^ 2 / (d : ℚ) ^ 2 := by
    rw [← Y.num_div_den, div_pow, hYnum_sq]
  have hQeq : (c : ℚ) ^ 2 / (d : ℚ) ^ 2 = (-(u : ℚ) / (b : ℚ)) ^ 5 + 512 := by
    rw [← hYsq, ← hXeq]
    exact heq
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hbpos.ne'
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hb5Q : (b : ℚ) ^ 5 ≠ 0 := pow_ne_zero 5 hbQ
  have hd2Q : (d : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hdQ
  have hclear : (c : ℚ) ^ 2 * (b : ℚ) ^ 5 + (u : ℚ) ^ 5 * (d : ℚ) ^ 2 =
      512 * (b : ℚ) ^ 5 * (d : ℚ) ^ 2 := by
    have hmul := congrArg (fun z : ℚ => z * ((b : ℚ) ^ 5 * (d : ℚ) ^ 2)) hQeq
    have hlhs : (c : ℚ) ^ 2 / (d : ℚ) ^ 2 * ((b : ℚ) ^ 5 * (d : ℚ) ^ 2) =
        (c : ℚ) ^ 2 * (b : ℚ) ^ 5 := by
      calc (c : ℚ) ^ 2 / (d : ℚ) ^ 2 * ((b : ℚ) ^ 5 * (d : ℚ) ^ 2)
          = (c : ℚ) ^ 2 / (d : ℚ) ^ 2 * (d : ℚ) ^ 2 * (b : ℚ) ^ 5 := by ring
        _ = (c : ℚ) ^ 2 * (b : ℚ) ^ 5 := by rw [div_mul_cancel₀ _ hd2Q]
    have hrhs : ((-(u : ℚ) / (b : ℚ)) ^ 5 + 512) * ((b : ℚ) ^ 5 * (d : ℚ) ^ 2) =
        -((u : ℚ) ^ 5 * (d : ℚ) ^ 2) + 512 * (b : ℚ) ^ 5 * (d : ℚ) ^ 2 := by
      rw [div_pow]
      calc ((-(u : ℚ)) ^ 5 / (b : ℚ) ^ 5 + 512) * ((b : ℚ) ^ 5 * (d : ℚ) ^ 2)
          = (-(u : ℚ)) ^ 5 / (b : ℚ) ^ 5 * (b : ℚ) ^ 5 * (d : ℚ) ^ 2 +
            512 * (b : ℚ) ^ 5 * (d : ℚ) ^ 2 := by ring
        _ = (-(u : ℚ)) ^ 5 * (d : ℚ) ^ 2 + 512 * (b : ℚ) ^ 5 * (d : ℚ) ^ 2 := by
            rw [div_mul_cancel₀ _ hb5Q]
        _ = -((u : ℚ) ^ 5 * (d : ℚ) ^ 2) + 512 * (b : ℚ) ^ 5 * (d : ℚ) ^ 2 := by ring
    rw [hlhs, hrhs] at hmul
    linarith
  have hN : c ^ 2 * b ^ 5 + u ^ 5 * d ^ 2 = 512 * b ^ 5 * d ^ 2 := by
    exact_mod_cast hclear
  have hb5_dvd : b ^ 5 ∣ d ^ 2 := by
    have hsum : b ^ 5 ∣ c ^ 2 * b ^ 5 + u ^ 5 * d ^ 2 := by
      rw [hN]
      exact ⟨512 * d ^ 2, by ring⟩
    have hprod : b ^ 5 ∣ u ^ 5 * d ^ 2 :=
      (Nat.dvd_add_right (dvd_mul_left (b ^ 5) (c ^ 2))).mp hsum
    have hcop : (b ^ 5).Coprime (u ^ 5) := (hub.symm.pow_left 5).pow_right 5
    exact hcop.dvd_of_dvd_mul_left hprod
  have hd2_dvd : d ^ 2 ∣ b ^ 5 := by
    have hsum : d ^ 2 ∣ c ^ 2 * b ^ 5 + u ^ 5 * d ^ 2 := by
      rw [hN]
      exact ⟨512 * b ^ 5, by ring⟩
    have hprod : d ^ 2 ∣ c ^ 2 * b ^ 5 :=
      (Nat.dvd_add_left (dvd_mul_left (d ^ 2) (u ^ 5))).mp hsum
    have hcop : (d ^ 2).Coprime (c ^ 2) := (hcd.symm.pow_left 2).pow_right 2
    exact hcop.dvd_of_dvd_mul_left hprod
  have hd2_eq : d ^ 2 = b ^ 5 := Nat.dvd_antisymm hd2_dvd hb5_dvd
  have hmain : c ^ 2 + u ^ 5 = 512 * b ^ 5 := by
    apply Nat.mul_right_cancel (pow_pos hbpos 5)
    calc (c ^ 2 + u ^ 5) * b ^ 5 = c ^ 2 * b ^ 5 + u ^ 5 * b ^ 5 := by ring
      _ = c ^ 2 * b ^ 5 + u ^ 5 * d ^ 2 := by rw [← hd2_eq]
      _ = 512 * b ^ 5 * d ^ 2 := hN
      _ = 512 * b ^ 5 * b ^ 5 := by rw [hd2_eq]
  have hb2_dvd_d : b ^ 2 ∣ d := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [hd2_eq]
    exact ⟨b, by ring⟩
  obtain ⟨t, ht⟩ := hb2_dvd_d
  have hb_eq : b = t ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hbpos 4)
    calc b ^ 4 * b = b ^ 5 := by ring
      _ = d ^ 2 := hd2_eq.symm
      _ = (b ^ 2 * t) ^ 2 := by rw [ht]
      _ = b ^ 4 * t ^ 2 := by ring
  have htpos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, zero_pow (by decide : 2 ≠ 0)] at hb_eq
    omega
  have hut : u.Coprime t := by
    rw [hb_eq] at hub
    exact hub.coprime_dvd_right (dvd_pow_self t (by decide : 2 ≠ 0))
  refine ⟨u, t, c, hupos, htpos, hut, ?_⟩
  rw [hmain, hb_eq]
  ring

private theorem eight_dvd_of_32_dvd_sq {c : ℕ} (h : 32 ∣ c ^ 2) : 8 ∣ c := by
  have h2c : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 32) h)
  obtain ⟨c1, hc1⟩ := h2c
  have h8c1 : 8 ∣ c1 ^ 2 := by
    obtain ⟨k, hk⟩ := h
    rw [hc1] at hk
    have hmul : 4 * c1 ^ 2 = 4 * (8 * k) := by
      calc 4 * c1 ^ 2 = (2 * c1) ^ 2 := by ring
        _ = 32 * k := hk
        _ = 4 * (8 * k) := by ring
    exact ⟨k, Nat.mul_left_cancel (by decide : 0 < 4) hmul⟩
  have h2c1 : 2 ∣ c1 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 8) h8c1)
  obtain ⟨c2, hc2⟩ := h2c1
  have h2c2sq : 2 ∣ c2 ^ 2 := by
    obtain ⟨k, hk⟩ := h8c1
    rw [hc2] at hk
    have hmul : 4 * c2 ^ 2 = 4 * (2 * k) := by
      calc 4 * c2 ^ 2 = (2 * c2) ^ 2 := by ring
        _ = 8 * k := hk
        _ = 4 * (2 * k) := by ring
    exact ⟨k, Nat.mul_left_cancel (by decide : 0 < 4) hmul⟩
  have h2c2 : 2 ∣ c2 := Nat.prime_two.dvd_of_dvd_pow h2c2sq
  obtain ⟨c3, hc3⟩ := h2c2
  exact ⟨c3, by omega⟩

private theorem dvd32_of_512_dvd_sq {c : ℕ} (h : 512 ∣ c ^ 2) : 32 ∣ c := by
  have h8c : 8 ∣ c := eight_dvd_of_32_dvd_sq (dvd_trans (by decide : 32 ∣ 512) h)
  obtain ⟨c1, hc1⟩ := h8c
  have h8c1 : 8 ∣ c1 ^ 2 := by
    obtain ⟨k, hk⟩ := h
    rw [hc1] at hk
    have hmul : 64 * c1 ^ 2 = 64 * (8 * k) := by
      calc 64 * c1 ^ 2 = (8 * c1) ^ 2 := by ring
        _ = 512 * k := hk
        _ = 64 * (8 * k) := by ring
    exact ⟨k, Nat.mul_left_cancel (by decide : 0 < 64) hmul⟩
  have h2c1 : 2 ∣ c1 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 8) h8c1)
  obtain ⟨c2, hc2⟩ := h2c1
  have h2c2sq : 2 ∣ c2 ^ 2 := by
    obtain ⟨k, hk⟩ := h8c1
    rw [hc2] at hk
    have hmul : 4 * c2 ^ 2 = 4 * (2 * k) := by
      calc 4 * c2 ^ 2 = (2 * c2) ^ 2 := by ring
        _ = 8 * k := hk
        _ = 4 * (2 * k) := by ring
    exact ⟨k, Nat.mul_left_cancel (by decide : 0 < 4) hmul⟩
  have h2c2 : 2 ∣ c2 := Nat.prime_two.dvd_of_dvd_pow h2c2sq
  obtain ⟨c3, hc3⟩ := h2c2
  exact ⟨c3, by omega⟩

def H1 : Prop :=
  ∀ u t c : ℕ, 7 ≤ u → 0 < t → t % 2 = 1 →
    u.Coprime t → c.Coprime u → c.Coprime t →
    u % 8 = 7 → c % 2 = 1 → 512 ∣ c ^ 2 + u ^ 5 →
    c ^ 2 + u ^ 5 ≠ 512 * t ^ 10

def H2 : Prop :=
  ∀ u t c : ℕ, 7 ≤ u → 2 ≤ t → 2 ∣ t →
    u.Coprime t → c.Coprime u → c.Coprime t →
    u % 8 = 7 → c % 2 = 1 → 524288 ∣ c ^ 2 + u ^ 5 →
    c ^ 2 + u ^ 5 ≠ 512 * t ^ 10

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 X Y hX heq
  obtain ⟨u, t, c, _hupos, htpos, hut, hmain⟩ := rat_to_nat_shift512 hX heq
  have h512sum : 512 ∣ c ^ 2 + u ^ 5 := by rw [hmain]; exact dvd_mul_right 512 (t ^ 10)
  have hu_odd : u % 2 = 1 := by
    by_contra hue
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have h32u : 32 ∣ u ^ 5 := by
      rw [show (32 : ℕ) = 2 ^ 5 by decide]
      exact pow_dvd_pow_of_dvd h2u 5
    have h32c2 : 32 ∣ c ^ 2 :=
      (Nat.dvd_add_left h32u).mp (dvd_trans (by decide : 32 ∣ 512) h512sum)
    have h8c : 8 ∣ c := eight_dvd_of_32_dvd_sq h32c2
    have h64c2 : 64 ∣ c ^ 2 := by
      rw [show (64 : ℕ) = 8 ^ 2 by decide]
      exact pow_dvd_pow_of_dvd h8c 2
    have h64u5 : 64 ∣ u ^ 5 :=
      (Nat.dvd_add_right h64c2).mp (dvd_trans (by decide : 64 ∣ 512) h512sum)
    have h4u : 4 ∣ u := by
      obtain ⟨u1, hu1⟩ := h2u
      have h2u1pow : 2 ∣ u1 ^ 5 := by
        obtain ⟨k, hk⟩ := h64u5
        rw [hu1] at hk
        have : 32 * u1 ^ 5 = 32 * (2 * k) := by
          calc 32 * u1 ^ 5 = (2 * u1) ^ 5 := by ring
            _ = 64 * k := hk
            _ = 32 * (2 * k) := by ring
        exact ⟨k, Nat.mul_left_cancel (by decide : 0 < 32) this⟩
      have h2u1 : 2 ∣ u1 := Nat.prime_two.dvd_of_dvd_pow h2u1pow
      obtain ⟨u2, hu2⟩ := h2u1
      exact ⟨u2, by omega⟩
    have h1024u5 : 1024 ∣ u ^ 5 := by
      rw [show (1024 : ℕ) = 4 ^ 5 by decide]
      exact pow_dvd_pow_of_dvd h4u 5
    have h512c2 : 512 ∣ c ^ 2 :=
      (Nat.dvd_add_left (dvd_trans (by decide : 512 ∣ 1024) h1024u5)).mp h512sum
    have h32c : 32 ∣ c := dvd32_of_512_dvd_sq h512c2
    have h1024c2 : 1024 ∣ c ^ 2 := by
      rw [show (1024 : ℕ) = 32 ^ 2 by decide]
      exact pow_dvd_pow_of_dvd h32c 2
    have h1024sum : 1024 ∣ 512 * t ^ 10 := by
      rw [← hmain]
      exact dvd_add h1024c2 h1024u5
    have h2t10 : 2 ∣ t ^ 10 := by
      obtain ⟨k, hk⟩ := h1024sum
      exact ⟨k, by omega⟩
    have h2t : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow h2t10
    have h2g : 2 ∣ u.gcd t := Nat.dvd_gcd h2u h2t
    rw [hut.gcd_eq_one] at h2g
    exact (by decide : ¬ 2 ∣ 1) h2g
  have hc_odd : c % 2 = 1 := by
    have h2 := congrArg (· % 2) hmain
    have hu5 : u ^ 5 % 2 = 1 := by rw [Nat.pow_mod, hu_odd, one_pow]; rfl
    by_contra hce
    have hc0 : c % 2 = 0 := by omega
    have hc2 : c ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hc0]
    rw [Nat.add_mod, hc2, hu5] at h2
    omega
  have hcu : c.Coprime u := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqc hqu
    have hqne2 : q ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqc
      omega
    have hq512t : q ∣ 512 * t ^ 10 := by
      rw [← hmain]
      exact dvd_add (dvd_pow hqc (by decide : 2 ≠ 0)) (dvd_pow hqu (by decide : 5 ≠ 0))
    have hqt10 : q ∣ t ^ 10 := by
      rcases hq.dvd_mul.mp hq512t with hq512 | hqt10
      · exfalso
        have hq2p : q ∣ 2 ^ 9 := by
          rw [show (512 : ℕ) = 2 ^ 9 by decide] at hq512
          exact hq512
        have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hq2p
        exact hqne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
      · exact hqt10
    have hqt : q ∣ t := hq.dvd_of_dvd_pow hqt10
    have hqg : q ∣ u.gcd t := Nat.dvd_gcd hqu hqt
    rw [hut.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hct : c.Coprime t := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqc hqt
    have hqu5 : q ∣ u ^ 5 := by
      have hsum : q ∣ c ^ 2 + u ^ 5 := by
        rw [hmain]
        exact dvd_mul_of_dvd_right (dvd_pow hqt (by decide : 10 ≠ 0)) 512
      exact (Nat.dvd_add_right (dvd_pow hqc (by decide : 2 ≠ 0))).mp hsum
    have hqu : q ∣ u := hq.dvd_of_dvd_pow hqu5
    have hqg : q ∣ u.gcd t := Nat.dvd_gcd hqu hqt
    rw [hut.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hu8 : u % 8 = 7 := by
    have h8sum : 8 ∣ c ^ 2 + u ^ 5 := dvd_trans (by decide : 8 ∣ 512) h512sum
    have h8 : (c ^ 2 + u ^ 5) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8sum
    rw [Nat.add_mod, odd_sq_mod_eight hc_odd, odd_pow5_mod_eight hu_odd] at h8
    omega
  have hu7 : 7 ≤ u := by omega
  by_cases ht2 : t % 2 = 1
  · exact h1 u t c hu7 htpos ht2 hut hcu hct hu8 hc_odd h512sum hmain
  · have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    have htge2 : 2 ≤ t := Nat.le_of_dvd htpos h2t
    have h524288 : 524288 ∣ c ^ 2 + u ^ 5 := by
      rw [hmain, show (524288 : ℕ) = 512 * 2 ^ 10 by decide]
      exact Nat.mul_dvd_mul_left 512 (pow_dvd_pow_of_dvd h2t 10)
    exact h2 u t c hu7 htge2 h2t hut hcu hct hu8 hc_odd h524288 hmain

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1
