import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H4.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H4.R1.H2
-- Credit: @njridings
-- Extracts the exact Gaussian prime-support and 16-adic coupling obstructions for the weighted Fermat
-- equation (u^2)^p + (2^(p-3))^2 * (v^2)^p = w^p (p >= 5 prime):
-- rewrites the equation as a primitive sum of two squares (u^p)^2 + (2^(p-3)*v^p)^2 = w^p to prove
-- that every prime q | w satisfies q % 4 = 1 (eliminating w = 9 = 3^2 and forcing 17 <= w); proves
-- 16 | (2^(p-3))^2 from p >= 5 and establishes the exact 16-adic coupling w % 16 = u^2 % 16,
-- splitting cleanly into:
--   H1: w % 16 = 1 (forcing u % 8 = 1 or u % 8 = 7, 17 <= w).
--   H2: w % 16 = 9 (forcing u % 8 = 3 or u % 8 = 5, 25 <= w since 9 is eliminated).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1_H2_R1

private theorem prime_dvd_sum_sq_mod4 {x y q : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1)
    (hxy : x.Coprime y) (hdvd : q ∣ x ^ 2 + y ^ 2) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqy : ¬ q ∣ y := by
    intro hy
    have hx2 : q ∣ x ^ 2 := (Nat.dvd_add_left (dvd_pow hy (by decide : 2 ≠ 0))).mp hdvd
    have hx : q ∣ x := hq.dvd_of_dvd_pow hx2
    have hg : q ∣ x.gcd y := Nat.dvd_gcd hx hy
    rw [hxy.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  have hqx : ¬ q ∣ x := by
    intro hx
    have hy2 : q ∣ y ^ 2 := (Nat.dvd_add_right (dvd_pow hx (by decide : 2 ≠ 0))).mp hdvd
    have hy : q ∣ y := hq.dvd_of_dvd_pow hy2
    have hg : q ∣ x.gcd y := Nat.dvd_gcd hx hy
    rw [hxy.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  have hxZ : (x : ZMod q) ≠ 0 := fun h => hqx ((ZMod.natCast_eq_zero_iff x q).mp h)
  have hyZ : (y : ZMod q) ≠ 0 := fun h => hqy ((ZMod.natCast_eq_zero_iff y q).mp h)
  have hsumZ : (x : ZMod q) ^ 2 + (y : ZMod q) ^ 2 = 0 := by
    have h0 : ((x ^ 2 + y ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  set z : ZMod q := (x : ZMod q) / (y : ZMod q)
  have hz_ne : z ≠ 0 := div_ne_zero hxZ hyZ
  have hz2 : z ^ 2 = -1 := by
    have h1 : z ^ 2 + 1 = 0 := by
      dsimp only [z]
      rw [div_pow]
      have hy2 : (y : ZMod q) ^ 2 ≠ 0 := pow_ne_zero 2 hyZ
      have hmul : ((x : ZMod q) ^ 2 / (y : ZMod q) ^ 2 + 1) * (y : ZMod q) ^ 2 = 0 := by
        calc ((x : ZMod q) ^ 2 / (y : ZMod q) ^ 2 + 1) * (y : ZMod q) ^ 2
            = (x : ZMod q) ^ 2 / (y : ZMod q) ^ 2 * (y : ZMod q) ^ 2 + (y : ZMod q) ^ 2 := by ring
          _ = (x : ZMod q) ^ 2 + (y : ZMod q) ^ 2 := by rw [div_mul_cancel₀ _ hy2]
          _ = 0 := hsumZ
      exact (mul_eq_zero.mp hmul).resolve_right hy2
    exact eq_neg_of_add_eq_zero_left h1
  have hz4 : z ^ 4 = 1 := by
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz2]
      _ = 1 := by ring
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      calc ((2 : ℕ) : ZMod q) = (1 : ZMod q) + 1 := by norm_num
        _ = (1 : ZMod q) - (-1 : ZMod q) := by ring
        _ = (1 : ZMod q) - 1 := by rw [h]
        _ = 0 := sub_self 1
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hq2
    have h2le := hq.two_le
    omega
  have hord_dvd : orderOf z ∣ 4 := orderOf_dvd_of_pow_eq_one hz4
  have hord_pos : 0 < orderOf z := by
    by_contra h0
    have hz0 : orderOf z = 0 := by omega
    rw [hz0] at hord_dvd
    exact absurd hord_dvd (by decide)
  have hord_le : orderOf z ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hord_dvd
  have hord_not_dvd2 : ¬ orderOf z ∣ 2 := by
    intro hd2
    obtain ⟨k, hk⟩ := hd2
    have hz2_one : z ^ 2 = 1 := by
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hneg1_ne1 (hz2.symm.trans hz2_one)
  have hne1 : orderOf z ≠ 1 := fun h => hord_not_dvd2 (by rw [h]; decide)
  have hne2 : orderOf z ≠ 2 := fun h => hord_not_dvd2 (by rw [h])
  have hne3 : orderOf z ≠ 3 := fun h => absurd (by rwa [h] at hord_dvd : 3 ∣ 4) (by decide)
  have hord4 : orderOf z = 4 := by omega
  have h4dvd : 4 ∣ q - 1 := by
    simpa [hord4] using ZMod.orderOf_dvd_card_sub_one hz_ne
  obtain ⟨k, hk⟩ := h4dvd
  have hq2 := hq.two_le
  omega

private theorem odd_pow_mod16_of_mod8_one {c p : ℕ} (hc8 : c % 8 = 1) (hp : p % 2 = 1) :
    c ^ p % 16 = c % 16 := by
  have h16 : c % 16 = 1 ∨ c % 16 = 9 := by omega
  rcases h16 with h1 | h9
  · rw [Nat.pow_mod, h1, one_pow]; rfl
  · obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have h9sq : (9 ^ 2) % 16 = 1 := by decide
    have h9pow : ∀ m : ℕ, 9 ^ (2 * m + 1) % 16 = 9 := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        have hstep : 9 ^ (2 * (m + 1) + 1) = 9 ^ (2 * m + 1) * 9 ^ 2 := by ring
        rw [hstep, Nat.mul_mod, ih, h9sq]
    rw [Nat.pow_mod, h9, hk, h9pow k]

private theorem odd_sq_mod16_cases {u : ℕ} (hu : u % 2 = 1) :
    (u ^ 2 % 16 = 1 ∧ (u % 8 = 1 ∨ u % 8 = 7)) ∨
    (u ^ 2 % 16 = 9 ∧ (u % 8 = 3 ∨ u % 8 = 5)) := by
  have h16 : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h
  · left; exact ⟨by rw [Nat.pow_mod, h], by omega⟩
  · right; exact ⟨by rw [Nat.pow_mod, h], by omega⟩
  · right; exact ⟨by rw [Nat.pow_mod, h], by omega⟩
  · left; exact ⟨by rw [Nat.pow_mod, h], by omega⟩
  · left; exact ⟨by rw [Nat.pow_mod, h], by omega⟩
  · right; exact ⟨by rw [Nat.pow_mod, h], by omega⟩
  · right; exact ⟨by rw [Nat.pow_mod, h], by omega⟩
  · left; exact ⟨by rw [Nat.pow_mod, h], by omega⟩

def H1 : Prop :=
  ∀ {p u v w : ℕ}, p.Prime → 5 ≤ p → 0 < u → 0 < v → 17 ≤ w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    (u % 8 = 1 ∨ u % 8 = 7) → w % 16 = 1 → u ^ 2 < w →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p →
    (3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2) →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p ≠ w ^ p

def H2 : Prop :=
  ∀ {p u v w : ℕ}, p.Prime → 5 ≤ p → 0 < u → 0 < v → 25 ≤ w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    (u % 8 = 3 ∨ u % 8 = 5) → w % 16 = 9 → u ^ 2 < w →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p →
    (3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2) →
    (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p ≠ w ^ p

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 p u v w hp hp5 hu hv _hw huv huw hvw huOdd hw8 hlt hmodp hmod3 heq
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have huodd : u % 2 = 1 := Nat.odd_iff.mp huOdd
  have hsum_sq : (u ^ p) ^ 2 + (2 ^ (p - 3) * v ^ p) ^ 2 = w ^ p := by
    calc (u ^ p) ^ 2 + (2 ^ (p - 3) * v ^ p) ^ 2
        = (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p := by
          rw [mul_pow, ← pow_mul u p 2, ← pow_mul u 2 p, ← pow_mul v p 2, ← pow_mul v 2 p,
            mul_comm p 2]
      _ = w ^ p := heq
  have hcop_sq : (u ^ p).Coprime (2 ^ (p - 3) * v ^ p) := by
    have h1u : u.Coprime 2 := by
      have : (2 : ℕ).Coprime u := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.mod_eq_zero_of_dvd h; omega)
      exact this.symm
    have h2u : (u ^ p).Coprime (2 ^ (p - 3)) := (h1u.pow_left p).pow_right (p - 3)
    have hvu : (u ^ p).Coprime (v ^ p) := (huv.pow_left p).pow_right p
    exact h2u.mul_right hvu
  have hq4 : ∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1 := by
    intro q hq hqw
    have hqne2 : q ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqw
      omega
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hqne2
    have hqwp : q ∣ (u ^ p) ^ 2 + (2 ^ (p - 3) * v ^ p) ^ 2 := by
      rw [hsum_sq]
      exact dvd_pow hqw (by omega)
    exact prime_dvd_sum_sq_mod4 hq hqodd hcop_sq hqwp
  have hwne9 : w ≠ 9 := by
    rintro rfl
    have h3 : (3 : ℕ) % 4 = 1 := hq4 3 Nat.prime_three (by decide : 3 ∣ 9)
    omega
  have hwgt1 : 1 < w := by
    have : 1 ≤ u ^ 2 := pow_pos hu 2
    omega
  have h16coeff : 16 ∣ (2 ^ (p - 3)) ^ 2 := by
    have h4 : 4 ∣ 2 ^ (p - 3) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]
      exact pow_dvd_pow 2 (by omega)
    rw [show (16 : ℕ) = 4 ^ 2 by decide]
    exact pow_dvd_pow_of_dvd h4 2
  have hwp16 : w ^ p % 16 = w % 16 := odd_pow_mod16_of_mod8_one hw8 hpodd
  have h16eq : (u ^ 2) ^ p % 16 = w % 16 := by
    have h16 := congrArg (· % 16) heq
    have h0 : ((2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p) % 16 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h16coeff _)
    rw [Nat.add_mod, h0, add_zero, Nat.mod_mod, hwp16] at h16
    exact h16
  rcases odd_sq_mod16_cases huodd with ⟨hu2_1, hu8⟩ | ⟨hu2_9, hu8⟩
  · have hu2p16 : (u ^ 2) ^ p % 16 = 1 := by
      rw [Nat.pow_mod, hu2_1, one_pow]; rfl
    have hw16 : w % 16 = 1 := by omega
    have hw17 : 17 ≤ w := by omega
    exact h1 hp hp5 hu hv hw17 huv huw hvw hu8 hw16 hlt hq4 hmodp hmod3 heq
  · have hu2_8 : u ^ 2 % 8 = 1 := by omega
    have hu2p16 : (u ^ 2) ^ p % 16 = 9 := by
      have := odd_pow_mod16_of_mod8_one hu2_8 hpodd
      omega
    have hw16 : w % 16 = 9 := by omega
    have hw25 : 25 ≤ w := by omega
    exact h2 hp hp5 hu hv hw25 huv huw hvw hu8 hw16 hlt hq4 hmodp hmod3 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1_H2_R1
