import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H3.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Complete clean-room Kraus / Chen-Siksek 3-adic Barlow-Abel descent, cyclotomic q % 6 = 1
-- prime-support, and 2-adic parity reduction of signature (3, 3, p) over Z (p >= 5 prime):
--   1. Strips common divisors by contradiction to primitive a.natAbs.Coprime b.natAbs.
--   2. Normalizes signs to pure N sum (u^3 + v^3 = w^p, 0 < v < u) or difference
--      (u^3 = v^3 + w^p, 0 < v < u), excluding u = v via w^p != 2.
--   3. Unifies BOTH signed orientations into exact 3-adic ramification walls with q % 6 = 1
--      prime support (7 <= b, b % 6 = 1) and sharp 2-adic dichotomy (Even a -> t % 4 = 2 and
--      2^p | a^p, 32 | a^p; Odd a -> Odd t):
--      H1: Unramified (3 nmid c): 4 * b^p != a^(2*p) + 3 * t^2 (t != a^p).
--      H2: Ramified   (3 | c):    4 * b^p != 3^(2*p - 3) * a^(2*p) + t^2 (t != 3^(p-1) * a^p).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1

/-- Unramified `(3, 3, p)` wall (`¬ 3 ∣ c`, unifying both signed orientations `u^3 ± v^3 = w^p`):
Barlow-Abel descent reduces to `4 * b ^ p = a ^ (2 * p) + 3 * t ^ 2` with `0 < a`, `7 ≤ b`,
`0 < t`, `t ≠ a ^ p`, `a.Coprime b`, `t.Coprime b`, `¬ 3 ∣ a`, `¬ 3 ∣ b`, `b % 6 = 1`, `Odd b`,
prime support `∀ q.Prime ∣ b → q % 6 = 1`, and sharp 2-adic dichotomy
`(Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t)`. -/
def H1 : Prop :=
  ∀ p a b t : ℕ, p.Prime → 5 ≤ p → 0 < a → 7 ≤ b → 0 < t → t ≠ a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    ((Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t)) →
    4 * b ^ p ≠ a ^ (2 * p) + 3 * t ^ 2

/-- Ramified `(3, 3, p)` wall (`3 ∣ c`, unifying both signed orientations `u^3 ± v^3 = w^p`):
Barlow-Abel 3-adic descent reduces to `4 * b ^ p = 3 ^ (2 * p - 3) * a ^ (2 * p) + t ^ 2` with
`0 < a`, `7 ≤ b`, `0 < t`, `t ≠ 3 ^ (p - 1) * a ^ p`, `a.Coprime b`, `t.Coprime b`, `¬ 3 ∣ b`,
`¬ 3 ∣ t`, `b % 6 = 1`, `Odd b`, prime support `∀ q.Prime ∣ b → q % 6 = 1`, and sharp 2-adic
dichotomy `(Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t)`. -/
def H2 : Prop :=
  ∀ p a b t : ℕ, p.Prime → 5 ≤ p → 0 < a → 7 ≤ b → 0 < t → t ≠ 3 ^ (p - 1) * a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    ((Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t)) →
    4 * b ^ p ≠ 3 ^ (2 * p - 3) * a ^ (2 * p) + t ^ 2

section Helpers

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

private theorem coprime_mul_eq_pow {x y m n : ℕ} (hn : n ≠ 0)
    (hcop : x.Coprime y) (hmul : x * y = m ^ n) :
    ∃ a b : ℕ, x = a ^ n ∧ y = b ^ n ∧ m = a * b ∧ a.Coprime b := by
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm y x).trans hmul)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · apply (Nat.pow_left_inj hn).mp
    rw [mul_pow, ← ha, ← hb, hmul]
  · rw [ha, hb] at hcop
    exact (hcop.coprime_dvd_left (dvd_pow_self a hn)).coprime_dvd_right (dvd_pow_self b hn)

private theorem pow_ne_two_of_ge_five {w p : ℕ} (hp : 5 ≤ p) : w ^ p ≠ 2 := by
  intro h
  by_cases hw0 : w = 0
  · rw [hw0, zero_pow (by omega)] at h
    omega
  · by_cases hw1 : w = 1
    · rw [hw1, one_pow] at h
      omega
    · have hw2 : 2 ≤ w := by omega
      have h32 : 2 ^ 5 ≤ w ^ p :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hp) (Nat.pow_le_pow_left hw2 p)
      norm_num at h32
      omega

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

private theorem mod_six_eq_one_of_prime_factors :
    ∀ b : ℕ, 0 < b → (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) → b % 6 = 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hq
    by_cases hb1 : b = 1
    · rw [hb1]
    · have hp : b.minFac.Prime := Nat.minFac_prime hb1
      have hpdvd : b.minFac ∣ b := Nat.minFac_dvd b
      have hpmod : b.minFac % 6 = 1 := hq b.minFac hp hpdvd
      obtain ⟨k, hk⟩ := hpdvd
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hk0, mul_zero] at hk
        omega
      have hklt : k < b := by
        have h2 : 2 ≤ b.minFac := hp.two_le
        have hmul : 2 * k ≤ b.minFac * k := Nat.mul_le_mul_right k h2
        omega
      have hkmod : k % 6 = 1 :=
        ih k hklt hkpos (fun q hqp hqk =>
          hq q hqp (dvd_trans hqk ⟨b.minFac, by rw [mul_comm]; exact hk⟩))
      calc b % 6 = (b.minFac * k) % 6 := congrArg (· % 6) hk
        _ = (b.minFac % 6 * (k % 6)) % 6 := Nat.mul_mod b.minFac k 6
        _ = (1 * 1) % 6 := by rw [hpmod, hkmod]
        _ = 1 := by decide

private theorem prime_ge_7_of_mod_six {q : ℕ} (hq : q.Prime) (hm : q % 6 = 1) : 7 ≤ q := by
  by_contra hlt
  have h1 : q = 1 := by omega
  exact hq.ne_one h1

private theorem mod4_eq_two_of_sq_mod8_four {t : ℕ} (h : t ^ 2 % 8 = 4) : t % 4 = 2 := by
  have h8 : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
      t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
  rcases h8 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hsq : t ^ 2 % 8 = 0 := by rw [Nat.pow_mod, h0]
    omega
  · have hsq : t ^ 2 % 8 = 1 := by rw [Nat.pow_mod, h1]
    omega
  · omega
  · have hsq : t ^ 2 % 8 = 1 := by rw [Nat.pow_mod, h3]
    omega
  · have hsq : t ^ 2 % 8 = 0 := by rw [Nat.pow_mod, h4]
    omega
  · have hsq : t ^ 2 % 8 = 1 := by rw [Nat.pow_mod, h5]
    omega
  · omega
  · have hsq : t ^ 2 % 8 = 1 := by rw [Nat.pow_mod, h7]
    omega

private theorem parity_unram_33p {p a b t : ℕ} (hp5 : 5 ≤ p) (hb_odd : Odd b)
    (heq : 4 * b ^ p = a ^ (2 * p) + 3 * t ^ 2) :
    (Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t) := by
  have hb1 : b % 2 = 1 := by obtain ⟨k, hk⟩ := hb_odd; omega
  have hbp1 : b ^ p % 2 = 1 := by
    rw [Nat.pow_mod, hb1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
  have h4bp : (4 * b ^ p) % 8 = 4 := by omega
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha2 with ha0 | ha1
  · left
    obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    have h2p : 2 ^ p ∣ a ^ p := ⟨a' ^ p, by rw [ha', mul_pow]⟩
    have h32 : 32 ∣ a ^ p := dvd_trans (pow_dvd_pow 2 hp5) h2p
    have h8a : 8 ∣ a ^ (2 * p) := by
      have hsq : a ^ (2 * p) = (a ^ p) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hsq]
      exact dvd_trans (by decide : 8 ∣ 32) (dvd_trans h32 (dvd_pow_self _ (by decide : 2 ≠ 0)))
    obtain ⟨m, hm⟩ := h8a
    have ht2_mod8 : t ^ 2 % 8 = 4 := by omega
    exact ⟨⟨a', by omega⟩, mod4_eq_two_of_sq_mod8_four ht2_mod8, h2p, h32⟩
  · right
    have ha2p : a ^ (2 * p) % 2 = 1 := by
      rw [Nat.pow_mod, ha1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have ht1 : t % 2 = 1 := by
      by_contra h
      have ht0 : t % 2 = 0 := by omega
      have ht2 : t ^ 2 % 2 = 0 := by
        rw [Nat.pow_mod, ht0, zero_pow (by decide : 2 ≠ 0), Nat.zero_mod]
      omega
    exact ⟨⟨a / 2, by omega⟩, ⟨t / 2, by omega⟩⟩

private theorem parity_ram_33p {p a b t : ℕ} (hp5 : 5 ≤ p) (hb_odd : Odd b)
    (heq : 4 * b ^ p = 3 ^ (2 * p - 3) * a ^ (2 * p) + t ^ 2) :
    (Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t) := by
  have hb1 : b % 2 = 1 := by obtain ⟨k, hk⟩ := hb_odd; omega
  have hbp1 : b ^ p % 2 = 1 := by
    rw [Nat.pow_mod, hb1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
  have h4bp : (4 * b ^ p) % 8 = 4 := by omega
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha2 with ha0 | ha1
  · left
    obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    have h2p : 2 ^ p ∣ a ^ p := ⟨a' ^ p, by rw [ha', mul_pow]⟩
    have h32 : 32 ∣ a ^ p := dvd_trans (pow_dvd_pow 2 hp5) h2p
    have h8a : 8 ∣ 3 ^ (2 * p - 3) * a ^ (2 * p) := by
      have hsq : a ^ (2 * p) = (a ^ p) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hsq]
      exact dvd_mul_of_dvd_right
        (dvd_trans (by decide : 8 ∣ 32) (dvd_trans h32 (dvd_pow_self _ (by decide : 2 ≠ 0)))) _
    obtain ⟨m, hm⟩ := h8a
    have ht2_mod8 : t ^ 2 % 8 = 4 := by omega
    exact ⟨⟨a', by omega⟩, mod4_eq_two_of_sq_mod8_four ht2_mod8, h2p, h32⟩
  · right
    have ha2p : a ^ (2 * p) % 2 = 1 := by
      rw [Nat.pow_mod, ha1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h3pow : 3 ^ (2 * p - 3) % 2 = 1 := by
      rw [Nat.pow_mod, show 3 % 2 = 1 by decide, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hprod1 : (3 ^ (2 * p - 3) * a ^ (2 * p)) % 2 = 1 := by
      rw [Nat.mul_mod, h3pow, ha2p]
    have ht1 : t % 2 = 1 := by
      by_contra h
      have ht0 : t % 2 = 0 := by omega
      have ht2 : t ^ 2 % 2 = 0 := by
        rw [Nat.pow_mod, ht0, zero_pow (by decide : 2 ≠ 0), Nat.zero_mod]
      omega
    exact ⟨⟨a / 2, by omega⟩, ⟨t / 2, by omega⟩⟩

private theorem phi3_sum_odd {v t : ℕ} (hcop : v.Coprime t) :
    (v ^ 2 + v * t + t ^ 2) % 2 = 1 := by
  have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have ht2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hv2 with hv | hv <;> rcases ht2 with ht | ht
  · have hg := Nat.dvd_gcd (show 2 ∣ v by omega) (show 2 ∣ t by omega)
    rw [hcop.gcd_eq_one] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
  · have h1 : v ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hv, zero_pow (by decide : 2 ≠ 0), Nat.zero_mod]
    have h2 : t ^ 2 % 2 = 1 := by rw [Nat.pow_mod, ht, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h3 : (v * t) % 2 = 0 := by rw [Nat.mul_mod, hv, zero_mul, Nat.zero_mod]
    rw [Nat.add_mod, Nat.add_mod (v ^ 2), h1, h2, h3]
  · have h1 : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hv, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h2 : t ^ 2 % 2 = 0 := by rw [Nat.pow_mod, ht, zero_pow (by decide : 2 ≠ 0), Nat.zero_mod]
    have h3 : (v * t) % 2 = 0 := by rw [Nat.mul_mod, ht, mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, Nat.add_mod (v ^ 2), h1, h2, h3]
  · have h1 : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hv, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h2 : t ^ 2 % 2 = 1 := by rw [Nat.pow_mod, ht, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h3 : (v * t) % 2 = 1 := by rw [Nat.mul_mod, hv, ht]
    rw [Nat.add_mod, Nat.add_mod (v ^ 2), h1, h2, h3]

private theorem phi3_diff_odd {v d : ℕ} (hcop : v.Coprime d) :
    (3 * v ^ 2 + 3 * v * d + d ^ 2) % 2 = 1 := by
  have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hv2 with hv | hv <;> rcases hd2 with hd | hd
  · have hg := Nat.dvd_gcd (show 2 ∣ v by omega) (show 2 ∣ d by omega)
    rw [hcop.gcd_eq_one] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
  · have h1 : v ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hv, zero_pow (by decide : 2 ≠ 0), Nat.zero_mod]
    have h2 : d ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h3 : (v * d) % 2 = 0 := by rw [Nat.mul_mod, hv, zero_mul, Nat.zero_mod]
    have hrew : 3 * v ^ 2 + 3 * v * d + d ^ 2 = 3 * (v ^ 2) + 3 * (v * d) + d ^ 2 := by ring
    rw [hrew, Nat.add_mod, Nat.add_mod (3 * (v ^ 2)), Nat.mul_mod 3 (v ^ 2), Nat.mul_mod 3 (v * d),
      h1, h2, h3]
  · have h1 : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hv, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h2 : d ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hd, zero_pow (by decide : 2 ≠ 0), Nat.zero_mod]
    have h3 : (v * d) % 2 = 0 := by rw [Nat.mul_mod, hd, mul_zero, Nat.zero_mod]
    have hrew : 3 * v ^ 2 + 3 * v * d + d ^ 2 = 3 * (v ^ 2) + 3 * (v * d) + d ^ 2 := by ring
    rw [hrew, Nat.add_mod, Nat.add_mod (3 * (v ^ 2)), Nat.mul_mod 3 (v ^ 2), Nat.mul_mod 3 (v * d),
      h1, h2, h3]
  · have h1 : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hv, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h2 : d ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have h3 : (v * d) % 2 = 1 := by rw [Nat.mul_mod, hv, hd]
    have hrew : 3 * v ^ 2 + 3 * v * d + d ^ 2 = 3 * (v ^ 2) + 3 * (v * d) + d ^ 2 := by ring
    rw [hrew, Nat.add_mod, Nat.add_mod (3 * (v ^ 2)), Nat.mul_mod 3 (v ^ 2), Nat.mul_mod 3 (v * d),
      h1, h2, h3]

private theorem solve_sum_33p (h1 : H1) (h2 : H2) {p u v w : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hv : 0 < v) (hvu : v < u) (hcop : u.Coprime v)
    (heq : u ^ 3 + v ^ 3 = w ^ p) : False := by
  set t := u - v
  have htpos : 0 < t := by omega
  have huv : u = v + t := by omega
  have hvt : v.Coprime t := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqv hqt
    have hqu : q ∣ u := by rw [huv]; exact dvd_add hqv hqt
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqu hqv))
  set s := 2 * v + t
  set Q := v ^ 2 + v * t + t ^ 2
  have hfac : s * Q = w ^ p := by
    calc s * Q = (v + t) ^ 3 + v ^ 3 := by dsimp only [s, Q]; ring
      _ = u ^ 3 + v ^ 3 := by rw [← huv]
      _ = w ^ p := heq
  have h4Q : 4 * Q = s ^ 2 + 3 * t ^ 2 := by dsimp only [s, Q]; ring
  have hQ_odd : Q % 2 = 1 := phi3_sum_odd hvt
  have hQ_ge3 : 3 ≤ Q := by
    have h1' : 1 ≤ v ^ 2 := pow_pos hv 2
    have h2' : 1 ≤ v * t := Nat.mul_pos hv htpos
    have h3' : 1 ≤ t ^ 2 := pow_pos htpos 2
    dsimp only [Q]
    omega
  have hQ_primes : ∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ Q → q % 6 = 1 := by
    intro q hq hq3 hqQ
    have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨m, hm⟩ := hqQ; omega
    have hdvd4 : q ∣ s ^ 2 + 3 * t ^ 2 := by rw [← h4Q]; exact dvd_mul_of_dvd_right hqQ 4
    have hqt : ¬ q ∣ t := by
      intro hqt
      have hqv2 : q ∣ v ^ 2 := by
        have hsplit : Q = v ^ 2 + t * (v + t) := by dsimp only [Q]; ring
        rw [hsplit] at hqQ
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqt _)).mp hqQ
      have hqv : q ∣ v := hq.dvd_of_dvd_pow hqv2
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hvt.gcd_eq_one ▸ Nat.dvd_gcd hqv hqt))
    exact prime_mod_six_of_dvd_sq_add_three_sq hq hq2 hq3 hqt hdvd4
  have hcommon : ∀ q : ℕ, q.Prime → q ∣ s → q ∣ Q → q = 3 := by
    intro q hq hqs hqQ
    have hq3t2 : q ∣ 3 * t ^ 2 := by
      have hdvd4 : q ∣ s ^ 2 + 3 * t ^ 2 := by rw [← h4Q]; exact dvd_mul_of_dvd_right hqQ 4
      exact (Nat.dvd_add_right (dvd_pow hqs (by decide : 2 ≠ 0))).mp hdvd4
    rcases hq.dvd_mul.mp hq3t2 with hq3 | hqt2
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1' | h3'
      · exact absurd h1' hq.ne_one
      · exact h3'
    · exfalso
      have hqt : q ∣ t := hq.dvd_of_dvd_pow hqt2
      have hq2v : q ∣ 2 * v := (Nat.dvd_add_left hqt).mp hqs
      have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨m, hm⟩ := hqQ; omega
      rcases hq.dvd_mul.mp hq2v with hq_2 | hqv
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hq_2 with h1' | h2'
        · exact hq.ne_one h1'
        · exact hq2 h2'
      · exact hq.ne_one (Nat.eq_one_of_dvd_one (hvt.gcd_eq_one ▸ Nat.dvd_gcd hqv hqt))
  by_cases h3s : 3 ∣ s
  · obtain ⟨s', hs'⟩ := h3s
    have h3t : ¬ 3 ∣ t := by
      intro h3t
      have h3_2v : 3 ∣ 2 * v := (Nat.dvd_add_left h3t).mp ⟨s', hs'⟩
      rcases Nat.prime_three.dvd_mul.mp h3_2v with h32 | h3v
      · exact absurd h32 (by decide)
      · have hg := Nat.dvd_gcd h3v h3t
        rw [hvt.gcd_eq_one] at hg
        exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
    have h3Q : 3 ∣ Q := by
      have h3_4Q : 3 ∣ 4 * Q := by
        rw [h4Q, hs']
        exact ⟨3 * s' ^ 2 + t ^ 2, by ring⟩
      rcases Nat.prime_three.dvd_mul.mp h3_4Q with h34 | h3Q
      · exact absurd h34 (by decide)
      · exact h3Q
    obtain ⟨Q', hQ'⟩ := h3Q
    have h4Q' : 4 * Q' = 3 * s' ^ 2 + t ^ 2 := by
      have h1' : 3 * (4 * Q') = 3 * (3 * s' ^ 2 + t ^ 2) := by
        calc 3 * (4 * Q') = 4 * (3 * Q') := by ring
          _ = 4 * Q := by rw [← hQ']
          _ = s ^ 2 + 3 * t ^ 2 := h4Q
          _ = (3 * s') ^ 2 + 3 * t ^ 2 := by rw [hs']
          _ = 3 * (3 * s' ^ 2 + t ^ 2) := by ring
      omega
    have h3Q' : ¬ 3 ∣ Q' := by
      intro h3Q'
      have h3t2 : 3 ∣ t ^ 2 := by
        have hsum : 3 ∣ 3 * s' ^ 2 + t ^ 2 := by rw [← h4Q']; exact dvd_mul_of_dvd_right h3Q' 4
        exact (Nat.dvd_add_right (dvd_mul_right 3 _)).mp hsum
      exact h3t (Nat.prime_three.dvd_of_dvd_pow h3t2)
    have hcop_3sQ' : (3 * s).Coprime Q' := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hq3s hqQ'
      have hqQ : q ∣ Q := by rw [hQ']; exact dvd_mul_of_dvd_right hqQ' 3
      rcases hq.dvd_mul.mp hq3s with hq3 | hqs
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1' | h3'
        · exact hq.ne_one h1'
        · subst h3'
          exact h3Q' hqQ'
      · have hq3' := hcommon q hq hqs hqQ
        subst hq3'
        exact h3Q' hqQ'
    have hfac' : (3 * s) * Q' = w ^ p := by
      calc (3 * s) * Q' = s * (3 * Q') := by ring
        _ = s * Q := by rw [← hQ']
        _ = w ^ p := hfac
    obtain ⟨c1, b, hc1, hb, _, hc1b⟩ := coprime_mul_eq_pow hp.ne_zero hcop_3sQ' hfac'
    have h3c1 : 3 ∣ c1 := Nat.prime_three.dvd_of_dvd_pow (by rw [← hc1]; exact dvd_mul_right 3 s)
    obtain ⟨a, ha⟩ := h3c1
    have hs_eq : s = 3 ^ (p - 1) * a ^ p := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      calc 3 * s = c1 ^ p := hc1
        _ = (3 * a) ^ p := by rw [ha]
        _ = 3 ^ p * a ^ p := mul_pow 3 a p
        _ = 3 * (3 ^ (p - 1) * a ^ p) := by
            rw [show 3 ^ p = 3 * 3 ^ (p - 1) by rw [← pow_succ', show p - 1 + 1 = p by omega]]
            ring
    have hs'_eq : s' = 3 ^ (p - 2) * a ^ p := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      calc 3 * s' = s := hs'.symm
        _ = 3 ^ (p - 1) * a ^ p := hs_eq
        _ = 3 * (3 ^ (p - 2) * a ^ p) := by
            rw [show 3 ^ (p - 1) = 3 * 3 ^ (p - 2) by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]]
            ring
    have hapos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [ha0, zero_pow hp.ne_zero, mul_zero] at hs_eq
      omega
    have hab : a.Coprime b := by
      rw [ha] at hc1b
      exact hc1b.coprime_dvd_left ⟨3, by ring⟩
    have h3b : ¬ 3 ∣ b := fun h => h3Q' (by rw [hb]; exact dvd_pow h hp.ne_zero)
    have htb : t.Coprime b := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqt hqb
      have hqQ' : q ∣ Q' := by rw [hb]; exact dvd_pow hqb hp.ne_zero
      have hq3s'2 : q ∣ 3 * s' ^ 2 := by
        have hsum : q ∣ 3 * s' ^ 2 + t ^ 2 := by rw [← h4Q']; exact dvd_mul_of_dvd_right hqQ' 4
        exact (Nat.dvd_add_left (dvd_pow hqt (by decide : 2 ≠ 0))).mp hsum
      rcases hq.dvd_mul.mp hq3s'2 with hq3 | hqs'2
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1' | h3'
        · exact hq.ne_one h1'
        · subst h3'
          exact h3b hqb
      · have hqs' : q ∣ s' := hq.dvd_of_dvd_pow hqs'2
        have hqs : q ∣ s := by rw [hs']; exact dvd_mul_of_dvd_right hqs' 3
        have hqQ : q ∣ Q := by rw [hQ']; exact dvd_mul_of_dvd_right hqQ' 3
        have hq3' := hcommon q hq hqs hqQ
        subst hq3'
        exact h3b hqb
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
      intro q hq hqb
      have hq3 : q ≠ 3 := by rintro rfl; exact h3b hqb
      have hqQ : q ∣ Q := by rw [hQ', hb]; exact dvd_mul_of_dvd_right (dvd_pow hqb hp.ne_zero) 3
      exact hQ_primes q hq hq3 hqQ
    have hQ'_ge2 : 2 ≤ Q' := by
      have hs'pos : 0 < s' := by
        by_contra h0
        have hs'0 : s' = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hs'0, mul_zero] at hs'
        omega
      have h1' : 1 ≤ s' ^ 2 := pow_pos hs'pos 2
      have h2' : 1 ≤ t ^ 2 := pow_pos htpos 2
      have h4_le : 4 ≤ 4 * Q' := by omega
      by_cases hQ'1 : Q' = 1
      · rw [hQ'1] at h4Q'
        have hs'1 : s' = 1 := by
          by_contra hne
          have h4 : 2 ^ 2 ≤ s' ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ s') 2
          norm_num at h4
          omega
        have h3eq : 3 ^ (p - 1) * a ^ p = 3 := by rw [← hs_eq, hs', hs'1]
        have h3pow : 3 ^ 4 ≤ 3 ^ (p - 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ p - 1)
        have ha1 : 1 ≤ a ^ p := pow_pos hapos p
        have hmul : 3 ^ 4 * 1 ≤ 3 ^ (p - 1) * a ^ p := Nat.mul_le_mul h3pow ha1
        norm_num at hmul
        omega
      · omega
    have hbpos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [hb0, zero_pow hp.ne_zero] at hb
      omega
    have hb_ne1 : b ≠ 1 := by
      rintro rfl
      rw [one_pow] at hb
      omega
    have hb_ge7 : 7 ≤ b := by
      have hq := Nat.minFac_prime hb_ne1
      have hqdvd := Nat.minFac_dvd b
      have hq7 : 7 ≤ b.minFac := prime_ge_7_of_mod_six hq (hb_primes b.minFac hq hqdvd)
      exact le_trans hq7 (Nat.minFac_le hbpos)
    have hb_mod6 : b % 6 = 1 := mod_six_eq_one_of_prime_factors b hbpos hb_primes
    have hb_odd : Odd b := ⟨b / 2, by omega⟩
    have hdescent : 4 * b ^ p = 3 ^ (2 * p - 3) * a ^ (2 * p) + t ^ 2 := by
      calc 4 * b ^ p = 4 * Q' := by rw [← hb]
        _ = 3 * s' ^ 2 + t ^ 2 := h4Q'
        _ = 3 * (3 ^ (p - 2) * a ^ p) ^ 2 + t ^ 2 := by rw [hs'_eq]
        _ = (3 * (3 ^ (p - 2)) ^ 2) * (a ^ p) ^ 2 + t ^ 2 := by ring
        _ = 3 ^ (2 * p - 3) * a ^ (2 * p) + t ^ 2 := by
            rw [← pow_mul, ← pow_mul, ← pow_succ', show (p - 2) * 2 + 1 = 2 * p - 3 by omega,
                show p * 2 = 2 * p by ring]
    have hpar := parity_ram_33p hp5 hb_odd hdescent
    have ht_ne : t ≠ 3 ^ (p - 1) * a ^ p := by
      rw [← hs_eq]
      dsimp only [s]
      omega
    exact h2 p a b t hp hp5 hapos hb_ge7 htpos ht_ne hab htb h3b h3t hb_mod6 hb_odd hb_primes
      hpar hdescent
  · have hcop_sQ : s.Coprime Q := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqs hqQ
      have hq3 := hcommon q hq hqs hqQ
      subst hq3
      exact h3s hqs
    obtain ⟨a, b, ha, hb, _, hab⟩ := coprime_mul_eq_pow hp.ne_zero hcop_sQ hfac
    have hapos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [ha0, zero_pow hp.ne_zero] at ha
      omega
    have h3a : ¬ 3 ∣ a := fun h => h3s (by rw [ha]; exact dvd_pow h hp.ne_zero)
    have h3b : ¬ 3 ∣ b := by
      intro h3b
      have h3Q : 3 ∣ Q := by rw [hb]; exact dvd_pow h3b hp.ne_zero
      have h3s2 : 3 ∣ s ^ 2 := by
        have hsum : 3 ∣ s ^ 2 + 3 * t ^ 2 := by rw [← h4Q]; exact dvd_mul_of_dvd_right h3Q 4
        exact (Nat.dvd_add_left (dvd_mul_right 3 _)).mp hsum
      exact h3s (Nat.prime_three.dvd_of_dvd_pow h3s2)
    have htb : t.Coprime b := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqt hqb
      have hqQ : q ∣ Q := by rw [hb]; exact dvd_pow hqb hp.ne_zero
      have hqs2 : q ∣ s ^ 2 := by
        have hsum : q ∣ s ^ 2 + 3 * t ^ 2 := by rw [← h4Q]; exact dvd_mul_of_dvd_right hqQ 4
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hqt (by decide : 2 ≠ 0)) 3)).mp hsum
      have hqs : q ∣ s := hq.dvd_of_dvd_pow hqs2
      have hq3 := hcommon q hq hqs hqQ
      subst hq3
      exact h3b hqb
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
      intro q hq hqb
      have hq3 : q ≠ 3 := by rintro rfl; exact h3b hqb
      have hqQ : q ∣ Q := by rw [hb]; exact dvd_pow hqb hp.ne_zero
      exact hQ_primes q hq hq3 hqQ
    have hbpos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [hb0, zero_pow hp.ne_zero] at hb
      omega
    have hb_ne1 : b ≠ 1 := by
      rintro rfl
      rw [one_pow] at hb
      omega
    have hb_ge7 : 7 ≤ b := by
      have hq := Nat.minFac_prime hb_ne1
      have hqdvd := Nat.minFac_dvd b
      have hq7 : 7 ≤ b.minFac := prime_ge_7_of_mod_six hq (hb_primes b.minFac hq hqdvd)
      exact le_trans hq7 (Nat.minFac_le hbpos)
    have hb_mod6 : b % 6 = 1 := mod_six_eq_one_of_prime_factors b hbpos hb_primes
    have hb_odd : Odd b := ⟨b / 2, by omega⟩
    have hdescent : 4 * b ^ p = a ^ (2 * p) + 3 * t ^ 2 := by
      calc 4 * b ^ p = 4 * Q := by rw [← hb]
        _ = s ^ 2 + 3 * t ^ 2 := h4Q
        _ = (a ^ p) ^ 2 + 3 * t ^ 2 := by rw [ha]
        _ = a ^ (2 * p) + 3 * t ^ 2 := by rw [← pow_mul, show p * 2 = 2 * p by ring]
    have hpar := parity_unram_33p hp5 hb_odd hdescent
    have ht_ne : t ≠ a ^ p := by
      rw [← ha]
      dsimp only [s]
      omega
    exact h1 p a b t hp hp5 hapos hb_ge7 htpos ht_ne hab htb h3a h3b hb_mod6 hb_odd hb_primes
      hpar hdescent

private theorem solve_diff_33p (h1 : H1) (h2 : H2) {p u v w : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hv : 0 < v) (hvu : v < u) (hcop : u.Coprime v)
    (heq : u ^ 3 = v ^ 3 + w ^ p) : False := by
  set d := u - v
  have hdpos : 0 < d := by omega
  have huv : u = v + d := by omega
  have hvd : v.Coprime d := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqv hqd
    have hqu : q ∣ u := by rw [huv]; exact dvd_add hqv hqd
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqu hqv))
  set Q := 3 * v ^ 2 + 3 * v * d + d ^ 2
  have hfac : d * Q = w ^ p := by
    have h1' : d * Q + v ^ 3 = v ^ 3 + w ^ p := by
      calc d * Q + v ^ 3 = (v + d) ^ 3 := by dsimp only [Q]; ring
        _ = u ^ 3 := by rw [← huv]
        _ = v ^ 3 + w ^ p := heq
    omega
  set s := 2 * v + d
  have hspos : 0 < s := by omega
  have h4Q : 4 * Q = d ^ 2 + 3 * s ^ 2 := by dsimp only [Q, s]; ring
  have hQ_odd : Q % 2 = 1 := phi3_diff_odd hvd
  have hQ_ge7 : 7 ≤ Q := by
    have h1' : 1 ≤ v ^ 2 := pow_pos hv 2
    have h2' : 1 ≤ v * d := Nat.mul_pos hv hdpos
    have h3' : 1 ≤ d ^ 2 := pow_pos hdpos 2
    have h3vd : 3 * v * d = 3 * (v * d) := by ring
    dsimp only [Q]
    omega
  have hQ_primes : ∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ Q → q % 6 = 1 := by
    intro q hq hq3 hqQ
    have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨m, hm⟩ := hqQ; omega
    have hdvd4 : q ∣ d ^ 2 + 3 * s ^ 2 := by rw [← h4Q]; exact dvd_mul_of_dvd_right hqQ 4
    have hqs : ¬ q ∣ s := by
      intro hqs
      have hqd2 : q ∣ d ^ 2 :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hqs (by decide : 2 ≠ 0)) 3)).mp hdvd4
      have hqd : q ∣ d := hq.dvd_of_dvd_pow hqd2
      have hq2v : q ∣ 2 * v := (Nat.dvd_add_left hqd).mp hqs
      rcases hq.dvd_mul.mp hq2v with hq_2 | hqv
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hq_2 with h1' | h2'
        · exact hq.ne_one h1'
        · exact hq2 h2'
      · exact hq.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hqv hqd))
    exact prime_mod_six_of_dvd_sq_add_three_sq hq hq2 hq3 hqs hdvd4
  have hcommon : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = 3 := by
    intro q hq hqd hqQ
    have hq3v2 : q ∣ 3 * v ^ 2 := by
      have hsplit : Q = 3 * v ^ 2 + d * (3 * v + d) := by dsimp only [Q]; ring
      rw [hsplit] at hqQ
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqd _)).mp hqQ
    rcases hq.dvd_mul.mp hq3v2 with hq3 | hqv2
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1' | h3'
      · exact absurd h1' hq.ne_one
      · exact h3'
    · exfalso
      have hqv : q ∣ v := hq.dvd_of_dvd_pow hqv2
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hqv hqd))
  by_cases h3d : 3 ∣ d
  · obtain ⟨d', hd'⟩ := h3d
    have h3v : ¬ 3 ∣ v := by
      intro h3v
      have hg := Nat.dvd_gcd h3v ⟨d', hd'⟩
      rw [hvd.gcd_eq_one] at hg
      exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
    set Q' := v ^ 2 + 3 * v * d' + 3 * d' ^ 2
    have hQQ' : Q = 3 * Q' := by dsimp only [Q, Q']; rw [hd']; ring
    have h4Q' : 4 * Q' = 3 * d' ^ 2 + s ^ 2 := by dsimp only [Q', s]; rw [hd']; ring
    have h3Q' : ¬ 3 ∣ Q' := by
      intro h3Q'
      have h3v2 : 3 ∣ v ^ 2 := by
        have hsplit : Q' = v ^ 2 + 3 * (v * d' + d' ^ 2) := by dsimp only [Q']; ring
        rw [hsplit] at h3Q'
        exact (Nat.dvd_add_left (dvd_mul_right 3 _)).mp h3Q'
      exact h3v (Nat.prime_three.dvd_of_dvd_pow h3v2)
    have h3s : ¬ 3 ∣ s := by
      intro h3s
      have h3_2v : 3 ∣ 2 * v := (Nat.dvd_add_left ⟨d', hd'⟩).mp h3s
      rcases Nat.prime_three.dvd_mul.mp h3_2v with h32 | h3v'
      · exact absurd h32 (by decide)
      · exact h3v h3v'
    have hcop_3dQ' : (3 * d).Coprime Q' := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hq3d hqQ'
      have hqQ : q ∣ Q := by rw [hQQ']; exact dvd_mul_of_dvd_right hqQ' 3
      rcases hq.dvd_mul.mp hq3d with hq3 | hqd
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1' | h3'
        · exact hq.ne_one h1'
        · subst h3'
          exact h3Q' hqQ'
      · have hq3' := hcommon q hq hqd hqQ
        subst hq3'
        exact h3Q' hqQ'
    have hfac' : (3 * d) * Q' = w ^ p := by
      calc (3 * d) * Q' = d * (3 * Q') := by ring
        _ = d * Q := by rw [← hQQ']
        _ = w ^ p := hfac
    obtain ⟨c1, b, hc1, hb, _, hc1b⟩ := coprime_mul_eq_pow hp.ne_zero hcop_3dQ' hfac'
    have h3c1 : 3 ∣ c1 := Nat.prime_three.dvd_of_dvd_pow (by rw [← hc1]; exact dvd_mul_right 3 d)
    obtain ⟨a, ha⟩ := h3c1
    have hd_eq : d = 3 ^ (p - 1) * a ^ p := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      calc 3 * d = c1 ^ p := hc1
        _ = (3 * a) ^ p := by rw [ha]
        _ = 3 ^ p * a ^ p := mul_pow 3 a p
        _ = 3 * (3 ^ (p - 1) * a ^ p) := by
            rw [show 3 ^ p = 3 * 3 ^ (p - 1) by rw [← pow_succ', show p - 1 + 1 = p by omega]]
            ring
    have hd'_eq : d' = 3 ^ (p - 2) * a ^ p := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      calc 3 * d' = d := hd'.symm
        _ = 3 ^ (p - 1) * a ^ p := hd_eq
        _ = 3 * (3 ^ (p - 2) * a ^ p) := by
            rw [show 3 ^ (p - 1) = 3 * 3 ^ (p - 2) by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]]
            ring
    have hapos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [ha0, zero_pow hp.ne_zero, mul_zero] at hd_eq
      omega
    have hab : a.Coprime b := by
      rw [ha] at hc1b
      exact hc1b.coprime_dvd_left ⟨3, by ring⟩
    have h3b : ¬ 3 ∣ b := fun h => h3Q' (by rw [hb]; exact dvd_pow h hp.ne_zero)
    have hsb : s.Coprime b := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqs hqb
      have hqQ' : q ∣ Q' := by rw [hb]; exact dvd_pow hqb hp.ne_zero
      have hq3d'2 : q ∣ 3 * d' ^ 2 := by
        have hsum : q ∣ 3 * d' ^ 2 + s ^ 2 := by rw [← h4Q']; exact dvd_mul_of_dvd_right hqQ' 4
        exact (Nat.dvd_add_left (dvd_pow hqs (by decide : 2 ≠ 0))).mp hsum
      rcases hq.dvd_mul.mp hq3d'2 with hq3 | hqd'2
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1' | h3'
        · exact hq.ne_one h1'
        · subst h3'
          exact h3b hqb
      · have hqd' : q ∣ d' := hq.dvd_of_dvd_pow hqd'2
        have hqd : q ∣ d := by rw [hd']; exact dvd_mul_of_dvd_right hqd' 3
        have hqQ : q ∣ Q := by rw [hQQ']; exact dvd_mul_of_dvd_right hqQ' 3
        have hq3' := hcommon q hq hqd hqQ
        subst hq3'
        exact h3b hqb
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
      intro q hq hqb
      have hq3 : q ≠ 3 := by rintro rfl; exact h3b hqb
      have hqQ : q ∣ Q := by rw [hQQ', hb]; exact dvd_mul_of_dvd_right (dvd_pow hqb hp.ne_zero) 3
      exact hQ_primes q hq hq3 hqQ
    have hbpos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [hb0, zero_pow hp.ne_zero] at hb
      omega
    have hb_ne1 : b ≠ 1 := by
      rintro rfl
      rw [one_pow] at hb
      omega
    have hb_ge7 : 7 ≤ b := by
      have hq := Nat.minFac_prime hb_ne1
      have hqdvd := Nat.minFac_dvd b
      have hq7 : 7 ≤ b.minFac := prime_ge_7_of_mod_six hq (hb_primes b.minFac hq hqdvd)
      exact le_trans hq7 (Nat.minFac_le hbpos)
    have hb_mod6 : b % 6 = 1 := mod_six_eq_one_of_prime_factors b hbpos hb_primes
    have hb_odd : Odd b := ⟨b / 2, by omega⟩
    have hdescent : 4 * b ^ p = 3 ^ (2 * p - 3) * a ^ (2 * p) + s ^ 2 := by
      calc 4 * b ^ p = 4 * Q' := by rw [← hb]
        _ = 3 * d' ^ 2 + s ^ 2 := h4Q'
        _ = 3 * (3 ^ (p - 2) * a ^ p) ^ 2 + s ^ 2 := by rw [hd'_eq]
        _ = (3 * (3 ^ (p - 2)) ^ 2) * (a ^ p) ^ 2 + s ^ 2 := by ring
        _ = 3 ^ (2 * p - 3) * a ^ (2 * p) + s ^ 2 := by
            rw [← pow_mul, ← pow_mul, ← pow_succ', show (p - 2) * 2 + 1 = 2 * p - 3 by omega,
                show p * 2 = 2 * p by ring]
    have hpar := parity_ram_33p hp5 hb_odd hdescent
    have hs_ne : s ≠ 3 ^ (p - 1) * a ^ p := by
      rw [← hd_eq]
      dsimp only [s]
      omega
    exact h2 p a b s hp hp5 hapos hb_ge7 hspos hs_ne hab hsb h3b h3s hb_mod6 hb_odd hb_primes
      hpar hdescent
  · have hcop_dQ : d.Coprime Q := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqd hqQ
      have hq3 := hcommon q hq hqd hqQ
      subst hq3
      exact h3d hqd
    obtain ⟨a, b, ha, hb, _, hab⟩ := coprime_mul_eq_pow hp.ne_zero hcop_dQ hfac
    have hapos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [ha0, zero_pow hp.ne_zero] at ha
      omega
    have h3a : ¬ 3 ∣ a := fun h => h3d (by rw [ha]; exact dvd_pow h hp.ne_zero)
    have h3b : ¬ 3 ∣ b := by
      intro h3b
      have h3Q : 3 ∣ Q := by rw [hb]; exact dvd_pow h3b hp.ne_zero
      have h3d2 : 3 ∣ d ^ 2 := by
        have hsum : 3 ∣ d ^ 2 + 3 * s ^ 2 := by rw [← h4Q]; exact dvd_mul_of_dvd_right h3Q 4
        exact (Nat.dvd_add_left (dvd_mul_right 3 _)).mp hsum
      exact h3d (Nat.prime_three.dvd_of_dvd_pow h3d2)
    have hsb : s.Coprime b := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqs hqb
      have hqQ : q ∣ Q := by rw [hb]; exact dvd_pow hqb hp.ne_zero
      have hqd2 : q ∣ d ^ 2 := by
        have hsum : q ∣ d ^ 2 + 3 * s ^ 2 := by rw [← h4Q]; exact dvd_mul_of_dvd_right hqQ 4
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hqs (by decide : 2 ≠ 0)) 3)).mp hsum
      have hqd : q ∣ d := hq.dvd_of_dvd_pow hqd2
      have hq3 := hcommon q hq hqd hqQ
      subst hq3
      exact h3b hqb
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
      intro q hq hqb
      have hq3 : q ≠ 3 := by rintro rfl; exact h3b hqb
      have hqQ : q ∣ Q := by rw [hb]; exact dvd_pow hqb hp.ne_zero
      exact hQ_primes q hq hq3 hqQ
    have hbpos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
      rw [hb0, zero_pow hp.ne_zero] at hb
      omega
    have hb_ne1 : b ≠ 1 := by
      rintro rfl
      rw [one_pow] at hb
      omega
    have hb_ge7 : 7 ≤ b := by
      have hq := Nat.minFac_prime hb_ne1
      have hqdvd := Nat.minFac_dvd b
      have hq7 : 7 ≤ b.minFac := prime_ge_7_of_mod_six hq (hb_primes b.minFac hq hqdvd)
      exact le_trans hq7 (Nat.minFac_le hbpos)
    have hb_mod6 : b % 6 = 1 := mod_six_eq_one_of_prime_factors b hbpos hb_primes
    have hb_odd : Odd b := ⟨b / 2, by omega⟩
    have hdescent : 4 * b ^ p = a ^ (2 * p) + 3 * s ^ 2 := by
      calc 4 * b ^ p = 4 * Q := by rw [← hb]
        _ = d ^ 2 + 3 * s ^ 2 := h4Q
        _ = (a ^ p) ^ 2 + 3 * s ^ 2 := by rw [ha]
        _ = a ^ (2 * p) + 3 * s ^ 2 := by rw [← pow_mul, show p * 2 = 2 * p by ring]
    have hpar := parity_unram_33p hp5 hb_odd hdescent
    have hs_ne : s ≠ a ^ p := by
      rw [← ha]
      dsimp only [s]
      omega
    exact h1 p a b s hp hp5 hapos hb_ge7 hspos hs_ne hab hsb h3a h3b hb_mod6 hb_odd hb_primes
      hpar hdescent

private theorem int_cube_neg_of_neg {x : ℤ} (hx : x < 0) : x ^ 3 < 0 := by
  have hpos : 0 < -x := by omega
  have hpow : 0 < (-x) ^ 3 := pow_pos hpos 3
  rw [Odd.neg_pow (by decide : Odd 3)] at hpow
  omega

private theorem solve_33p_int_pos_c (h1 : H1) (h2 : H2) {p : ℕ} {a b c : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c)
    (hcop : a.natAbs.Coprime b.natAbs) (heq : a ^ 3 + b ^ 3 = c ^ p) : False := by
  set w : ℕ := c.natAbs
  have hw_eq : (w : ℤ) = c := by dsimp only [w]; rw [Int.natCast_natAbs, abs_of_pos hc]
  have hwpos : 0 < w := by omega
  have ha_sign : 0 < a ∨ a < 0 := lt_or_gt_of_ne ha.symm
  have hb_sign : 0 < b ∨ b < 0 := lt_or_gt_of_ne hb.symm
  rcases ha_sign with ha_pos | ha_neg <;> rcases hb_sign with hb_pos | hb_neg
  · set u : ℕ := a.natAbs
    set v : ℕ := b.natAbs
    have hu_eq : (u : ℤ) = a := by dsimp only [u]; rw [Int.natCast_natAbs, abs_of_pos ha_pos]
    have hv_eq : (v : ℤ) = b := by dsimp only [v]; rw [Int.natCast_natAbs, abs_of_pos hb_pos]
    have hupos : 0 < u := by omega
    have hvpos : 0 < v := by omega
    have hnat : u ^ 3 + v ^ 3 = w ^ p := by
      have hZ : (u : ℤ) ^ 3 + (v : ℤ) ^ 3 = (w : ℤ) ^ p := by rw [hu_eq, hv_eq, hw_eq]; exact heq
      exact_mod_cast hZ
    by_cases huv_eq : u = v
    · rw [← huv_eq] at hcop hnat
      have hu1 : u = 1 := by
        have hg := hcop.gcd_eq_one
        rw [Nat.gcd_self] at hg
        exact hg
      rw [hu1] at hnat
      norm_num at hnat
      exact pow_ne_two_of_ge_five hp5 hnat.symm
    · rcases lt_or_gt_of_ne huv_eq with huv | hvu
      · exact solve_sum_33p h1 h2 hp hp5 hupos huv hcop.symm (by rw [add_comm]; exact hnat)
      · exact solve_sum_33p h1 h2 hp hp5 hvpos hvu hcop hnat
  · set u : ℕ := a.natAbs
    set v : ℕ := b.natAbs
    have hu_eq : (u : ℤ) = a := by dsimp only [u]; rw [Int.natCast_natAbs, abs_of_pos ha_pos]
    have hv_eq : -(v : ℤ) = b := by
      have : (v : ℤ) = -b := by dsimp only [v]; rw [Int.natCast_natAbs, abs_of_neg hb_neg]
      omega
    have hvpos : 0 < v := by omega
    have hnat : u ^ 3 = v ^ 3 + w ^ p := by
      have hZ : (u : ℤ) ^ 3 = (v : ℤ) ^ 3 + (w : ℤ) ^ p := by
        rw [← hu_eq, ← hv_eq, ← hw_eq, Odd.neg_pow (by decide : Odd 3)] at heq
        linarith only [heq]
      exact_mod_cast hZ
    have hvu : v < u := by
      have hwp : 0 < w ^ p := pow_pos hwpos p
      have hlt : v ^ 3 < u ^ 3 := by omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp hlt
    exact solve_diff_33p h1 h2 hp hp5 hvpos hvu hcop hnat
  · set u : ℕ := b.natAbs
    set v : ℕ := a.natAbs
    have hu_eq : (u : ℤ) = b := by dsimp only [u]; rw [Int.natCast_natAbs, abs_of_pos hb_pos]
    have hv_eq : -(v : ℤ) = a := by
      have : (v : ℤ) = -a := by dsimp only [v]; rw [Int.natCast_natAbs, abs_of_neg ha_neg]
      omega
    have hvpos : 0 < v := by omega
    have hnat : u ^ 3 = v ^ 3 + w ^ p := by
      have hZ : (u : ℤ) ^ 3 = (v : ℤ) ^ 3 + (w : ℤ) ^ p := by
        rw [← hv_eq, ← hu_eq, ← hw_eq, Odd.neg_pow (by decide : Odd 3)] at heq
        linarith only [heq]
      exact_mod_cast hZ
    have hvu : v < u := by
      have hwp : 0 < w ^ p := pow_pos hwpos p
      have hlt : v ^ 3 < u ^ 3 := by omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp hlt
    exact solve_diff_33p h1 h2 hp hp5 hvpos hvu hcop.symm hnat
  · have ha3 : a ^ 3 < 0 := int_cube_neg_of_neg ha_neg
    have hb3 : b ^ 3 < 0 := int_cube_neg_of_neg hb_neg
    have hcp : 0 < c ^ p := pow_pos hc p
    linarith only [ha3, hb3, hcp, heq]

end Helpers

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R2.H3 := by
  intro h1 h2 p a b c hp hp5 ha hb hc heq
  by_contra hnone
  have hcop : a.natAbs.Coprime b.natAbs := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqa hqb
    have hqaZ : (q : ℤ) ∣ a := Int.natCast_dvd.mpr hqa
    have hqbZ : (q : ℤ) ∣ b := Int.natCast_dvd.mpr hqb
    have hqcp : (q : ℤ) ∣ c ^ p := by
      rw [← heq]
      exact dvd_add (dvd_pow hqaZ (by decide : 3 ≠ 0)) (dvd_pow hqbZ (by decide : 3 ≠ 0))
    have hqc : (q : ℤ) ∣ c := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqcp
    exact hnone ⟨q, hq, hqaZ, hqbZ, hqc⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases lt_or_gt_of_ne hc.symm with hc_pos | hc_neg
  · exact solve_33p_int_pos_c h1 h2 hp hp5 ha hb hc_pos hcop heq
  · have hneg_eq : (-a) ^ 3 + (-b) ^ 3 = (-c) ^ p := by
      rw [Odd.neg_pow (by decide : Odd 3), Odd.neg_pow (by decide : Odd 3), Odd.neg_pow hodd]
      linarith only [heq]
    have hcop_neg : (-a).natAbs.Coprime (-b).natAbs := by
      simpa only [Int.natAbs_neg] using hcop
    exact solve_33p_int_pos_c h1 h2 hp hp5 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (by omega) hcop_neg hneg_eq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1
