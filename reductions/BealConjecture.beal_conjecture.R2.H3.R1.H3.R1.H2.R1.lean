import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H2
-- Credit: @njridings
-- Full Barlow-Abel coprime factorization, 3-adic/7-adic ramification splitting, and cyclotomic
-- prime-support descent for both positive-difference specializations u^n = v^n + w^m with
-- (n, m) in {(3, 7), (7, 3)}:
--   H1: (3, 3, 7) unramified (3 nmid u - v): 4 * b^7 != a^14 + 3 * s^2, 7 <= b, b % 6 = 1,
--       all prime factors q | b satisfy q % 6 = 1.
--   H2: (3, 3, 7) ramified (3 | u - v): 4 * b^7 != s^2 + 177147 * a^14, 7 <= b, b % 6 = 1,
--       all prime factors q | b satisfy q % 6 = 1.
--   H3: (7, 7, 3) unramified (7 nmid u - v): (v + a^3)^7 != v^7 + (a * b)^3, 29 <= b,
--       b % 14 = 1, all prime factors q | b satisfy q % 14 = 1.
--   H4: (7, 7, 3) ramified (7 | u - v): (v + 49 * a^3)^7 != v^7 + (7 * a * b)^3, 29 <= b,
--       b % 14 = 1, all prime factors q | b satisfy q % 14 = 1.

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1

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

private theorem mod_eq_one_of_prime_factors_mod {m : ℕ} (hm : 1 < m) :
    ∀ b : ℕ, 0 < b → (∀ q : ℕ, q.Prime → q ∣ b → q % m = 1) → b % m = 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hq
    by_cases hb1 : b = 1
    · rw [hb1]
      exact Nat.mod_eq_of_lt hm
    · have hp : b.minFac.Prime := Nat.minFac_prime hb1
      have hpdvd : b.minFac ∣ b := Nat.minFac_dvd b
      have hpmod : b.minFac % m = 1 := hq b.minFac hp hpdvd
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
      have hkmod : k % m = 1 :=
        ih k hklt hkpos (fun q hqp hqk =>
          hq q hqp (dvd_trans hqk ⟨b.minFac, by rw [mul_comm]; exact hk⟩))
      calc b % m = (b.minFac * k) % m := congrArg (· % m) hk
        _ = (b.minFac % m * (k % m)) % m := Nat.mul_mod b.minFac k m
        _ = (1 * 1) % m := by rw [hpmod, hkmod]
        _ = 1 % m := by norm_num
        _ = 1 := Nat.mod_eq_of_lt hm

private theorem prime_ge_7_of_mod_six {q : ℕ} (hq : q.Prime) (hm : q % 6 = 1) : 7 ≤ q := by
  by_contra hlt
  have h1 : q = 1 := by omega
  exact hq.ne_one h1

private theorem prime_ge_29_of_mod_fourteen {q : ℕ} (hq : q.Prime) (hm : q % 14 = 1) :
    29 ≤ q := by
  by_contra hlt
  have h1or15 : q = 1 ∨ q = 15 := by omega
  rcases h1or15 with rfl | rfl
  · exact hq.ne_one rfl
  · exact absurd hq (by decide)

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

private theorem phi3_diff_prime_mod_six {v d q : ℕ} (hcop : v.Coprime d)
    (hq : q.Prime) (hq3 : q ≠ 3) (hdvd : q ∣ 3 * v ^ 2 + 3 * v * d + d ^ 2) : q % 6 = 1 := by
  have hodd : (3 * v ^ 2 + 3 * v * d + d ^ 2) % 2 = 1 := phi3_diff_odd hcop
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hdvd
    omega
  have h4 : 4 * (3 * v ^ 2 + 3 * v * d + d ^ 2) = d ^ 2 + 3 * (2 * v + d) ^ 2 := by ring
  have hdvd4 : q ∣ d ^ 2 + 3 * (2 * v + d) ^ 2 := by
    rw [← h4]
    exact dvd_mul_of_dvd_right hdvd 4
  have hqs : ¬ q ∣ 2 * v + d := by
    intro hqs
    have hqd2 : q ∣ d ^ 2 :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hqs (by decide : 2 ≠ 0)) 3)).mp hdvd4
    have hqd : q ∣ d := hq.dvd_of_dvd_pow hqd2
    have hq2v : q ∣ 2 * v := (Nat.dvd_add_left hqd).mp hqs
    rcases hq.dvd_mul.mp hq2v with hq_2 | hqv
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hq_2 with h1 | h2'
      · exact hq.ne_one h1
      · exact hq2 h2'
    · exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqv hqd))
  exact prime_mod_six_of_dvd_sq_add_three_sq hq hq2 hq3 hqs hdvd4

private theorem phi7_diff_odd {v d : ℕ} (hcop : v.Coprime d) :
    (7 * v ^ 6 + 21 * v ^ 5 * d + 35 * v ^ 4 * d ^ 2 + 35 * v ^ 3 * d ^ 3 +
      21 * v ^ 2 * d ^ 4 + 7 * v * d ^ 5 + d ^ 6) % 2 = 1 := by
  set Q := 7 * v ^ 6 + 21 * v ^ 5 * d + 35 * v ^ 4 * d ^ 2 + 35 * v ^ 3 * d ^ 3 +
      21 * v ^ 2 * d ^ 4 + 7 * v * d ^ 5 + d ^ 6
  have hfac : d * Q + v ^ 7 = (v + d) ^ 7 := by dsimp only [Q]; ring
  have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hv2 with hv | hv <;> rcases hd2 with hd | hd
  · have hg := Nat.dvd_gcd (show 2 ∣ v by omega) (show 2 ∣ d by omega)
    rw [hcop.gcd_eq_one] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
  · have hv7 : v ^ 7 % 2 = 0 := by rw [Nat.pow_mod, hv, zero_pow (by decide : 7 ≠ 0), Nat.zero_mod]
    have hvd7 : (v + d) ^ 7 % 2 = 1 := by
      have hvd1 : (v + d) % 2 = 1 := by omega
      rw [Nat.pow_mod, hvd1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hdQ : (d * Q) % 2 = 1 := by omega
    rw [Nat.mul_mod, hd] at hdQ
    omega
  · obtain ⟨d', hd'⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
    have hQeq : Q = 7 * v ^ 6 + 2 * (21 * v ^ 5 * d' + 70 * v ^ 4 * d' ^ 2 +
        140 * v ^ 3 * d' ^ 3 + 168 * v ^ 2 * d' ^ 4 + 112 * v * d' ^ 5 + 32 * d' ^ 6) := by
      dsimp only [Q]
      rw [hd']
      ring
    have hv6 : v ^ 6 % 2 = 1 := by rw [Nat.pow_mod, hv, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    omega
  · have hv7 : v ^ 7 % 2 = 1 := by rw [Nat.pow_mod, hv, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hvd7 : (v + d) ^ 7 % 2 = 0 := by
      have hvd0 : (v + d) % 2 = 0 := by omega
      rw [Nat.pow_mod, hvd0, zero_pow (by decide : 7 ≠ 0), Nat.zero_mod]
    have hdQ : (d * Q) % 2 = 1 := by omega
    rw [Nat.mul_mod, hd] at hdQ
    omega

private theorem phi7_diff_prime_mod_fourteen {v d q : ℕ} (hcop : v.Coprime d)
    (hq : q.Prime) (hq7 : q ≠ 7)
    (hdvd : q ∣ 7 * v ^ 6 + 21 * v ^ 5 * d + 35 * v ^ 4 * d ^ 2 + 35 * v ^ 3 * d ^ 3 +
      21 * v ^ 2 * d ^ 4 + 7 * v * d ^ 5 + d ^ 6) : q % 14 = 1 := by
  set Q := 7 * v ^ 6 + 21 * v ^ 5 * d + 35 * v ^ 4 * d ^ 2 + 35 * v ^ 3 * d ^ 3 +
      21 * v ^ 2 * d ^ 4 + 7 * v * d ^ 5 + d ^ 6
  have hodd : Q % 2 = 1 := phi7_diff_odd hcop
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hdvd
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hdvd
  have hfac : ((v : ZMod q) + (d : ZMod q)) ^ 7 = (v : ZMod q) ^ 7 := by
    have hnat : d * Q + v ^ 7 = (v + d) ^ 7 := by dsimp only [Q]; ring
    have hZ := congrArg (fun n : ℕ => (n : ZMod q)) hnat
    push_cast at hZ
    rw [hQ0, mul_zero, zero_add] at hZ
    exact hZ.symm
  have hv_ne : (v : ZMod q) ≠ 0 := by
    intro hv0
    have hqv : q ∣ v := (ZMod.natCast_eq_zero_iff v q).mp hv0
    have hqd6 : q ∣ d ^ 6 := by
      have hsplit : Q = v * (7 * v ^ 5 + 21 * v ^ 4 * d + 35 * v ^ 3 * d ^ 2 +
          35 * v ^ 2 * d ^ 3 + 21 * v * d ^ 4 + 7 * d ^ 5) + d ^ 6 := by dsimp only [Q]; ring
      rw [hsplit] at hdvd
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hqv _)).mp hdvd
    have hqd : q ∣ d := hq.dvd_of_dvd_pow hqd6
    exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqv hqd))
  have hne : (v : ZMod q) + (d : ZMod q) ≠ (v : ZMod q) := by
    intro heq
    have hd0 : (d : ZMod q) = 0 := by linear_combination heq
    have hqd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).mp hd0
    have hq7v6 : q ∣ 7 * v ^ 6 := by
      have hsplit : Q = 7 * v ^ 6 + d * (21 * v ^ 5 + 35 * v ^ 4 * d + 35 * v ^ 3 * d ^ 2 +
          21 * v ^ 2 * d ^ 3 + 7 * v * d ^ 4 + d ^ 5) := by dsimp only [Q]; ring
      rw [hsplit] at hdvd
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqd _)).mp hdvd
    rcases hq.dvd_mul.mp hq7v6 with hq_7 | hqv6
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hq_7 with h1 | h7'
      · exact hq.ne_one h1
      · exact hq7 h7'
    · have hqv : q ∣ v := hq.dvd_of_dvd_pow hqv6
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqv hqd))
  have h7dvd : 7 ∣ q - 1 :=
    (equal_or_split (by decide : Nat.Prime 7) hv_ne hfac).resolve_left hne
  have hodd_q : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨k, hk⟩ := hodd_q
  obtain ⟨m, hm⟩ := h7dvd
  omega

/-- Unramified `(3, 3, 7)` wall (`3 ∤ u - v`): Barlow-Abel descent reduces `u^3 = v^3 + w^7`
to `4 * b^7 = a^14 + 3 * s^2` with `7 ≤ b`, `b % 6 = 1`, `s % 2 = a % 2`, coprimality, and every
prime factor of `b` congruent to `1 (mod 6)`. -/
def H1 : Prop :=
  ∀ a b s : ℕ, 0 < a → 7 ≤ b → a ^ 7 < s →
    a.Coprime b → s.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b →
    b % 6 = 1 → s % 2 = a % 2 →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    4 * b ^ 7 ≠ a ^ 14 + 3 * s ^ 2

/-- Ramified `(3, 3, 7)` wall (`3 ∣ u - v`): Barlow-Abel 3-adic descent reduces `u^3 = v^3 + w^7`
to `4 * b^7 = s^2 + 177147 * a^14` with `7 ≤ b`, `b % 6 = 1`, `s % 2 = a % 2`, `¬ 3 ∣ s`,
coprimality, and every prime factor of `b` congruent to `1 (mod 6)`. -/
def H2 : Prop :=
  ∀ a b s : ℕ, 0 < a → 7 ≤ b → 729 * a ^ 7 < s →
    a.Coprime b → s.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ s →
    b % 6 = 1 → s % 2 = a % 2 →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    4 * b ^ 7 ≠ s ^ 2 + 177147 * a ^ 14

/-- Unramified `(7, 7, 3)` wall (`7 ∤ u - v`): Barlow-Abel descent reduces `u^7 = v^7 + w^3`
to `(v + a^3)^7 = v^7 + (a * b)^3` with `29 ≤ b`, `b % 14 = 1`, pairwise coprimality, and every
prime factor of `b` congruent to `1 (mod 14)`. -/
def H3 : Prop :=
  ∀ v a b : ℕ, 0 < v → 0 < a → 29 ≤ b →
    v.Coprime a → a.Coprime b → v.Coprime b → ¬ 7 ∣ a → ¬ 7 ∣ b →
    b % 14 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 14 = 1) →
    (v + a ^ 3) ^ 7 ≠ v ^ 7 + (a * b) ^ 3

/-- Ramified `(7, 7, 3)` wall (`7 ∣ u - v`): Barlow-Abel 7-adic descent reduces `u^7 = v^7 + w^3`
to `(v + 49 * a^3)^7 = v^7 + (7 * a * b)^3` with `29 ≤ b`, `b % 14 = 1`, pairwise coprimality,
and every prime factor of `b` congruent to `1 (mod 14)`. -/
def H4 : Prop :=
  ∀ v a b : ℕ, 0 < v → 0 < a → 29 ≤ b →
    v.Coprime a → a.Coprime b → v.Coprime b → ¬ 7 ∣ v → ¬ 7 ∣ b →
    b % 14 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 14 = 1) →
    (v + 49 * a ^ 3) ^ 7 ≠ v ^ 7 + (7 * a * b) ^ 3

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n m u v w hnm _hu0 hv0 hw0 hcop heq
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
  rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hvu : v < u := by
      have hw7 : 0 < w ^ 7 := pow_pos hwpos 7
      have hlt : v ^ 3 < u ^ 3 := by omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp hlt
    set d := u - v
    have hdpos : 0 < d := by omega
    have huv : u = v + d := by omega
    have hvd : v.Coprime d := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpv hpd
      have hpu : p ∣ u := by rw [huv]; exact dvd_add hpv hpd
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv))
    set Q := 3 * v ^ 2 + 3 * v * d + d ^ 2
    have hfac : d * Q = w ^ 7 := by
      have h1' : d * Q + v ^ 3 = v ^ 3 + w ^ 7 := by
        calc d * Q + v ^ 3 = (v + d) ^ 3 := by dsimp only [Q]; ring
          _ = u ^ 3 := by rw [← huv]
          _ = v ^ 3 + w ^ 7 := heq
      omega
    have h4Q : 4 * Q = d ^ 2 + 3 * (2 * v + d) ^ 2 := by dsimp only [Q]; ring
    set s := 2 * v + d
    have hQ_ge7 : 7 ≤ Q := by
      have hv2 : 1 ≤ v ^ 2 := by
        have : 1 ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hvpos 2
        simpa using this
      have hvd1 : 1 ≤ v * d := Nat.mul_pos hvpos hdpos
      have hd2 : 1 ≤ d ^ 2 := by
        have : 1 ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hdpos 2
        simpa using this
      have h3vd : 3 * v * d = 3 * (v * d) := by ring
      dsimp only [Q]
      omega
    by_cases h3d : 3 ∣ d
    · obtain ⟨d', hd'⟩ := h3d
      have hd'pos : 0 < d' := by
        by_contra h0
        have hd'0 : d' = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hd'0, mul_zero] at hd'
        omega
      have h3v : ¬ 3 ∣ v := by
        intro h3v
        have hg := Nat.dvd_gcd h3v ⟨d', hd'⟩
        rw [hvd.gcd_eq_one] at hg
        exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
      set Q' := v ^ 2 + 3 * v * d' + 3 * d' ^ 2
      have hQQ' : Q = 3 * Q' := by dsimp only [Q, Q']; rw [hd']; ring
      have h4Q' : 4 * Q' = s ^ 2 + 3 * d' ^ 2 := by dsimp only [Q', s]; rw [hd']; ring
      have h3Q' : ¬ 3 ∣ Q' := by
        intro h3Q'
        have h3v2 : 3 ∣ v ^ 2 := by
          have hsplit : Q' = v ^ 2 + 3 * (v * d' + d' ^ 2) := by dsimp only [Q']; ring
          rw [hsplit] at h3Q'
          exact (Nat.dvd_add_left (dvd_mul_right 3 _)).mp h3Q'
        exact h3v (Nat.prime_three.dvd_of_dvd_pow h3v2)
      have hcop_3dQ' : (3 * d).Coprime Q' := by
        refine Nat.coprime_of_dvd ?_
        intro p hp hp3d hpQ'
        rcases hp.dvd_mul.mp hp3d with hp3 | hpd
        · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 with h1' | h3'
          · exact hp.ne_one h1'
          · subst h3'
            exact h3Q' hpQ'
        · have hp3ne : p ≠ 3 := by rintro rfl; exact h3Q' hpQ'
          have hpd' : p ∣ d' := by
            rw [hd'] at hpd
            rcases hp.dvd_mul.mp hpd with hp3 | hpd'
            · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 with h1' | h3'
              · exact absurd h1' hp.ne_one
              · exact absurd h3' hp3ne
            · exact hpd'
          have hpv2 : p ∣ v ^ 2 := by
            have hsplit : Q' = v ^ 2 + d' * (3 * v + 3 * d') := by dsimp only [Q']; ring
            rw [hsplit] at hpQ'
            exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd' _)).mp hpQ'
          have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv2
          exact hp.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hpv hpd))
      have hfac' : (3 * d) * Q' = w ^ 7 := by
        calc (3 * d) * Q' = d * (3 * Q') := by ring
          _ = d * Q := by rw [← hQQ']
          _ = w ^ 7 := hfac
      obtain ⟨c, b, hc, hb, _, hcb⟩ := coprime_mul_eq_pow (by decide : 7 ≠ 0) hcop_3dQ' hfac'
      have h3c : 3 ∣ c := Nat.prime_three.dvd_of_dvd_pow (by rw [← hc]; exact dvd_mul_right 3 d)
      obtain ⟨a, ha⟩ := h3c
      have hapos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [ha0, mul_zero] at ha
        rw [ha] at hc
        norm_num at hc
        omega
      have hd_eq : d = 729 * a ^ 7 := by
        have h1' : 3 * d = 3 * (729 * a ^ 7) := by
          calc 3 * d = c ^ 7 := hc
            _ = (3 * a) ^ 7 := by rw [ha]
            _ = 3 * (729 * a ^ 7) := by ring
        omega
      have hd'_eq : d' = 243 * a ^ 7 := by omega
      have hab : a.Coprime b := by
        rw [ha] at hcb
        exact hcb.coprime_dvd_left ⟨3, by ring⟩
      have h3b : ¬ 3 ∣ b := by
        intro h3b
        exact h3Q' (by rw [hb]; exact dvd_pow h3b (by decide : 7 ≠ 0))
      have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
        intro q hq hqb
        have hq3 : q ≠ 3 := by rintro rfl; exact h3b hqb
        have hqQ : q ∣ Q := by
          rw [hQQ', hb]
          exact dvd_mul_of_dvd_right (dvd_pow hqb (by decide : 7 ≠ 0)) 3
        exact phi3_diff_prime_mod_six hvd hq hq3 hqQ
      have hbpos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hb0] at hb
        norm_num at hb
        omega
      have hb_ne1 : b ≠ 1 := by
        rintro rfl
        norm_num at hb
        omega
      have hb_ge7 : 7 ≤ b := by
        have hq := Nat.minFac_prime hb_ne1
        have hqdvd := Nat.minFac_dvd b
        have hq7 : 7 ≤ b.minFac := prime_ge_7_of_mod_six hq (hb_primes b.minFac hq hqdvd)
        exact le_trans hq7 (Nat.minFac_le hbpos)
      have hb_mod6 : b % 6 = 1 := mod_eq_one_of_prime_factors_mod (by decide : 1 < 6) b hbpos hb_primes
      have hsb : s.Coprime b := by
        refine Nat.coprime_of_dvd ?_
        intro p hp hps hpb
        have hpQ' : p ∣ Q' := by rw [hb]; exact dvd_pow hpb (by decide : 7 ≠ 0)
        have hp3d'2 : p ∣ 3 * d' ^ 2 := by
          have hsum : p ∣ s ^ 2 + 3 * d' ^ 2 := by rw [← h4Q']; exact dvd_mul_of_dvd_right hpQ' 4
          exact (Nat.dvd_add_right (dvd_pow hps (by decide : 2 ≠ 0))).mp hsum
        rcases hp.dvd_mul.mp hp3d'2 with hp3 | hpd'2
        · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 with h1' | h3'
          · exact hp.ne_one h1'
          · subst h3'
            exact h3b hpb
        · have hpd' : p ∣ d' := hp.dvd_of_dvd_pow hpd'2
          have hpd : p ∣ d := by rw [hd']; exact dvd_mul_of_dvd_right hpd' 3
          have hpa7 : p ∣ 729 * a ^ 7 := by rwa [← hd_eq]
          rcases hp.dvd_mul.mp hpa7 with hp729 | hpa7'
          · have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow (by rwa [show (729 : ℕ) = 3 ^ 6 by decide] at hp729)
            rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 with h1' | h3'
            · exact hp.ne_one h1'
            · subst h3'
              exact h3b hpb
          · have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa7'
            exact hp.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb))
      have h3s : ¬ 3 ∣ s := by
        intro h3s
        have h3_2v : 3 ∣ 2 * v := by
          have hsplit : s = 2 * v + d := rfl
          rw [hsplit] at h3s
          exact (Nat.dvd_add_left ⟨d', hd'⟩).mp h3s
        rcases Nat.prime_three.dvd_mul.mp h3_2v with h32 | h3v'
        · exact absurd h32 (by decide)
        · exact h3v h3v'
      have hs_par : s % 2 = a % 2 := by
        have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases ha_mod with ha0 | ha1
        · have ha7 : a ^ 7 % 2 = 0 := by
            rw [Nat.pow_mod, ha0, zero_pow (by decide : 7 ≠ 0), Nat.zero_mod]
          dsimp only [s]
          omega
        · have ha7 : a ^ 7 % 2 = 1 := by
            rw [Nat.pow_mod, ha1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
          dsimp only [s]
          omega
      have hdescent : 4 * b ^ 7 = s ^ 2 + 177147 * a ^ 14 := by
        calc 4 * b ^ 7 = 4 * Q' := by rw [← hb]
          _ = s ^ 2 + 3 * d' ^ 2 := h4Q'
          _ = s ^ 2 + 3 * (243 * a ^ 7) ^ 2 := by rw [hd'_eq]
          _ = s ^ 2 + 177147 * a ^ 14 := by ring
      exact h2 a b s hapos hb_ge7 (by dsimp only [s]; omega) hab hsb h3b h3s hb_mod6 hs_par
        hb_primes hdescent
    · have hcop_dQ : d.Coprime Q := by
        refine Nat.coprime_of_dvd ?_
        intro p hp hpd hpQ
        have hp3v2 : p ∣ 3 * v ^ 2 := by
          have hsplit : Q = 3 * v ^ 2 + d * (3 * v + d) := by dsimp only [Q]; ring
          rw [hsplit] at hpQ
          exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd _)).mp hpQ
        rcases hp.dvd_mul.mp hp3v2 with hp3 | hpv2
        · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 with h1' | h3'
          · exact hp.ne_one h1'
          · subst h3'
            exact h3d hpd
        · have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv2
          exact hp.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hpv hpd))
      obtain ⟨a, b, ha, hb, _, hab⟩ := coprime_mul_eq_pow (by decide : 7 ≠ 0) hcop_dQ hfac
      have hapos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [ha0] at ha
        norm_num at ha
        omega
      have hbpos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hb0] at hb
        norm_num at hb
        omega
      have h3a : ¬ 3 ∣ a := by
        intro h3a
        exact h3d (by rw [ha]; exact dvd_pow h3a (by decide : 7 ≠ 0))
      have h3b : ¬ 3 ∣ b := by
        intro h3b
        have h3Q : 3 ∣ Q := by rw [hb]; exact dvd_pow h3b (by decide : 7 ≠ 0)
        have h3d2 : 3 ∣ d ^ 2 := by
          have hsplit : Q = 3 * (v ^ 2 + v * d) + d ^ 2 := by dsimp only [Q]; ring
          rw [hsplit] at h3Q
          exact (Nat.dvd_add_right (dvd_mul_right 3 _)).mp h3Q
        exact h3d (Nat.prime_three.dvd_of_dvd_pow h3d2)
      have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1 := by
        intro q hq hqb
        have hq3 : q ≠ 3 := by rintro rfl; exact h3b hqb
        have hqQ : q ∣ Q := by rw [hb]; exact dvd_pow hqb (by decide : 7 ≠ 0)
        exact phi3_diff_prime_mod_six hvd hq hq3 hqQ
      have hb_ne1 : b ≠ 1 := by
        rintro rfl
        norm_num at hb
        omega
      have hb_ge7 : 7 ≤ b := by
        have hq := Nat.minFac_prime hb_ne1
        have hqdvd := Nat.minFac_dvd b
        have hq7 : 7 ≤ b.minFac := prime_ge_7_of_mod_six hq (hb_primes b.minFac hq hqdvd)
        exact le_trans hq7 (Nat.minFac_le hbpos)
      have hb_mod6 : b % 6 = 1 := mod_eq_one_of_prime_factors_mod (by decide : 1 < 6) b hbpos hb_primes
      have hsb : s.Coprime b := by
        refine Nat.coprime_of_dvd ?_
        intro p hp hps hpb
        have hpQ : p ∣ Q := by rw [hb]; exact dvd_pow hpb (by decide : 7 ≠ 0)
        have hpd2 : p ∣ d ^ 2 := by
          have hsum : p ∣ d ^ 2 + 3 * s ^ 2 := by rw [← h4Q]; exact dvd_mul_of_dvd_right hpQ 4
          exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hps (by decide : 2 ≠ 0)) 3)).mp hsum
        have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
        have hpa : p ∣ a := hp.dvd_of_dvd_pow (by rwa [← ha])
        exact hp.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb))
      have hs_par : s % 2 = a % 2 := by
        have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases ha_mod with ha0 | ha1
        · have ha7 : a ^ 7 % 2 = 0 := by
            rw [Nat.pow_mod, ha0, zero_pow (by decide : 7 ≠ 0), Nat.zero_mod]
          dsimp only [s]
          omega
        · have ha7 : a ^ 7 % 2 = 1 := by
            rw [Nat.pow_mod, ha1, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
          dsimp only [s]
          omega
      have hdescent : 4 * b ^ 7 = a ^ 14 + 3 * s ^ 2 := by
        calc 4 * b ^ 7 = 4 * Q := by rw [← hb]
          _ = d ^ 2 + 3 * s ^ 2 := h4Q
          _ = (a ^ 7) ^ 2 + 3 * s ^ 2 := by rw [ha]
          _ = a ^ 14 + 3 * s ^ 2 := by ring
      exact h1 a b s hapos hb_ge7 (by dsimp only [s]; omega) hab hsb h3a h3b hb_mod6 hs_par
        hb_primes hdescent
  · have hvu : v < u := by
      have hw3 : 0 < w ^ 3 := pow_pos hwpos 3
      have hlt : v ^ 7 < u ^ 7 := by omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 7 ≠ 0)).mp hlt
    set d := u - v
    have hdpos : 0 < d := by omega
    have huv : u = v + d := by omega
    have hvd : v.Coprime d := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpv hpd
      have hpu : p ∣ u := by rw [huv]; exact dvd_add hpv hpd
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv))
    set Q := 7 * v ^ 6 + 21 * v ^ 5 * d + 35 * v ^ 4 * d ^ 2 + 35 * v ^ 3 * d ^ 3 +
        21 * v ^ 2 * d ^ 4 + 7 * v * d ^ 5 + d ^ 6
    have hfac : d * Q = w ^ 3 := by
      have h1' : d * Q + v ^ 7 = v ^ 7 + w ^ 3 := by
        calc d * Q + v ^ 7 = (v + d) ^ 7 := by dsimp only [Q]; ring
          _ = u ^ 7 := by rw [← huv]
          _ = v ^ 7 + w ^ 3 := heq
      omega
    by_cases h7d : 7 ∣ d
    · obtain ⟨d', hd'⟩ := h7d
      have hd'pos : 0 < d' := by
        by_contra h0
        have hd'0 : d' = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hd'0, mul_zero] at hd'
        omega
      have h7v : ¬ 7 ∣ v := by
        intro h7v
        have hg := Nat.dvd_gcd h7v ⟨d', hd'⟩
        rw [hvd.gcd_eq_one] at hg
        exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
      set Q' := v ^ 6 + 21 * v ^ 5 * d' + 245 * v ^ 4 * d' ^ 2 + 1715 * v ^ 3 * d' ^ 3 +
          7203 * v ^ 2 * d' ^ 4 + 16807 * v * d' ^ 5 + 16807 * d' ^ 6
      have hQQ' : Q = 7 * Q' := by dsimp only [Q, Q']; rw [hd']; ring
      have h7Q' : ¬ 7 ∣ Q' := by
        intro h7Q'
        have h7v6 : 7 ∣ v ^ 6 := by
          have hsplit : Q' = v ^ 6 + 7 * (3 * v ^ 5 * d' + 35 * v ^ 4 * d' ^ 2 +
              245 * v ^ 3 * d' ^ 3 + 1029 * v ^ 2 * d' ^ 4 + 2401 * v * d' ^ 5 +
              2401 * d' ^ 6) := by dsimp only [Q']; ring
          rw [hsplit] at h7Q'
          exact (Nat.dvd_add_left (dvd_mul_right 7 _)).mp h7Q'
        exact h7v ((by decide : Nat.Prime 7).dvd_of_dvd_pow h7v6)
      have hcop_7dQ' : (7 * d).Coprime Q' := by
        refine Nat.coprime_of_dvd ?_
        intro p hp hp7d hpQ'
        rcases hp.dvd_mul.mp hp7d with hp7 | hpd
        · rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hp7 with h1' | h7'
          · exact hp.ne_one h1'
          · subst h7'
            exact h7Q' hpQ'
        · have hp7ne : p ≠ 7 := by rintro rfl; exact h7Q' hpQ'
          have hpd' : p ∣ d' := by
            rw [hd'] at hpd
            rcases hp.dvd_mul.mp hpd with hp7 | hpd'
            · rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hp7 with h1' | h7'
              · exact absurd h1' hp.ne_one
              · exact absurd h7' hp7ne
            · exact hpd'
          have hpv6 : p ∣ v ^ 6 := by
            have hsplit : Q' = v ^ 6 + d' * (21 * v ^ 5 + 245 * v ^ 4 * d' +
                1715 * v ^ 3 * d' ^ 2 + 7203 * v ^ 2 * d' ^ 3 + 16807 * v * d' ^ 4 +
                16807 * d' ^ 5) := by dsimp only [Q']; ring
            rw [hsplit] at hpQ'
            exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd' _)).mp hpQ'
          have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv6
          exact hp.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hpv hpd))
      have hfac' : (7 * d) * Q' = w ^ 3 := by
        calc (7 * d) * Q' = d * (7 * Q') := by ring
          _ = d * Q := by rw [← hQQ']
          _ = w ^ 3 := hfac
      obtain ⟨c, b, hc, hb, hw_eq, hcb⟩ := coprime_mul_eq_pow (by decide : 3 ≠ 0) hcop_7dQ' hfac'
      have h7c : 7 ∣ c := (by decide : Nat.Prime 7).dvd_of_dvd_pow (by rw [← hc]; exact dvd_mul_right 7 d)
      obtain ⟨a, ha⟩ := h7c
      have hapos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [ha0, mul_zero] at ha
        rw [ha] at hc
        norm_num at hc
        omega
      have hd_eq : d = 49 * a ^ 3 := by
        have h1' : 7 * d = 7 * (49 * a ^ 3) := by
          calc 7 * d = c ^ 3 := hc
            _ = (7 * a) ^ 3 := by rw [ha]
            _ = 7 * (49 * a ^ 3) := by ring
        omega
      have hab : a.Coprime b := by
        rw [ha] at hcb
        exact hcb.coprime_dvd_left ⟨7, by ring⟩
      have hva : v.Coprime a := by
        rw [hd_eq] at hvd
        exact hvd.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self a (by decide : 3 ≠ 0)) 49)
      have h7b : ¬ 7 ∣ b := by
        intro h7b
        exact h7Q' (by rw [hb]; exact dvd_pow h7b (by decide : 3 ≠ 0))
      have hvb : v.Coprime b := by
        refine Nat.coprime_of_dvd ?_
        intro p hp hpv hpb
        have hpQ' : p ∣ Q' := by rw [hb]; exact dvd_pow hpb (by decide : 3 ≠ 0)
        have hp_last : p ∣ 16807 * d' ^ 6 := by
          have hsplit : Q' = v * (v ^ 5 + 21 * v ^ 4 * d' + 245 * v ^ 3 * d' ^ 2 +
              1715 * v ^ 2 * d' ^ 3 + 7203 * v * d' ^ 4 + 16807 * d' ^ 5) +
              16807 * d' ^ 6 := by dsimp only [Q']; ring
          rw [hsplit] at hpQ'
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpv _)).mp hpQ'
        rcases hp.dvd_mul.mp hp_last with hp16807 | hpd'6
        · have hp7 : p ∣ 7 := hp.dvd_of_dvd_pow (by rwa [show (16807 : ℕ) = 7 ^ 5 by decide] at hp16807)
          rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hp7 with h1' | h7'
          · exact hp.ne_one h1'
          · subst h7'
            exact h7v hpv
        · have hpd' : p ∣ d' := hp.dvd_of_dvd_pow hpd'6
          have hpd : p ∣ d := by rw [hd']; exact dvd_mul_of_dvd_right hpd' 7
          exact hp.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hpv hpd))
      have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 14 = 1 := by
        intro q hq hqb
        have hq7 : q ≠ 7 := by rintro rfl; exact h7b hqb
        have hqQ : q ∣ Q := by
          rw [hQQ', hb]
          exact dvd_mul_of_dvd_right (dvd_pow hqb (by decide : 3 ≠ 0)) 7
        exact phi7_diff_prime_mod_fourteen hvd hq hq7 hqQ
      have hQ'_ge2 : 2 ≤ Q' := by
        have h1' : 1 ≤ v ^ 6 := pow_pos hvpos 6
        have h2' : 1 ≤ d' ^ 6 := pow_pos hd'pos 6
        dsimp only [Q']
        omega
      have hbpos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hb0] at hb
        norm_num at hb
        omega
      have hb_ne1 : b ≠ 1 := by
        rintro rfl
        norm_num at hb
        omega
      have hb_ge29 : 29 ≤ b := by
        have hq := Nat.minFac_prime hb_ne1
        have hqdvd := Nat.minFac_dvd b
        have hq29 : 29 ≤ b.minFac := prime_ge_29_of_mod_fourteen hq (hb_primes b.minFac hq hqdvd)
        exact le_trans hq29 (Nat.minFac_le hbpos)
      have hb_mod14 : b % 14 = 1 :=
        mod_eq_one_of_prime_factors_mod (by decide : 1 < 14) b hbpos hb_primes
      have hfinal : (v + 49 * a ^ 3) ^ 7 = v ^ 7 + (7 * a * b) ^ 3 := by
        have hu_eq : u = v + 49 * a ^ 3 := by rw [huv, hd_eq]
        have hw_eq' : w = 7 * a * b := by rw [hw_eq, ha]
        rw [← hu_eq, ← hw_eq']
        exact heq
      exact h4 v a b hvpos hapos hb_ge29 hva hab hvb h7v h7b hb_mod14 hb_primes hfinal
    · have hcop_dQ : d.Coprime Q := by
        refine Nat.coprime_of_dvd ?_
        intro p hp hpd hpQ
        have hp7v6 : p ∣ 7 * v ^ 6 := by
          have hsplit : Q = 7 * v ^ 6 + d * (21 * v ^ 5 + 35 * v ^ 4 * d + 35 * v ^ 3 * d ^ 2 +
              21 * v ^ 2 * d ^ 3 + 7 * v * d ^ 4 + d ^ 5) := by dsimp only [Q]; ring
          rw [hsplit] at hpQ
          exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd _)).mp hpQ
        rcases hp.dvd_mul.mp hp7v6 with hp7 | hpv6
        · rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hp7 with h1' | h7'
          · exact hp.ne_one h1'
          · subst h7'
            exact h7d hpd
        · have hpv : p ∣ v := hp.dvd_of_dvd_pow hpv6
          exact hp.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hpv hpd))
      obtain ⟨a, b, ha, hb, hw_eq, hab⟩ := coprime_mul_eq_pow (by decide : 3 ≠ 0) hcop_dQ hfac
      have hapos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [ha0] at ha
        norm_num at ha
        omega
      have hva : v.Coprime a := by
        rw [ha] at hvd
        exact hvd.coprime_dvd_right (dvd_pow_self a (by decide : 3 ≠ 0))
      have h7a : ¬ 7 ∣ a := by
        intro h7a
        exact h7d (by rw [ha]; exact dvd_pow h7a (by decide : 3 ≠ 0))
      have h7b : ¬ 7 ∣ b := by
        intro h7b
        have h7Q : 7 ∣ Q := by rw [hb]; exact dvd_pow h7b (by decide : 3 ≠ 0)
        have h7d6 : 7 ∣ d ^ 6 := by
          have hsplit : Q = 7 * (v ^ 6 + 3 * v ^ 5 * d + 5 * v ^ 4 * d ^ 2 + 5 * v ^ 3 * d ^ 3 +
              3 * v ^ 2 * d ^ 4 + v * d ^ 5) + d ^ 6 := by dsimp only [Q]; ring
          rw [hsplit] at h7Q
          exact (Nat.dvd_add_right (dvd_mul_right 7 _)).mp h7Q
        exact h7d ((by decide : Nat.Prime 7).dvd_of_dvd_pow h7d6)
      have hvb : v.Coprime b := by
        refine Nat.coprime_of_dvd ?_
        intro p hp hpv hpb
        have hpQ : p ∣ Q := by rw [hb]; exact dvd_pow hpb (by decide : 3 ≠ 0)
        have hpd6 : p ∣ d ^ 6 := by
          have hsplit : Q = v * (7 * v ^ 5 + 21 * v ^ 4 * d + 35 * v ^ 3 * d ^ 2 +
              35 * v ^ 2 * d ^ 3 + 21 * v * d ^ 4 + 7 * d ^ 5) + d ^ 6 := by dsimp only [Q]; ring
          rw [hsplit] at hpQ
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpv _)).mp hpQ
        have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd6
        exact hp.ne_one (Nat.eq_one_of_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hpv hpd))
      have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % 14 = 1 := by
        intro q hq hqb
        have hq7 : q ≠ 7 := by rintro rfl; exact h7b hqb
        have hqQ : q ∣ Q := by rw [hb]; exact dvd_pow hqb (by decide : 3 ≠ 0)
        exact phi7_diff_prime_mod_fourteen hvd hq hq7 hqQ
      have hQ_ge2 : 2 ≤ Q := by
        have h1' : 1 ≤ v ^ 6 := pow_pos hvpos 6
        have h2' : 1 ≤ d ^ 6 := pow_pos hdpos 6
        dsimp only [Q]
        omega
      have hbpos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
        rw [hb0] at hb
        norm_num at hb
        omega
      have hb_ne1 : b ≠ 1 := by
        rintro rfl
        norm_num at hb
        omega
      have hb_ge29 : 29 ≤ b := by
        have hq := Nat.minFac_prime hb_ne1
        have hqdvd := Nat.minFac_dvd b
        have hq29 : 29 ≤ b.minFac := prime_ge_29_of_mod_fourteen hq (hb_primes b.minFac hq hqdvd)
        exact le_trans hq29 (Nat.minFac_le hbpos)
      have hb_mod14 : b % 14 = 1 :=
        mod_eq_one_of_prime_factors_mod (by decide : 1 < 14) b hbpos hb_primes
      have hfinal : (v + a ^ 3) ^ 7 = v ^ 7 + (a * b) ^ 3 := by
        have hu_eq : u = v + a ^ 3 := by rw [huv, ha]
        rw [← hu_eq, ← hw_eq]
        exact heq
      exact h3 v a b hvpos hapos hb_ge29 hva hab hvb h7a h7b hb_mod14 hb_primes hfinal

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1
