import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H2
-- Credit: @njridings
-- Establishes exact 2-adic, mod-16, prime-support, and coprimality obstructions for the ramified
-- quartic-output branch a^4 + b^4 = (p^2 * s^4 + t^4)^p (p >= 5 prime, p | a * b, not p | t):
-- proves opposite parity of (a, b) and of (s, t), normalizes a < b by symmetry, proves every prime
-- q | (p^2 * s^4 + t^4) satisfies q % 8 = 1 (hence c % 16 = 1 and 17 <= c), proves not p | c,
-- a.Coprime c, b.Coprime c, and splits cleanly by the parity of (s, t):
--   H1: 2 | s and t odd (16 | s^4).
--   H2: 2 | t and s odd (forcing p^2 % 16 = c % 16 = 1, eliminating all p = 3, 5 mod 8
--       and forcing p % 8 = 1 or p % 8 = 7 with 7 <= p).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1

private theorem odd_pow4_mod16 {x : ℕ} (hx : x % 2 = 1) : x ^ 4 % 16 = 1 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
      x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem even_pow4_dvd16 {x : ℕ} (hx : x % 2 = 0) : 16 ∣ x ^ 4 := by
  have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx
  rw [show (16 : ℕ) = 2 ^ 4 by decide]
  exact pow_dvd_pow_of_dvd h2x 4

private theorem prime_dvd_fourth_sum_mod8 {a b q : ℕ} (hq : q.Prime) (hqne2 : q ≠ 2)
    (hab : a.Coprime b) (hdvd : q ∣ a ^ 4 + b ^ 4) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqb : ¬ q ∣ b := by
    intro hb
    have ha4 : q ∣ a ^ 4 := (Nat.dvd_add_left (dvd_pow hb (by decide : 4 ≠ 0))).mp hdvd
    have ha : q ∣ a := hq.dvd_of_dvd_pow ha4
    have hg : q ∣ a.gcd b := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  have hqa : ¬ q ∣ a := by
    intro ha
    have hb4 : q ∣ b ^ 4 := (Nat.dvd_add_right (dvd_pow ha (by decide : 4 ≠ 0))).mp hdvd
    have hb : q ∣ b := hq.dvd_of_dvd_pow hb4
    have hg : q ∣ a.gcd b := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  have haZ : (a : ZMod q) ≠ 0 := fun h => hqa ((ZMod.natCast_eq_zero_iff a q).mp h)
  have hbZ : (b : ZMod q) ≠ 0 := fun h => hqb ((ZMod.natCast_eq_zero_iff b q).mp h)
  have hsumZ : (a : ZMod q) ^ 4 + (b : ZMod q) ^ 4 = 0 := by
    have h0 : ((a ^ 4 + b ^ 4 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  set z : ZMod q := (a : ZMod q) / (b : ZMod q)
  have hz_ne : z ≠ 0 := div_ne_zero haZ hbZ
  have hz4 : z ^ 4 = -1 := by
    have h1 : z ^ 4 + 1 = 0 := by
      dsimp only [z]
      rw [div_pow]
      have hb4 : (b : ZMod q) ^ 4 ≠ 0 := pow_ne_zero 4 hbZ
      have hmul : ((a : ZMod q) ^ 4 / (b : ZMod q) ^ 4 + 1) * (b : ZMod q) ^ 4 = 0 := by
        calc ((a : ZMod q) ^ 4 / (b : ZMod q) ^ 4 + 1) * (b : ZMod q) ^ 4
            = (a : ZMod q) ^ 4 / (b : ZMod q) ^ 4 * (b : ZMod q) ^ 4 + (b : ZMod q) ^ 4 := by ring
          _ = (a : ZMod q) ^ 4 + (b : ZMod q) ^ 4 := by rw [div_mul_cancel₀ _ hb4]
          _ = 0 := hsumZ
      exact (mul_eq_zero.mp hmul).resolve_right hb4
    exact eq_neg_of_add_eq_zero_left h1
  have hz8 : z ^ 8 = 1 := by
    calc z ^ 8 = (z ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz4]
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
  have hord_dvd : orderOf z ∣ 8 := orderOf_dvd_of_pow_eq_one hz8
  have hord_pos : 0 < orderOf z := by
    by_contra h0
    have hz0 : orderOf z = 0 := by omega
    rw [hz0] at hord_dvd
    exact absurd hord_dvd (by decide)
  have hord_le : orderOf z ≤ 8 := Nat.le_of_dvd (by decide : 0 < 8) hord_dvd
  have hord_not_dvd4 : ¬ orderOf z ∣ 4 := by
    intro hd4
    obtain ⟨k, hk⟩ := hd4
    have hz4_one : z ^ 4 = 1 := by
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hneg1_ne1 (hz4.symm.trans hz4_one)
  have hne1 : orderOf z ≠ 1 := fun h => hord_not_dvd4 (by rw [h]; decide)
  have hne2 : orderOf z ≠ 2 := fun h => hord_not_dvd4 (by rw [h]; decide)
  have hne3 : orderOf z ≠ 3 := fun h => absurd (by rwa [h] at hord_dvd : 3 ∣ 8) (by decide)
  have hne4 : orderOf z ≠ 4 := fun h => hord_not_dvd4 (by rw [h])
  have hne5 : orderOf z ≠ 5 := fun h => absurd (by rwa [h] at hord_dvd : 5 ∣ 8) (by decide)
  have hne6 : orderOf z ≠ 6 := fun h => absurd (by rwa [h] at hord_dvd : 6 ∣ 8) (by decide)
  have hne7 : orderOf z ≠ 7 := fun h => absurd (by rwa [h] at hord_dvd : 7 ∣ 8) (by decide)
  have hord8 : orderOf z = 8 := by omega
  have h8dvd : 8 ∣ q - 1 := by
    simpa [hord8] using ZMod.orderOf_dvd_card_sub_one hz_ne
  obtain ⟨k, hk⟩ := h8dvd
  have hq2 := hq.two_le
  omega

private theorem mod8_one_of_all_prime_mod8 {n : ℕ} (hn : 0 < n)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ n → q % 8 = 1) : n % 8 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · rw [h1]
    · have hp : n.minFac.Prime := Nat.minFac_prime h1
      have hpd : n.minFac ∣ n := Nat.minFac_dvd n
      have hp8 : n.minFac % 8 = 1 := hprimes n.minFac hp hpd
      obtain ⟨m, hm⟩ := hpd
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hmlt : m < n := by
        have hp2 : 2 ≤ n.minFac := hp.two_le
        nlinarith
      have hm8 : m % 8 = 1 := ih m hmlt hmpos (fun q hq hqm =>
        hprimes q hq (dvd_trans hqm ⟨n.minFac, hm.trans (mul_comm _ _)⟩))
      have hmod := congrArg (· % 8) hm
      rw [Nat.mul_mod, hp8, hm8] at hmod
      exact hmod

private theorem prime_ge17_of_mod8_one {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 1) : 17 ≤ q := by
  by_contra hlt
  have hcases : q = 1 ∨ q = 9 := by omega
  rcases hcases with rfl | rfl
  · exact hq.ne_one rfl
  · exact (by decide : ¬ Nat.Prime 9) hq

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

private theorem sq_mod16_eq_one_of_odd {p : ℕ} (hp : p % 2 = 1) (hsq : p ^ 2 % 16 = 1) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have h16 : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
      p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> (rw [Nat.pow_mod, h] at hsq; omega)

def H1 : Prop :=
  ∀ {a b s t p : ℕ}, 1 < a → a < b → 0 < s → 0 < t → a.Coprime b →
    s.Coprime t → p.Prime → 5 ≤ p → p ∣ a * b → ¬ p ∣ t →
    (p % 4 = 1 ∨ 5 ∣ a * b) →
    2 ∣ s → t % 2 = 1 → 16 ∣ s ^ 4 →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    a.Coprime (p ^ 2 * s ^ 4 + t ^ 4) → b.Coprime (p ^ 2 * s ^ 4 + t ^ 4) →
    ¬ p ∣ p ^ 2 * s ^ 4 + t ^ 4 →
    (p ^ 2 * s ^ 4 + t ^ 4) % 16 = 1 → 17 ≤ p ^ 2 * s ^ 4 + t ^ 4 →
    (∀ q : ℕ, q.Prime → q ∣ p ^ 2 * s ^ 4 + t ^ 4 → q % 8 = 1) →
    a ^ 4 + b ^ 4 ≠ (p ^ 2 * s ^ 4 + t ^ 4) ^ p

def H2 : Prop :=
  ∀ {a b s t p : ℕ}, 1 < a → a < b → 0 < s → 0 < t → a.Coprime b →
    s.Coprime t → p.Prime → 7 ≤ p → (p % 8 = 1 ∨ p % 8 = 7) →
    p ∣ a * b → ¬ p ∣ t → (p % 4 = 1 ∨ 5 ∣ a * b) →
    2 ∣ t → s % 2 = 1 → 16 ∣ t ^ 4 →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    a.Coprime (p ^ 2 * s ^ 4 + t ^ 4) → b.Coprime (p ^ 2 * s ^ 4 + t ^ 4) →
    ¬ p ∣ p ^ 2 * s ^ 4 + t ^ 4 →
    (p ^ 2 * s ^ 4 + t ^ 4) % 16 = 1 → 17 ≤ p ^ 2 * s ^ 4 + t ^ 4 →
    (∀ q : ℕ, q.Prime → q ∣ p ^ 2 * s ^ 4 + t ^ 4 → q % 8 = 1) →
    a ^ 4 + b ^ 4 ≠ (p ^ 2 * s ^ 4 + t ^ 4) ^ p

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 a0 b0 s t p ha0 hb0 hs ht hab0 hst hp hp5 hpab0 hpt hmod0 heq0
  have hcore : ∀ a b : ℕ, 1 < a → a < b → a.Coprime b → p ∣ a * b →
      (p % 4 = 1 ∨ 5 ∣ a * b) → a ^ 4 + b ^ 4 = (p ^ 2 * s ^ 4 + t ^ 4) ^ p → False := by
    intro a b ha hab_lt hab hpab hmod heq
    set c : ℕ := p ^ 2 * s ^ 4 + t ^ 4
    have hcpos : 0 < c := by
      have : 0 < t ^ 4 := pow_pos ht 4
      omega
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hnot_both_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
      rintro ⟨ha2, hb2⟩
      have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha2) (Nat.dvd_of_mod_eq_zero hb2)
      rw [hab.gcd_eq_one] at h2g
      exact (by decide : ¬ 2 ∣ 1) h2g
    have hnot_both_odd : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
      rintro ⟨ha1, hb1⟩
      have ha4 : a ^ 4 % 16 = 1 := odd_pow4_mod16 ha1
      have hb4 : b ^ 4 % 16 = 1 := odd_pow4_mod16 hb1
      have hc2_16 : c ^ p % 16 = 2 := by
        have h16 := congrArg (· % 16) heq
        rw [Nat.add_mod, ha4, hb4] at h16
        omega
      have hc_even : c % 2 = 0 := by
        by_contra hco
        have hc1 : c % 2 = 1 := by omega
        have hcp2 : c ^ p % 2 = 1 := by rw [Nat.pow_mod, hc1, one_pow]; rfl
        omega
      have h2c : 2 ∣ c := Nat.dvd_of_mod_eq_zero hc_even
      have h16cp : 16 ∣ c ^ p := by
        have h1 : 2 ^ 4 ∣ 2 ^ p := pow_dvd_pow 2 (by omega)
        have h2 : 2 ^ p ∣ c ^ p := pow_dvd_pow_of_dvd h2c p
        exact dvd_trans (by decide : 16 ∣ 2 ^ 4) (dvd_trans h1 h2)
      have h0 := Nat.mod_eq_zero_of_dvd h16cp
      omega
    have hpar_ab : (2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1) := by
      by_cases ha2 : a % 2 = 0
      · left; exact ⟨Nat.dvd_of_mod_eq_zero ha2, by omega⟩
      · right; exact ⟨Nat.dvd_of_mod_eq_zero (by omega), by omega⟩
    have hcp16 : c ^ p % 16 = 1 := by
      have h16 := congrArg (· % 16) heq
      rcases hpar_ab with ⟨h2a, hb1⟩ | ⟨h2b, ha1⟩
      · have ha4 : a ^ 4 % 16 = 0 := Nat.mod_eq_zero_of_dvd (even_pow4_dvd16 (Nat.mod_eq_zero_of_dvd h2a))
        have hb4 : b ^ 4 % 16 = 1 := odd_pow4_mod16 hb1
        rw [Nat.add_mod, ha4, hb4] at h16
        omega
      · have ha4 : a ^ 4 % 16 = 1 := odd_pow4_mod16 ha1
        have hb4 : b ^ 4 % 16 = 0 := Nat.mod_eq_zero_of_dvd (even_pow4_dvd16 (Nat.mod_eq_zero_of_dvd h2b))
        rw [Nat.add_mod, ha4, hb4] at h16
        omega
    have hc_odd : c % 2 = 1 := by
      by_contra hce
      have hc0 : c % 2 = 0 := by omega
      have hcp2 : c ^ p % 2 = 0 := by rw [Nat.pow_mod, hc0, zero_pow hp.ne_zero]; rfl
      omega
    have hq8 : ∀ q : ℕ, q.Prime → q ∣ c → q % 8 = 1 := by
      intro q hq hqc
      have hqne2 : q ≠ 2 := by
        rintro rfl
        have := Nat.mod_eq_zero_of_dvd hqc
        omega
      have hqcp : q ∣ a ^ 4 + b ^ 4 := by
        rw [heq]
        exact dvd_pow hqc (by omega)
      exact prime_dvd_fourth_sum_mod8 hq hqne2 hab hqcp
    have hc8 : c % 8 = 1 := mod8_one_of_all_prime_mod8 hcpos hq8
    have hc16 : c % 16 = 1 := by
      have hpow := odd_pow_mod16_of_mod8_one hc8 hpodd
      omega
    have hc17 : 17 ≤ c := by
      have hcne1 : c ≠ 1 := by
        intro hc1
        have h16a : 16 ≤ a ^ 4 := by
          have : 2 ≤ a := by omega
          calc 16 = 2 ^ 4 := by decide
            _ ≤ a ^ 4 := Nat.pow_le_pow_left this 4
        rw [hc1, one_pow] at heq
        omega
      have hqmin : c.minFac.Prime := Nat.minFac_prime hcne1
      have hq17 : 17 ≤ c.minFac := prime_ge17_of_mod8_one hqmin (hq8 c.minFac hqmin (Nat.minFac_dvd c))
      exact le_trans hq17 (Nat.le_of_dvd hcpos (Nat.minFac_dvd c))
    have hac : a.Coprime c := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqa hqc
      have hqb4 : q ∣ b ^ 4 := by
        have hsum : q ∣ a ^ 4 + b ^ 4 := by
          rw [heq]
          exact dvd_pow hqc (by omega)
        exact (Nat.dvd_add_right (dvd_pow hqa (by decide : 4 ≠ 0))).mp hsum
      have hqb : q ∣ b := hq.dvd_of_dvd_pow hqb4
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    have hbc : b.Coprime c := by
      refine Nat.coprime_of_dvd ?_
      intro q hq hqb hqc
      have hqa4 : q ∣ a ^ 4 := by
        have hsum : q ∣ a ^ 4 + b ^ 4 := by
          rw [heq]
          exact dvd_pow hqc (by omega)
        exact (Nat.dvd_add_left (dvd_pow hqb (by decide : 4 ≠ 0))).mp hsum
      have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa4
      have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
      rw [hab.gcd_eq_one] at hqg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
    have hnpc : ¬ p ∣ c := by
      intro hpc
      have hp1 : p ∣ p ^ 2 * s ^ 4 := dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _
      have hpt4 : p ∣ t ^ 4 := (Nat.dvd_add_right hp1).mp hpc
      exact hpt (hp.dvd_of_dvd_pow hpt4)
    have hnot_st_even : ¬ (s % 2 = 0 ∧ t % 2 = 0) := by
      rintro ⟨hs2, ht2⟩
      have h2g : 2 ∣ s.gcd t := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hs2) (Nat.dvd_of_mod_eq_zero ht2)
      rw [hst.gcd_eq_one] at h2g
      exact (by decide : ¬ 2 ∣ 1) h2g
    have hnot_st_odd : ¬ (s % 2 = 1 ∧ t % 2 = 1) := by
      rintro ⟨hs1, ht1⟩
      have hp2_2 : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hpodd]
      have hs4_2 : s ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hs1]
      have ht4_2 : t ^ 4 % 2 = 1 := by rw [Nat.pow_mod, ht1]
      have hc2 : c % 2 = 0 := by
        dsimp only [c]
        rw [Nat.add_mod, Nat.mul_mod, hp2_2, hs4_2, ht4_2]
      omega
    by_cases hs2 : s % 2 = 0
    · have h2s : 2 ∣ s := Nat.dvd_of_mod_eq_zero hs2
      have ht1 : t % 2 = 1 := by omega
      have h16s : 16 ∣ s ^ 4 := even_pow4_dvd16 hs2
      exact h1 ha hab_lt hs ht hab hst hp hp5 hpab hpt hmod h2s ht1 h16s hpar_ab hac hbc hnpc hc16 hc17 hq8 heq
    · have hs1 : s % 2 = 1 := by omega
      have ht2 : t % 2 = 0 := by omega
      have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero ht2
      have h16t : 16 ∣ t ^ 4 := even_pow4_dvd16 ht2
      have hs4_16 : s ^ 4 % 16 = 1 := odd_pow4_mod16 hs1
      have ht4_16 : t ^ 4 % 16 = 0 := Nat.mod_eq_zero_of_dvd h16t
      have hp2_16 : p ^ 2 % 16 = 1 := by
        have hc16' : (p ^ 2 * s ^ 4 + t ^ 4) % 16 = 1 := hc16
        rw [Nat.add_mod, Nat.mul_mod, hs4_16, ht4_16] at hc16'
        omega
      have hp8 : p % 8 = 1 ∨ p % 8 = 7 := sq_mod16_eq_one_of_odd hpodd hp2_16
      have hp7 : 7 ≤ p := by omega
      exact h2 ha hab_lt hs ht hab hst hp hp7 hp8 hpab hpt hmod h2t hs1 h16t hpar_ab hac hbc hnpc hc16 hc17 hq8 heq
  rcases lt_trichotomy a0 b0 with hlt | heq_ab | hgt
  · exact hcore a0 b0 ha0 hlt hab0 hpab0 hmod0 heq0
  · subst heq_ab
    have ha1 : a0 = 1 := by simpa using hab0
    omega
  · exact hcore b0 a0 hb0 hgt hab0.symm
      (by rwa [mul_comm])
      (by rwa [mul_comm])
      (by rw [add_comm]; exact heq0)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1
