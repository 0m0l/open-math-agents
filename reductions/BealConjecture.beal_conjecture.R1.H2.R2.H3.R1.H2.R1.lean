import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R2.H3.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R2.H3.R1.H2
-- Credit: @njridings
-- Refines the equipped square-endpoint Darmon-Merel equation (u^2)^p + (v^2)^p = 2 * w^p (p >= 5 prime):
-- proves every prime q | w satisfies q % 4 = 1 (via orderOf = 4 on (u^p / v^p) in ZMod q),
-- proves exact 16-adic parity coupling (w % 8 = 1 iff u^2 % 16 = v^2 % 16, else w % 8 = 5),
-- proves 5 <= w, unpacks w = a * b with a % 4 = 1 and b % 4 = 1, and splits the unramified vs
-- ramified sum-of-two-squares descent branches cleanly:
--   H1 (unramified): u^2 + v^2 = 2 * a^p with 5 <= a and every prime q | b (q != p) satisfying 4*p | q - 1.
--   H2 (ramified): p % 4 = 1, p | w, p | u^2 + v^2, u^2 + v^2 = 2 * p^(p-1) * a^p, and p^(p-1) < u^2.

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1_H2_R1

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

private theorem mod4_one_of_all_prime_mod4 {n : ℕ} (hn : 0 < n)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1) : n % 4 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · rw [h1]
    · have hp : n.minFac.Prime := Nat.minFac_prime h1
      have hpd : n.minFac ∣ n := Nat.minFac_dvd n
      have hp4 : n.minFac % 4 = 1 := hprimes n.minFac hp hpd
      obtain ⟨m, hm⟩ := hpd
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hmlt : m < n := by
        have hp2 : 2 ≤ n.minFac := hp.two_le
        nlinarith
      have hm4 : m % 4 = 1 := ih m hmlt hmpos (fun q hq hqm =>
        hprimes q hq (dvd_trans hqm ⟨n.minFac, hm.trans (mul_comm _ _)⟩))
      have hmod := congrArg (· % 4) hm
      rw [Nat.mul_mod, hp4, hm4] at hmod
      exact hmod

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

private theorem cofactor_mod {p : ℕ} (hodd : Odd p) (a b : ℤ) :
    ∃ Q : ℤ, a ^ p + b ^ p = (a + b) * Q ∧ a + b ∣ Q - (p : ℤ) * a ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, a ^ i * (-b) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul a (-b) p
    rw [Odd.neg_pow hodd b, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, a ^ i * (-b) ^ (p - 1 - i)) - (p : ℤ) * a ^ (p - 1) =
        ∑ i ∈ Finset.range p, (a ^ i * (-b) ^ (p - 1 - i) - a ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : a ^ (p - 1) = a ^ i * a ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have hd1 : (-b) - a ∣ (-b) ^ (p - 1 - i) - a ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have hd2 : a + b ∣ (-b) - a := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (hd2.trans hd1) _

private theorem odd_sq_mod16 {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 9 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
      x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h
  · left; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]
  · left; rw [Nat.pow_mod, h]
  · left; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]
  · right; rw [Nat.pow_mod, h]
  · left; rw [Nat.pow_mod, h]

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

private theorem odd_pow_mod8 {x p : ℕ} (hx : x % 2 = 1) (hp : p % 2 = 1) :
    x ^ p % 8 = x % 8 := by
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have hsq : x ^ 2 % 8 = 1 := by
    have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]
  have h2m : ∀ n : ℕ, x ^ (2 * n) % 8 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 := by ring
      rw [hstep, Nat.mul_mod, ih, hsq]
  rw [hm, pow_succ, Nat.mul_mod, h2m m, one_mul, Nat.mod_mod]

def H1 : Prop :=
  ∀ {p u v w a b : ℕ}, p.Prime → 5 ≤ p → 0 < v → v < u → 5 ≤ a → 0 < b →
    w = a * b → u.Coprime v → u.Coprime w → v.Coprime w →
    u % 2 = 1 → v % 2 = 1 → a % 4 = 1 → b % 4 = 1 →
    (w % 8 = 1 ↔ u ^ 2 % 16 = v ^ 2 % 16) →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ b → q ≠ p → (4 * p) ∣ q - 1) →
    u ^ 2 + v ^ 2 = 2 * a ^ p →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

def H2 : Prop :=
  ∀ {p u v w a : ℕ}, p.Prime → 5 ≤ p → p % 4 = 1 → p ∣ w →
    0 < v → v < u → 0 < a → a ∣ w → 5 ≤ w →
    u.Coprime v → u.Coprime w → v.Coprime w →
    u % 2 = 1 → v % 2 = 1 → a % 4 = 1 →
    (w % 8 = 1 ↔ u ^ 2 % 16 = v ^ 2 % 16) →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    p ∣ u ^ 2 + v ^ 2 → p ^ (p - 1) < u ^ 2 →
    u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 p u v w hp hp5 hv hvu hw huv hu hv1 hw4 huw hvw hdesc heq
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpOdd : Odd p := Nat.odd_iff.mpr hpodd
  have hsum_sq : (u ^ p) ^ 2 + (v ^ p) ^ 2 = 2 * w ^ p := by
    calc (u ^ p) ^ 2 + (v ^ p) ^ 2
        = (u ^ 2) ^ p + (v ^ 2) ^ p := by
          rw [← pow_mul u p 2, ← pow_mul u 2 p, ← pow_mul v p 2, ← pow_mul v 2 p, mul_comm p 2]
      _ = 2 * w ^ p := heq
  have hcop_upvp : (u ^ p).Coprime (v ^ p) := (huv.pow_left p).pow_right p
  have hq4 : ∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1 := by
    intro q hq hqw
    have hqne2 : q ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqw
      omega
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hqne2
    have hqsum : q ∣ (u ^ p) ^ 2 + (v ^ p) ^ 2 := by
      rw [hsum_sq]
      exact dvd_mul_of_dvd_right (dvd_pow hqw hp.ne_zero) 2
    exact prime_dvd_sum_sq_mod4 hq hqodd hcop_upvp hqsum
  have hw5 : 5 ≤ w := by
    have hwne1 : w ≠ 1 := by
      rintro rfl
      rw [one_pow, mul_one] at heq
      have hu2 : 2 ≤ u := by omega
      have h32 : 32 ≤ (u ^ 2) ^ p := by
        have h4 : 4 ≤ u ^ 2 := by nlinarith
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 4 ^ 5 := Nat.pow_le_pow_left (by decide : 2 ≤ 4) 5
          _ ≤ (u ^ 2) ^ 5 := Nat.pow_le_pow_left h4 5
          _ ≤ (u ^ 2) ^ p := Nat.pow_le_pow_right (by omega) hp5
      omega
    omega
  have hw8_iff : w % 8 = 1 ↔ u ^ 2 % 16 = v ^ 2 % 16 := by
    have hu2 := odd_sq_mod16 hu
    have hv2 := odd_sq_mod16 hv1
    have hu2p : (u ^ 2) ^ p % 16 = u ^ 2 % 16 :=
      odd_pow_mod16_of_mod8_one (by omega) hpodd
    have hv2p : (v ^ 2) ^ p % 16 = v ^ 2 % 16 :=
      odd_pow_mod16_of_mod8_one (by omega) hpodd
    have hwp : w ^ p % 8 = w % 8 := odd_pow_mod8 (by omega) hpodd
    have h16 := congrArg (· % 16) heq
    rw [Nat.add_mod, hu2p, hv2p] at h16
    have h2wp : (2 * w ^ p) % 16 = 2 * (w ^ p % 8) := by omega
    rw [h2wp, hwp] at h16
    omega
  obtain ⟨a, hapos, haw, hbranch⟩ := hdesc
  have ha4 : a % 4 = 1 := mod4_one_of_all_prime_mod4 hapos
    (fun q hq hqa => hq4 q hq (dvd_trans hqa haw))
  rcases hbranch with hunram | ⟨hp4, hpw, hram⟩
  · obtain ⟨b, hwb⟩ := haw
    have hbpos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, mul_zero] at hwb
      omega
    have hb4 : b % 4 = 1 := mod4_one_of_all_prime_mod4 hbpos
      (fun q hq hqb => hq4 q hq (dvd_trans hqb ⟨a, by rw [hwb, mul_comm]⟩))
    have ha5 : 5 ≤ a := by
      have hane1 : a ≠ 1 := by
        rintro rfl
        rw [one_pow, mul_one] at hunram
        have hlt : v ^ 2 < u ^ 2 := by nlinarith
        have hv1le : 1 ≤ v ^ 2 := pow_pos hv 2
        omega
      omega
    have hqb_split : ∀ q : ℕ, q.Prime → q ∣ b → q ≠ p → (4 * p) ∣ q - 1 := by
      intro q hq hqb hqnep
      have hqw : q ∣ w := dvd_trans hqb ⟨a, by rw [hwb, mul_comm]⟩
      have hq4_1 : q % 4 = 1 := hq4 q hq hqw
      have hq4dvd : 4 ∣ q - 1 := by
        have := hq.two_le
        omega
      obtain ⟨Q, hQmul, hQmod⟩ := cofactor_mod hpOdd ((u ^ 2 : ℕ) : ℤ) ((v ^ 2 : ℕ) : ℤ)
      have hQeq : Q = (b : ℤ) ^ p := by
        have hZ1 : ((u ^ 2 : ℕ) : ℤ) ^ p + ((v ^ 2 : ℕ) : ℤ) ^ p =
            (2 * (a : ℤ) ^ p) * (b : ℤ) ^ p := by
          have h1 : (u ^ 2) ^ p + (v ^ 2) ^ p = (2 * a ^ p) * b ^ p := by
            rw [heq, hwb, mul_pow]
            ring
          exact_mod_cast h1
        have hZ2 : ((u ^ 2 : ℕ) : ℤ) + ((v ^ 2 : ℕ) : ℤ) = 2 * (a : ℤ) ^ p := by
          exact_mod_cast hunram
        rw [hZ2] at hQmul
        have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast hapos
        have hne : (2 * (a : ℤ) ^ p) ≠ 0 := by positivity
        exact mul_left_cancel₀ hne (hQmul.symm.trans hZ1)
      have hq_not_sum : ¬ q ∣ u ^ 2 + v ^ 2 := by
        intro hqs
        have hqsZ : (q : ℤ) ∣ ((u ^ 2 : ℕ) : ℤ) + ((v ^ 2 : ℕ) : ℤ) := by
          exact_mod_cast hqs
        have hqQ : (q : ℤ) ∣ Q := by
          rw [hQeq]
          exact dvd_pow (Int.natCast_dvd_natCast.mpr hqb) hp.ne_zero
        have hqdiff : (q : ℤ) ∣ Q - (p : ℤ) * ((u ^ 2 : ℕ) : ℤ) ^ (p - 1) :=
          dvd_trans hqsZ hQmod
        have hqpu : (q : ℤ) ∣ (p : ℤ) * ((u ^ 2 : ℕ) : ℤ) ^ (p - 1) := by
          have hid : (p : ℤ) * ((u ^ 2 : ℕ) : ℤ) ^ (p - 1) =
              Q - (Q - (p : ℤ) * ((u ^ 2 : ℕ) : ℤ) ^ (p - 1)) := by ring
          rw [hid]
          exact dvd_sub hqQ hqdiff
        have hqpuN : q ∣ p * (u ^ 2) ^ (p - 1) := by
          exact_mod_cast hqpu
        rcases hq.dvd_mul.mp hqpuN with hqp | hqup
        · exact hqnep ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
        · have hqu2 : q ∣ u ^ 2 := hq.dvd_of_dvd_pow hqup
          have hqu : q ∣ u := hq.dvd_of_dvd_pow hqu2
          have hqg : q ∣ u.gcd w := Nat.dvd_gcd hqu hqw
          rw [huw.gcd_eq_one] at hqg
          exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
      have : Fact q.Prime := ⟨hq⟩
      have hqv : ¬ q ∣ v := by
        intro hqv'
        have hqg : q ∣ v.gcd w := Nat.dvd_gcd hqv' hqw
        rw [hvw.gcd_eq_one] at hqg
        exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
      have hv2Z : (-((v ^ 2 : ℕ) : ZMod q)) ≠ 0 := by
        intro h
        have hv0 : ((v ^ 2 : ℕ) : ZMod q) = 0 := neg_eq_zero.mp h
        have hqv2 : q ∣ v ^ 2 := (ZMod.natCast_eq_zero_iff (v ^ 2) q).mp hv0
        exact hqv (hq.dvd_of_dvd_pow hqv2)
      have hpowZ : (((u ^ 2 : ℕ) : ZMod q)) ^ p = (-((v ^ 2 : ℕ) : ZMod q)) ^ p := by
        have hsum0 : (((u ^ 2) ^ p + (v ^ 2) ^ p : ℕ) : ZMod q) = 0 := by
          have hd : q ∣ (u ^ 2) ^ p + (v ^ 2) ^ p := by
            rw [heq]
            exact dvd_mul_of_dvd_right (dvd_pow hqw hp.ne_zero) 2
          exact (ZMod.natCast_eq_zero_iff _ q).mpr hd
        have hcast : ((u ^ 2 : ℕ) : ZMod q) ^ p + ((v ^ 2 : ℕ) : ZMod q) ^ p = 0 := by
          simpa only [Nat.cast_add, Nat.cast_pow] using hsum0
        rw [hpOdd.neg_pow]
        exact eq_neg_of_add_eq_zero_left hcast
      rcases equal_or_split hp hv2Z hpowZ with heqZ | hpdvd
      · exfalso
        have hsumZ : ((u ^ 2 + v ^ 2 : ℕ) : ZMod q) = 0 := by
          rw [Nat.cast_add, heqZ, neg_add_cancel]
        exact hq_not_sum ((ZMod.natCast_eq_zero_iff (u ^ 2 + v ^ 2) q).mp hsumZ)
      · have hcop4p : (4 : ℕ).Coprime p := by
          have h2p : (2 : ℕ).Coprime p :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
              have := Nat.mod_eq_zero_of_dvd h; omega)
          rw [show (4 : ℕ) = 2 ^ 2 by decide]
          exact h2p.pow_left 2
        exact hcop4p.mul_dvd_of_dvd_of_dvd hq4dvd hpdvd
    exact h1 hp hp5 hv hvu ha5 hbpos hwb huv huw hvw hu hv1 ha4 hb4 hw8_iff hq4 hqb_split hunram heq
  · have hp_sum : p ∣ u ^ 2 + v ^ 2 := by
      rw [hram]
      have hp1 : 0 < p - 1 := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p hp1.ne') 2) (a ^ p)
    have hlt_u2 : p ^ (p - 1) < u ^ 2 := by
      have ha1 : 1 ≤ a ^ p := pow_pos hapos p
      have hge : 2 * p ^ (p - 1) ≤ u ^ 2 + v ^ 2 := by
        rw [hram]
        calc 2 * p ^ (p - 1) = 2 * p ^ (p - 1) * 1 := by ring
          _ ≤ 2 * p ^ (p - 1) * a ^ p := Nat.mul_le_mul_left _ ha1
      have hvlt : v ^ 2 < u ^ 2 := by nlinarith
      omega
    exact h2 hp hp5 hp4 hpw hv hvu hapos haw hw5 huv huw hvw hu hv1 ha4 hw8_iff hq4 hp_sum hlt_u2 hram heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1_H2_R1
