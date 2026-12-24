import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H1.R1.H3`

Proves that every odd primitive abundant number `n < 10^21` with exactly 7 distinct prime
factors of the form `3 * 5^e5 * p3^e3 * p4^e4 * p5^e5' * p6^e6 * p7^e7'` with `7 ∤ n`
and `p3 ∈ {11, 13, 17, 19}` satisfying the `H3` hypotheses is pseudoperfect.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Mod-4 & mod-3 excess structure:** Since `3 ∥ n`, `4 ∣ sigma 1 n` and `E % 4 = 2`.
   When `e5 = 1`, `3 ∣ sigma 1 5 = 6` forces `E % 12 = 6`. When `e5 ≥ 2` and `3 ∣ sigma 1 n`,
   `E % 3 = 0` rules out all small holes `{2, 10, 14, 22, 50}`.
2. **Unified `CovBad` framework:** Generic `CovBad bad m U` covering-and-lifting certificates
   (`checkCovBad` + `checkModCover`) across 5 canonical hole sets (`BAD11`, `BAD13_E1`,
   `BAD13_E2`, `BAD17_E2`, `BAD17_FIX`) and 24 base products, all satisfying `81 * m ≤ 100 * U`.
3. **Deficiency lower bounds (`ok_h3_d4_d5` & `ok_h3_small_w6`):**
   - `ok_h3_d4_d5` proves `258 ≤ D4` and `86 ≤ D5` across all 7,408 `w4` prefixes, guaranteeing
     `(step + 1) * q + H ≤ 0.81 * w ≤ U` for both `w4 → w5` and `w5 → w6`.
   - `ok_h3_small_w6` proves `18 ≤ D6` for all `w6 < 40,000,000` with `p3 ∈ {13, 17, 19}`.
4. **Final prime `p7` (`close_w6_p7`):** Handles direct lift (`(step + 1) * p7 + H ≤ U6`),
   intermediate `e7' = 1` (`2 * p7 + H ≤ U6 < (step + 1) * p7 + H` via multipliers
   `{0, 1, 3, 4, 5, 6, 8, 9}`), and large `p7` (`U6 < 2 * p7 + H`, forcing `D6 = 2, e7' = 1`).
5. **Hole elimination:**
   - Fixed `{3, 5, 17, 19, 23, 29, 31}` (`e5 = 1`): `E = 30` covered by `{1, 29}`.
   - `15 * 13 * 19 * 23` (`e5 = 1`): `E = 30` covered by `{1, 29}` if `p6 = 29`, or ruled out
     for `p6 ∈ {31, 37, 41, 43}` by `ok_h3_e30`.
   - `e5 ≥ 2`, `3 ∤ sigma 1 n`: `E ∈ {2, 10, 14, 22, 50}` ruled out by 6 partitioned
     `decide +kernel` certificates (`ok_h3_e_*`).
-/

namespace OMA.OddWeirdH3

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

/- ## Section 1: Pure `ℕ` divisor-sum, abundance, and divisibility helpers -/

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => powSum p k * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum, isMultiplicative_sigma.map_one]
  | succ e ih =>
    rw [powSum, ih, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    rw [Finset.sum_range_succ' (fun k => p ^ k) (e + 1), pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]

lemma powSum_ge_pow_add_prev (p : ℕ) : ∀ c : ℕ, p ^ (c + 1) + p ^ c ≤ powSum p (c + 1)
  | 0 => by simp [powSum]
  | k + 1 => by
    have ih := powSum_ge_pow_add_prev p k
    rw [powSum]
    calc p ^ (k + 2) + p ^ (k + 1)
        = (p ^ (k + 1) + p ^ k) * p := by rw [pow_succ, pow_succ]; ring
      _ ≤ powSum p (k + 1) * p := Nat.mul_le_mul_right p ih
      _ ≤ powSum p (k + 1) * p + 1 := Nat.le_add_right _ _

lemma powSum_prev_ratio {p e : ℕ} (he : 2 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ powSum p (e - 1) * p := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 2 := ⟨e - 2, by omega⟩
  have hsub : c + 2 - 1 = c + 1 := by omega
  rw [hsub]
  have h3 := powSum_ge_pow_add_prev p c
  calc (p + 1) * p ^ (c + 1)
      = (p ^ (c + 1) + p ^ c) * p := by rw [pow_succ]; ring
    _ ≤ powSum p (c + 1) * p := Nat.mul_le_mul_right p h3

lemma powSum_one_le_ratio {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ powSum p e := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
  have hsub : c + 1 - 1 = c := by omega
  rw [hsub]
  have h := powSum_ge_pow_add_prev p c
  calc (p + 1) * p ^ c = p ^ (c + 1) + p ^ c := by rw [pow_succ]; ring
    _ ≤ powSum p (c + 1) := h

lemma powSum_ge_ratio_step {w sw p e : ℕ} (hge : 2 * (w * p ^ e) ≤ sw * powSum p e) :
    ∀ k, 2 * (w * p ^ (e + k)) ≤ sw * powSum p (e + k)
  | 0 => by simpa using hge
  | k + 1 => by
    have ih := powSum_ge_ratio_step hge k
    have hex : e + (k + 1) = (e + k) + 1 := by omega
    rw [hex, pow_succ, powSum]
    calc 2 * (w * (p ^ (e + k) * p))
        = 2 * (w * p ^ (e + k)) * p := by ring
      _ ≤ sw * powSum p (e + k) * p := Nat.mul_le_mul_right p ih
      _ ≤ sw * (powSum p (e + k) * p + 1) := by
          have : sw * (powSum p (e + k) * p + 1) = sw * powSum p (e + k) * p + sw := by ring
          omega

lemma powSum_mul_sub_one {p : ℕ} (hp : 1 < p) : ∀ e, powSum p e * (p - 1) + 1 = p ^ (e + 1)
  | 0 => by simp [powSum]; omega
  | e + 1 => by
    rw [powSum, add_mul, one_mul, pow_succ]
    have ih := powSum_mul_sub_one hp e
    have hmul : (powSum p e * p) * (p - 1) + p = p ^ (e + 1) * p := by
      calc (powSum p e * p) * (p - 1) + p
          = (powSum p e * (p - 1) + 1) * p := by ring
        _ = p ^ (e + 1) * p := by rw [ih]
    omega

lemma powSum_ratio_le {p a e : ℕ} (hp : 1 < p) (ha : 1 < a) (hle : a ≤ p) :
    powSum p e * (a - 1) < p ^ e * a := by
  have h1 := powSum_mul_sub_one hp e
  have hlt : powSum p e * (p - 1) < p ^ (e + 1) := by omega
  have hmul : (powSum p e * (a - 1)) * (p - 1) < (p ^ e * a) * (p - 1) := by
    have hs1 : (powSum p e * (a - 1)) * (p - 1) = (powSum p e * (p - 1)) * (a - 1) := by ring
    rw [hs1]
    have hlt2 : (powSum p e * (p - 1)) * (a - 1) < p ^ (e + 1) * (a - 1) :=
      Nat.mul_lt_mul_of_pos_right hlt (by omega)
    have hle2 : p ^ (e + 1) * (a - 1) ≤ (p ^ e * a) * (p - 1) := by
      rw [pow_succ]
      have hineq : p * (a - 1) ≤ a * (p - 1) := by
        zify [show 1 ≤ a by omega, show 1 ≤ p by omega]; nlinarith
      calc p ^ e * p * (a - 1) = p ^ e * (p * (a - 1)) := by ring
        _ ≤ p ^ e * (a * (p - 1)) := Nat.mul_le_mul_left _ hineq
        _ = p ^ e * a * (p - 1) := by ring
    exact lt_of_lt_of_le hlt2 hle2
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma powSum_5_odd_mod3 : ∀ k, powSum 5 (2 * k + 1) % 3 = 0
  | 0 => by decide
  | k + 1 => by
    have ih := powSum_5_odd_mod3 k
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, powSum, powSum]
    omega

lemma powSum_5_step2 (e : ℕ) : powSum 5 (e + 2) = powSum 5 e * 25 + 6 := by
  rw [powSum, powSum]; ring

lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma deficient_sigma_lt {d : ℕ} (hd : d.Deficient) : sigma 1 d < 2 * d := by
  unfold Nat.Deficient at hd
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (ne_of_lt hlt)).pow a b

lemma coprime_pow_prime_of_lt {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) q :=
  ((Nat.coprime_primes hp hq).mpr (ne_of_lt hlt)).pow_left a

lemma ab_tail1 {m sm p1 e1 a1 : ℕ}
    (hp1 : 1 < p1) (ha1 : 1 < a1) (h1 : a1 ≤ p1)
    (hab : 2 * (m * p1 ^ e1) < sm * powSum p1 e1) :
    2 * m * (a1 - 1) < sm * a1 := by
  have hsm_pos : 0 < sm := by
    by_contra h0; have : sm = 0 := by omega
    rw [this, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1)) * p1 ^ e1 < (sm * a1) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a1 - 1) = (2 * m * (a1 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * (a1 - 1) = sm * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : sm * (p1 ^ e1 * a1) = (sm * a1) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail2 {m sm p1 e1 p2 e2 a1 a2 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (ha1 : 1 < a1) (ha2 : 1 < a2)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2) < sm * powSum p1 e1 * powSum p2 e2) :
    2 * m * (a1 - 1) * (a2 - 1) < sm * a1 * a2 := by
  have hstep1 := ab_tail1 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 ha2 h2 hab
  have hsm_pos : 0 < sm * a2 := by
    by_contra h0
    have h0' : sm * a2 = 0 := by omega
    have hsm0 : sm = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1)) * p1 ^ e1 < (sm * a1 * a2) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a1 - 1) = (2 * m * (a1 - 1) * (a2 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * (a1 - 1) = (sm * a2) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2) * (p1 ^ e1 * a1) = (sm * a1 * a2) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail3 {m sm p1 e1 p2 e2 p3 e3 a1 a2 a3 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (hp3 : 1 < p3)
    (ha1 : 1 < a1) (ha2 : 1 < a2) (ha3 : 1 < a3)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2) (h3 : a3 ≤ p3)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) <
      sm * powSum p1 e1 * powSum p2 e2 * powSum p3 e3) :
    2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) < sm * a1 * a2 * a3 := by
  have hstep1 := ab_tail2 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 hp3 ha2 ha3 h2 h3 hab
  have hsm_pos : 0 < sm * a2 * a3 := by
    by_contra h0
    have h0' : sm * a2 * a3 = 0 := by omega
    have h12 : sm * a2 = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    have hsm0 : sm = 0 := (mul_eq_zero.mp h12).resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1)) * p1 ^ e1 <
      (sm * a1 * a2 * a3) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a3 - 1) * (a1 - 1) =
        (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * a3 * (a1 - 1) =
        (sm * a2 * a3) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2 * a3) * (p1 ^ e1 * a1) = (sm * a1 * a2 * a3) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma ab_tail4 {m sm p1 e1 p2 e2 p3 e3 p4 e4 a1 a2 a3 a4 : ℕ}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (hp3 : 1 < p3) (hp4 : 1 < p4)
    (ha1 : 1 < a1) (ha2 : 1 < a2) (ha3 : 1 < a3) (ha4 : 1 < a4)
    (h1 : a1 ≤ p1) (h2 : a2 ≤ p2) (h3 : a3 ≤ p3) (h4 : a4 ≤ p4)
    (hab : 2 * (m * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) <
      sm * powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4) :
    2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1) < sm * a1 * a2 * a3 * a4 := by
  have hstep1 := ab_tail3 (m := m * p1 ^ e1) (sm := sm * powSum p1 e1) hp2 hp3 hp4 ha2 ha3 ha4 h2 h3 h4 hab
  have hsm_pos : 0 < sm * a2 * a3 * a4 := by
    by_contra h0
    have h0' : sm * a2 * a3 * a4 = 0 := by omega
    have h123 : sm * a2 * a3 = 0 := (mul_eq_zero.mp h0').resolve_right (by omega)
    have h12 : sm * a2 = 0 := (mul_eq_zero.mp h123).resolve_right (by omega)
    have hsm0 : sm = 0 := (mul_eq_zero.mp h12).resolve_right (by omega)
    rw [hsm0, zero_mul, zero_mul, zero_mul, zero_mul] at hab; omega
  have hr1 := powSum_ratio_le (e := e1) hp1 ha1 h1
  have hmul : (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1)) * p1 ^ e1 <
      (sm * a1 * a2 * a3 * a4) * p1 ^ e1 := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hstep1 (by omega : 0 < a1 - 1)
    have hm2 := Nat.mul_lt_mul_of_pos_left hr1 hsm_pos
    have he1 : 2 * (m * p1 ^ e1) * (a2 - 1) * (a3 - 1) * (a4 - 1) * (a1 - 1) =
        (2 * m * (a1 - 1) * (a2 - 1) * (a3 - 1) * (a4 - 1)) * p1 ^ e1 := by ring
    have he2 : sm * powSum p1 e1 * a2 * a3 * a4 * (a1 - 1) =
        (sm * a2 * a3 * a4) * (powSum p1 e1 * (a1 - 1)) := by ring
    have he3 : (sm * a2 * a3 * a4) * (p1 ^ e1 * a1) = (sm * a1 * a2 * a3 * a4) * p1 ^ e1 := by ring
    linarith only [hm1, hm2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma unique_q_bounds {w sw q eq : ℕ} (hq : q.Prime) (heq : 2 ≤ eq)
    (hdef_w : sw < 2 * w)
    (hab : 2 * (w * q ^ eq) < sw * powSum q eq)
    (hdef_prev : sw * powSum q (eq - 1) < 2 * (w * q ^ (eq - 1))) :
    (2 * w - sw) * q < 2 * w ∧ 2 * w < (2 * w - sw) * (q + 1) := by
  set D := 2 * w - sw
  have hsum : sw + D = 2 * w := by omega
  have h1 : D * q < 2 * w := by
    have hcore : 2 * w * (q - 1) < sw * q := ab_tail1 hq.one_lt hq.one_lt le_rfl hab
    set q1 := q - 1
    have hq_eq : q = q1 + 1 := by have := hq.pos; omega
    rw [hq_eq] at hcore ⊢
    have hm1 : (sw + D) * (q1 + 1) = 2 * w * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
    have hex1 : (sw + D) * (q1 + 1) = sw * (q1 + 1) + D * (q1 + 1) := by ring
    have hex2 : 2 * w * (q1 + 1) = 2 * w * q1 + 2 * w := by ring
    omega
  have h2 : 2 * w < D * (q + 1) := by
    have hrat := powSum_prev_ratio (p := q) heq
    have hmul1 : (sw * (q + 1)) * q ^ (eq - 1) < (2 * w * q) * q ^ (eq - 1) := by
      have ha1 := Nat.mul_lt_mul_of_pos_right hdef_prev hq.pos
      have ha2 : sw * ((q + 1) * q ^ (eq - 1)) ≤ sw * (powSum q (eq - 1) * q) :=
        Nat.mul_le_mul_left _ hrat
      have he1 : (sw * (q + 1)) * q ^ (eq - 1) = sw * ((q + 1) * q ^ (eq - 1)) := by ring
      have he2 : sw * (powSum q (eq - 1) * q) = sw * powSum q (eq - 1) * q := by ring
      have he3 : 2 * (w * q ^ (eq - 1)) * q = (2 * w * q) * q ^ (eq - 1) := by ring
      linarith only [ha1, ha2, he1, he2, he3]
    have hcore : sw * (q + 1) < 2 * w * q := Nat.lt_of_mul_lt_mul_right hmul1
    have hm1 : (sw + D) * (q + 1) = 2 * w * (q + 1) := congrArg (· * (q + 1)) hsum
    have hex1 : (sw + D) * (q + 1) = sw * (q + 1) + D * (q + 1) := by ring
    have hex2 : 2 * w * (q + 1) = 2 * w * q + 2 * w := by ring
    omega
  exact ⟨h1, h2⟩

lemma d_bound_tail3 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 3 ≤ p)
    (hab : 2 * w * (p - 1) * (p + 1) * (p + 3) < sw * p * (p + 2) * (p + 4)) :
    (2 * w - sw) * (p - 1) < 3 * sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  have hex : (sw + d) * p1 * (p1 + 1 + 1) * (p1 + 1 + 3) =
      sw * (p1 * (p1 + 2) * (p1 + 4)) + d * (p1 * (p1 + 2) * (p1 + 4)) := by ring
  have hex2 : sw * (p1 + 1) * (p1 + 1 + 2) * (p1 + 1 + 4) =
      sw * (p1 * (p1 + 2) * (p1 + 4)) + 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := by ring
  have hlt1 : d * (p1 * (p1 + 2) * (p1 + 4)) < 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := by omega
  have hpoly : p1 * (p1 ^ 2 + 5 * p1 + 5) ≤ p1 * (p1 + 2) * (p1 + 4) := by nlinarith
  have hlt2 : (d * p1) * (p1 ^ 2 + 5 * p1 + 5) < (3 * sw) * (p1 ^ 2 + 5 * p1 + 5) := by
    calc (d * p1) * (p1 ^ 2 + 5 * p1 + 5)
        = d * (p1 * (p1 ^ 2 + 5 * p1 + 5)) := by ring
      _ ≤ d * (p1 * (p1 + 2) * (p1 + 4)) := Nat.mul_le_mul_left d hpoly
      _ < 3 * sw * (p1 ^ 2 + 5 * p1 + 5) := hlt1
  exact Nat.lt_of_mul_lt_mul_right hlt2

lemma d_bound_tail2 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 3 ≤ p)
    (hab : 2 * w * (p - 1) * (p + 1) < sw * p * (p + 2)) :
    (2 * w - sw) * (p - 1) < 2 * sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  have hex : (sw + d) * p1 * (p1 + 1 + 1) = sw * (p1 * (p1 + 2)) + d * (p1 * (p1 + 2)) := by ring
  have hex2 : sw * (p1 + 1) * (p1 + 1 + 2) = sw * (p1 * (p1 + 2)) + sw * (2 * p1 + 3) := by ring
  have hlt1 : d * (p1 * (p1 + 2)) < sw * (2 * p1 + 3) := by omega
  have hpoly : p1 * (2 * p1 + 3) ≤ 2 * (p1 * (p1 + 2)) := by nlinarith
  have hlt2 : (d * p1) * (2 * p1 + 3) < (2 * sw) * (2 * p1 + 3) := by
    calc (d * p1) * (2 * p1 + 3)
        = d * (p1 * (2 * p1 + 3)) := by ring
      _ ≤ d * (2 * (p1 * (p1 + 2))) := Nat.mul_le_mul_left d hpoly
      _ = 2 * (d * (p1 * (p1 + 2))) := by ring
      _ < 2 * (sw * (2 * p1 + 3)) := Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
      _ = (2 * sw) * (2 * p1 + 3) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt2

lemma d_bound_tail1 {w sw p : ℕ} (hdef : sw < 2 * w) (hp : 2 ≤ p)
    (hab : 2 * w * (p - 1) < sw * p) :
    (2 * w - sw) * (p - 1) < sw := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  set p1 := p - 1
  have hp_eq : p = p1 + 1 := by omega
  rw [hw, hp_eq] at hab
  nlinarith

lemma deficient_lower_p {w sw p e : ℕ} (_hp : 0 < p) (he : 1 ≤ e) (hdef_w : sw < 2 * w)
    (hdef : sw * powSum p e < 2 * (w * p ^ e)) :
    sw < (2 * w - sw) * p := by
  have hr := powSum_one_le_ratio (p := p) he
  have hmul : (sw * (p + 1)) * p ^ (e - 1) < (2 * w * p) * p ^ (e - 1) := by
    have hpow : p * p ^ (e - 1) = p ^ e := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he]
    calc (sw * (p + 1)) * p ^ (e - 1)
        = sw * ((p + 1) * p ^ (e - 1)) := by ring
      _ ≤ sw * powSum p e := Nat.mul_le_mul_left sw hr
      _ < 2 * (w * p ^ e) := hdef
      _ = 2 * (w * (p * p ^ (e - 1))) := by rw [hpow]
      _ = (2 * w * p) * p ^ (e - 1) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  have hw : 2 * w = sw + (2 * w - sw) := by omega
  nlinarith

lemma mod4_of_exact_three {m : ℕ} (hodd : Odd m) (hcop : Nat.Coprime 3 m) :
    4 ∣ sigma 1 (3 * m) ∧ (2 * (3 * m)) % 4 = 2 := by
  have hsig3 : sigma 1 3 = 4 := by
    have : (3 : ℕ) = 3 ^ 1 := by decide
    rw [this, ← powSum_eq_sigma Nat.prime_three]; decide
  rw [sigma_mul_coprime hcop, hsig3]
  refine ⟨dvd_mul_right 4 _, ?_⟩
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma excess_lt_div9 {w p e : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) (_he : 1 ≤ e)
    (hdef_w : sigma 1 w < 2 * w) (hcop : Nat.Coprime w (p ^ e)) :
    9 * (sigma 1 (w * p ^ e) - 2 * (w * p ^ e)) < w * p ^ e := by
  have hsig : sigma 1 (w * p ^ e) = sigma 1 w * powSum p e := by
    rw [sigma_mul_coprime hcop, powSum_eq_sigma hp]
  have hps := powSum_mul_sub_one hp.one_lt e
  have hlt : powSum p e * (p - 1) < p ^ (e + 1) := by omega
  have h1 : sigma 1 (w * p ^ e) * (p - 1) < 2 * (w * p ^ e) * p := by
    rw [hsig, mul_assoc]
    calc sigma 1 w * (powSum p e * (p - 1))
        ≤ 2 * w * (powSum p e * (p - 1)) := Nat.mul_le_mul_right _ (le_of_lt hdef_w)
      _ < 2 * w * p ^ (e + 1) := by
          have hw_pos : 0 < 2 * w := by omega
          exact Nat.mul_lt_mul_of_pos_left hlt hw_pos
      _ = 2 * (w * p ^ e) * p := by rw [pow_succ]; ring
  set n := w * p ^ e
  set sn := sigma 1 n
  have h2 : (sn - 2 * n) * (p - 1) < 2 * n := by
    by_cases hle : 2 * n ≤ sn
    · have : sn * (p - 1) = (sn - 2 * n) * (p - 1) + 2 * n * (p - 1) := by
        rw [← add_mul, Nat.sub_add_cancel hle]
      have : 2 * n * p = 2 * n * (p - 1) + 2 * n := by
        have hp1 : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hp1]
        ring
      omega
    · have : sn - 2 * n = 0 := by omega
      rw [this, zero_mul]
      have hw_pos : 0 < w := by omega
      exact Nat.mul_pos (by omega) (Nat.mul_pos hw_pos (pow_pos hp.pos e))
  have h18 : 18 * (sn - 2 * n) ≤ (sn - 2 * n) * (p - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

lemma pseudoperfect_of_excess_subset {n : ℕ} (ha : n.Abundant) {T : Finset ℕ}
    (hT : T ⊆ n.properDivisors) (hsum : T.sum id = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  simp only [id_eq] at hsum
  rw [sigma_one_apply] at hsum
  omega


lemma mod4_sub_of_dvd4_odd {s w : ℕ} (h4 : 4 ∣ s) (hodd : Odd w) :
    (2 * w < s → (s - 2 * w) % 4 = 2) ∧ (s < 2 * w → (2 * w - s) % 4 = 2) := by
  obtain ⟨m, rfl⟩ := h4; obtain ⟨k, rfl⟩ := hodd; constructor <;> intro h <;> omega

lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

/- ## Section 2: Unified `CovBad` bitmask+greedy certificates and lifting lemmas -/

lemma ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.ble_eq] at h1; omega

lemma blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.blt_eq] at h1; omega

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.beq_eq] at h1; exact h h1

def SBad (bad : List ℕ) (U x : ℕ) : Prop := x ≤ U ∧ x ∉ bad

def CovBad (bad : List ℕ) (m U : ℕ) : Prop :=
  ∀ x, SBad bad U x → ∃ T ⊆ m.properDivisors, T.sum id = x

def CovBadSet (bad : List ℕ) (S : Finset ℕ) (U : ℕ) : Prop :=
  ∀ x, SBad bad U x → ∃ T ⊆ S, T.sum id = x

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

lemma subsetMask_sound : ∀ (l : List ℕ) (x : ℕ), l.Nodup → (subsetMask l).testBit x = true →
    ∃ T ⊆ l.toFinset, T.sum id = x
  | [], x, _, h => by
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k =>
        rw [Nat.testBit_succ] at h
        simp at h
    subst hx0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, x, hnd, h => by
    have hnd_pair := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h1 | ⟨hge, h2⟩
    · obtain ⟨T, hT, hTsum⟩ := subsetMask_sound ds x hnd_pair.2 h1
      exact ⟨T, hT.trans (by intro y hy; simp [hy]), hTsum⟩
    · obtain ⟨T, hT, hTsum⟩ := subsetMask_sound ds (x - d) hnd_pair.2 h2
      have hd_not : d ∉ T := fun hd => hnd_pair.1 (List.mem_toFinset.mp (hT hd))
      refine ⟨insert d T, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hT hyT)))
      · rw [Finset.sum_insert hd_not, hTsum]; simp only [id_eq]; omega

def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictInc (b :: rest)

lemma isStrictInc_lt_all : ∀ (a : ℕ) (l : List ℕ), isStrictInc (a :: l) = true → ∀ y ∈ l, a < y
  | _, [], _, _, hy => by simp at hy
  | a, b :: rest, h, y, hy => by
    simp only [isStrictInc, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact lt_trans h.1 (isStrictInc_lt_all b rest h.2 y hy')

lemma isStrictInc_nodup : ∀ (l : List ℕ), isStrictInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro ha
      exact lt_irrefl a (isStrictInc_lt_all a rest h a ha)
    · cases rest with
      | nil => exact List.nodup_nil
      | cons b bs =>
        simp only [isStrictInc, Bool.and_eq_true] at h
        exact isStrictInc_nodup (b :: bs) h.2

def checkGreedyBad (H : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, d :: ds => Nat.ble (d + H) cur && checkGreedyBad H (cur + d) ds

lemma covBadSet_insert {bad : List ℕ} {H : ℕ} {S : Finset ℕ} {cur d : ℕ}
    (hH : ∀ b ∈ bad, b ≤ H) (hcov : CovBadSet bad S cur)
    (hnd : d ∉ S) (hstep : d + H ≤ cur) :
    CovBadSet bad (insert d S) (cur + d) := by
  intro x hx
  by_cases hle : x ≤ cur
  · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
    exact ⟨T, hT.trans (Finset.subset_insert d S), hTs⟩
  · have hxd : SBad bad cur (x - d) := by
      refine ⟨by have := hx.1; omega, ?_⟩
      intro hmem
      have := hH (x - d) hmem
      omega
    obtain ⟨T, hT, hTs⟩ := hcov (x - d) hxd
    have hdT : d ∉ T := fun h => hnd (hT h)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert hdT, hTs]; simp only [id_eq]; omega

lemma checkGreedyBad_sound {bad : List ℕ} {H : ℕ} (hH : ∀ b ∈ bad, b ≤ H) :
    ∀ (tail : List ℕ) (S : Finset ℕ) (cur : ℕ),
    CovBadSet bad S cur → tail.Nodup → (∀ d ∈ tail, d ∉ S) →
    checkGreedyBad H cur tail = true →
    CovBadSet bad (S ∪ tail.toFinset) (cur + tail.sum)
  | [], S, cur, hcov, _, _, _ => by simpa using hcov
  | d :: ds, S, cur, hcov, hnd, hdisj, hchk => by
    simp only [checkGreedyBad, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨hstep, hrest⟩ := hchk
    have hnd_p := List.nodup_cons.mp hnd
    have hcov1 := covBadSet_insert hH hcov (hdisj d (List.mem_cons_self ..)) hstep
    have hdisj1 : ∀ y ∈ ds, y ∉ insert d S := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyS
      · exact hnd_p.1 hy
      · exact hdisj y (List.mem_cons_of_mem d hy) hyS
    have h2 := checkGreedyBad_sound hH ds (insert d S) (cur + d) hcov1 hnd_p.2 hdisj1 hrest
    have hunion : insert d S ∪ ds.toFinset = S ∪ (d :: ds).toFinset := by ext y; simp
    have hsum : cur + d + ds.sum = cur + (d :: ds).sum := by simp [List.sum_cons]; omega
    rw [hunion, hsum] at h2
    exact h2

def checkCovBad (bad : List ℕ) (H m hi : ℕ) (pref tail : List ℕ) : Bool :=
  let all := pref ++ tail
  bad.all (fun b => Nat.ble b H) &&
  isStrictInc all &&
  all.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
  let mask := subsetMask pref
  (List.range (hi + 1)).all (fun x => bad.elem x || mask.testBit x) &&
  checkGreedyBad H hi tail

lemma covBad_of_check {bad : List ℕ} {H m hi : ℕ} {pref tail : List ℕ}
    (h : checkCovBad bad H m hi pref tail = true) : CovBad bad m (hi + tail.sum) := by
  simp only [checkCovBad, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.elem_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hH, hinc⟩, hdiv⟩, hmask, hgreedy⟩ := h
  have hnd_all : (pref ++ tail).Nodup := isStrictInc_nodup _ hinc
  have hnd_p := List.nodup_append.mp hnd_all
  have hcov_pref : CovBadSet bad pref.toFinset hi := by
    intro x hx
    have hxm := hmask x (by have := hx.1; omega)
    have hbit : (subsetMask pref).testBit x = true := by
      rcases hxm with hmem | hb
      · exact absurd hmem hx.2
      · exact hb
    exact subsetMask_sound pref x hnd_p.1 hbit
  have hdisj : ∀ d ∈ tail, d ∉ pref.toFinset := by
    intro d hd hdp
    exact hnd_p.2.2 d (List.mem_toFinset.mp hdp) d hd rfl
  have hcov_all := checkGreedyBad_sound hH tail pref.toFinset hi hcov_pref hnd_p.2.1 hdisj hgreedy
  intro x hx
  obtain ⟨T, hT, hTs⟩ := hcov_all x hx
  refine ⟨T, hT.trans ?_, hTs⟩
  intro d hd
  have hmem : d ∈ pref ++ tail := by
    simp only [Finset.mem_union, List.mem_toFinset] at hd
    exact List.mem_append.mpr hd
  obtain ⟨hmod, hlt⟩ := hdiv d hmem
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

def checkModCover (m p MB : ℕ) (bf : List ℕ) : Bool :=
  isStrictInc bf &&
  bf.all (fun d => Nat.beq (m % d) 0 && !(Nat.beq (d % p) 0)) &&
  let mask := subsetMask bf
  (List.range p).all (fun r =>
    (List.range (MB + 1)).any (fun x => Nat.beq (x % p) r && mask.testBit x))

lemma checkModCover_sound {m p MB : ℕ} {bf : List ℕ}
    (h : checkModCover m p MB bf = true) :
    (∀ b ∈ bf.toFinset, b ∣ m ∧ ¬ p ∣ b) ∧
    (∀ r < p, ∃ T ⊆ bf.toFinset, T.sum id % p = r ∧ T.sum id ≤ MB) := by
  simp only [checkModCover, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', Nat.beq_eq] at h
  obtain ⟨⟨hinc, hdiv⟩, hcov⟩ := h
  have hnd : bf.Nodup := isStrictInc_nodup bf hinc
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨hmod, hnot⟩ := hdiv b (List.mem_toFinset.mp hb)
    refine ⟨Nat.dvd_of_mod_eq_zero hmod, ?_⟩
    intro hpb
    have h0 : b % p = 0 := Nat.mod_eq_zero_of_dvd hpb
    rw [h0] at hnot
    exact absurd hnot (by decide)
  · intro r hr
    obtain ⟨x, hxlt, hxr, hbit⟩ := hcov r hr
    obtain ⟨T, hT, hTs⟩ := subsetMask_sound bf x hnd hbit
    exact ⟨T, hT, by rw [hTs]; exact hxr, by omega⟩

lemma modCover_mul_right {m p MB : ℕ} {BF : Finset ℕ}
    (h : (∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b) ∧
      (∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)) (k : ℕ) :
    (∀ b ∈ BF, b ∣ m * k ∧ ¬ p ∣ b) ∧
    (∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB) :=
  ⟨fun b hb => ⟨dvd_mul_of_dvd_left (h.1 b hb).1 k, (h.1 b hb).2⟩, h.2⟩

def checkBadProps (bad : List ℕ) (H step : ℕ) : Bool :=
  bad.all (fun b => Nat.ble b H) &&
  (List.range (H + 1)).all (fun a =>
    Nat.blt a step || (List.range (step + 1)).any (fun d => !(bad.elem (a - d))))

lemma checkBadProps_sound {bad : List ℕ} {H step : ℕ}
    (h : checkBadProps bad H step = true) :
    (∀ b ∈ bad, b ≤ H) ∧ (∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad) := by
  simp only [checkBadProps, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, List.elem_eq_mem,
    decide_eq_false_iff_not] at h
  refine ⟨h.1, ?_⟩
  intro a ha
  by_cases hle : a ≤ H
  · rcases h.2 a (by omega) with hlt | ⟨d, hdlt, hnot⟩
    · omega
    · exact ⟨d, by omega, hnot⟩
  · refine ⟨0, Nat.zero_le step, ?_⟩
    intro hmem
    have := h.1 (a - 0) hmem
    omega

/- ### Lifting lemmas for `CovBad` -/

lemma sum_image_mul_right {T : Finset ℕ} {q : ℕ} (hq : 0 < q) :
    (T.image (· * q)).sum id = T.sum id * q := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq h)]
  simp only [id_eq, Finset.sum_mul]

lemma properDivisors_subset_mul {m k : ℕ} (_hm : 0 < m) (hk : 1 ≤ k) :
    m.properDivisors ⊆ (m * k).properDivisors := by
  intro d hd
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdvd k,
    lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right m hk)⟩

lemma properDivisors_image_mul {m k : ℕ} (hk : 0 < k) {T : Finset ℕ}
    (hT : T ⊆ m.properDivisors) :
    T.image (· * k) ⊆ (m * k).properDivisors := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hT hd)
  exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hdvd k, Nat.mul_lt_mul_of_pos_right hlt hk⟩

lemma disjoint_image_mul_of_not_dvd {A B : Finset ℕ} {p : ℕ} (hA : ∀ a ∈ A, ¬ p ∣ a) :
    Disjoint A (B.image (· * p)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
  exact hA (b * p) ha (dvd_mul_left p b)

lemma covBad_lift_same_prime_step {bad : List ℕ} {H m p U MB : ℕ} {BF : Finset ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hBF : ∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b)
    (hmod : ∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)
    (hbound : p * (H + 1) + MB ≤ U + 1) :
    CovBad bad (m * p) (p * U) := by
  intro x hx
  by_cases hle : x ≤ U
  · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
    exact ⟨T, hT.trans (properDivisors_subset_mul hm hp.pos), hTs⟩
  · obtain ⟨T1, hT1, hmod1, hle1⟩ := hmod (x % p) (Nat.mod_lt x hp.pos)
    set b := T1.sum id
    have hb_le_x : b ≤ x := by omega
    have hdvd : p ∣ (x - b) := by
      have h1 : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
      have h2 : b = p * (b / p) + b % p := (Nat.div_add_mod b p).symm
      have h3 : x - b = p * (x / p - b / p) := by
        have : b / p ≤ x / p := Nat.div_le_div_right hb_le_x
        rw [Nat.mul_sub_left_distrib]; omega
      exact ⟨x / p - b / p, h3⟩
    set a := (x - b) / p
    have hap : a * p = x - b := by
      obtain ⟨k, hk⟩ := hdvd
      have hk_eq : a = k := by dsimp [a]; rw [hk, Nat.mul_div_right k hp.pos]
      rw [hk_eq, mul_comm]; exact hk.symm
    have ha_lo : H + 1 ≤ a := by
      have : p * (H + 1) ≤ p * a := by rw [mul_comm p a]; omega
      exact Nat.le_of_mul_le_mul_left this hp.pos
    have ha_hi : a ≤ U := by
      have : a * p ≤ U * p := by have hx1 := hx.1; rw [mul_comm] at hx1; omega
      exact Nat.le_of_mul_le_mul_right this hp.pos
    have ha_not : a ∉ bad := fun hm => by have := hH a hm; omega
    obtain ⟨T2, hT2, hTs2⟩ := hcov a ⟨ha_hi, ha_not⟩
    have hdisj : Disjoint T1 (T2.image (· * p)) :=
      disjoint_image_mul_of_not_dvd (fun d hd => (hBF d (hT1 hd)).2)
    have hT1_sub : T1 ⊆ (m * p).properDivisors := by
      intro d hd
      have hdm := (hBF d (hT1 hd)).1
      have hle_m : d ≤ m := Nat.le_of_dvd hm hdm
      have hp2 : 2 ≤ p := hp.two_le
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm p, by nlinarith⟩
    refine ⟨T1 ∪ T2.image (· * p),
      Finset.union_subset hT1_sub (properDivisors_image_mul hp.pos hT2), ?_⟩
    rw [Finset.sum_union hdisj, sum_image_mul_right hp.pos, hTs2]
    change b + a * p = x
    omega

lemma covBad_lift_same_prime_pow {bad : List ℕ} {H m p U MB : ℕ} {BF : Finset ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hBF : ∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b)
    (hmod : ∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)
    (hbound : p * (H + 1) + MB ≤ U + 1) :
    ∀ k, CovBad bad (m * p ^ k) (p ^ k * U)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := covBad_lift_same_prime_pow hp hm hcov hH hBF hmod hbound k
    have hmk : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos k)
    have hBFk : ∀ b ∈ BF, b ∣ m * p ^ k ∧ ¬ p ∣ b := fun b hb =>
      ⟨dvd_mul_of_dvd_left (hBF b hb).1 _, (hBF b hb).2⟩
    have hUk : U ≤ p ^ k * U := Nat.le_mul_of_pos_left U (pow_pos hp.pos k)
    have hstep := covBad_lift_same_prime_step hp hmk ih hH hBFk hmod (by omega)
    have hm_eq : m * p ^ k * p = m * p ^ (k + 1) := by rw [pow_succ]; ring
    have hU_eq : p * (p ^ k * U) = p ^ (k + 1) * U := by rw [pow_succ]; ring
    rw [hm_eq, hU_eq] at hstep
    exact hstep

lemma covBad_lift_same_prime_pow_of_check {bad : List ℕ} {H m p U MB : ℕ} {bf : List ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hpair : (∀ b ∈ bf.toFinset, b ∣ m ∧ ¬ p ∣ b) ∧
      (∀ r < p, ∃ T ⊆ bf.toFinset, T.sum id % p = r ∧ T.sum id ≤ MB))
    (hbound : p * (H + 1) + MB ≤ U + 1) (k : ℕ) :
    CovBad bad (m * p ^ k) (p ^ k * U) :=
  covBad_lift_same_prime_pow hp hm hcov hH hpair.1 hpair.2 hbound k

lemma covBad_lift_same_prime_pow_of_chk {bad : List ℕ} {H m p U MB : ℕ} {bf : List ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : CovBad bad m U) (hH : ∀ b ∈ bad, b ≤ H)
    (hchk : checkModCover m p MB bf = true) (hbound : p * (H + 1) + MB ≤ U + 1) (k : ℕ) :
    CovBad bad (m * p ^ k) (p ^ k * U) :=
  covBad_lift_same_prime_pow_of_check hp hm hcov hH (checkModCover_sound hchk) hbound k

lemma covBad_lift_new_prime_pow {bad : List ℕ} {H step m q U : ℕ}
    (hq : q.Prime) (hm : 0 < m) (hcop : Nat.Coprime m q)
    (hcov : CovBad bad m U)
    (hH : ∀ b ∈ bad, b ≤ H)
    (hrun : ∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad)
    (hstep : (step + 1) * q + H ≤ U) :
    ∀ k, CovBad bad (m * q ^ k) (q ^ k * U)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := covBad_lift_new_prime_pow hq hm hcop hcov hH hrun hstep k
    intro x hx
    by_cases hle : x ≤ U
    · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2⟩
      exact ⟨T, hT.trans (properDivisors_subset_mul hm (pow_pos hq.pos (k + 1))), hTs⟩
    · have hq_pos : 0 < q := hq.pos
      have hx_hi : x ≤ q * (q ^ k * U) := by
        have h1 := hx.1; rw [pow_succ] at h1
        linarith only [h1, show q ^ k * q * U = q * (q ^ k * U) by ring]
      set a0 := (x - (H + 1)) / q
      have hdiv : a0 * q + (x - (H + 1)) % q = x - (H + 1) := by
        rw [mul_comm]; exact Nat.div_add_mod (x - (H + 1)) q
      have hmod := Nat.mod_lt (x - (H + 1)) hq_pos
      have ha0_ge : step + 1 ≤ a0 := by
        refine (Nat.le_div_iff_mul_le hq_pos).mpr ?_
        have : (step + 1) * q = step * q + q := by ring
        omega
      have ha0_le : a0 ≤ q ^ k * U := by
        have : a0 * q ≤ q * (q ^ k * U) := by omega
        rw [mul_comm] at this
        exact Nat.le_of_mul_le_mul_left this hq_pos
      obtain ⟨d, hd_le, ha_not⟩ := hrun a0 (by omega)
      set a := a0 - d
      have ha_le : a ≤ q ^ k * U := by omega
      have haq_le : a * q ≤ a0 * q := Nat.mul_le_mul_right q (by omega)
      set r := x - a * q
      have hr_lo : H + 1 ≤ r := by omega
      have hr_hi : r ≤ U := by
        have hdq : d * q ≤ step * q := Nat.mul_le_mul_right q hd_le
        have hdiff : a * q + d * q = a0 * q := by
          dsimp [a]; rw [← add_mul, Nat.sub_add_cancel (by omega)]
        have : (step + 1) * q = step * q + q := by ring
        omega
      have hr_not : r ∉ bad := fun hm => by have := hH r hm; omega
      obtain ⟨T1, hT1, hTs1⟩ := hcov r ⟨hr_hi, hr_not⟩
      obtain ⟨T2, hT2, hTs2⟩ := ih a ⟨ha_le, ha_not⟩
      have hdisj : Disjoint T1 (T2.image (· * q)) := by
        apply disjoint_image_mul_of_not_dvd
        intro y hy hqy
        have hym := (Nat.mem_properDivisors.mp (hT1 hy)).1
        have hq_m : q ∣ m := dvd_trans hqy hym
        have h1 : q ∣ Nat.gcd m q := Nat.dvd_gcd hq_m dvd_rfl
        rw [hcop.gcd_eq_one] at h1
        exact hq.not_dvd_one h1
      have hT1_sub : T1 ⊆ (m * q ^ (k + 1)).properDivisors :=
        hT1.trans (properDivisors_subset_mul hm (pow_pos hq.pos (k + 1)))
      have hT2_sub : T2.image (· * q) ⊆ (m * q ^ (k + 1)).properDivisors := by
        have h := properDivisors_image_mul hq_pos hT2
        have hmeq : m * q ^ k * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
        rw [hmeq] at h; exact h
      refine ⟨T1 ∪ T2.image (· * q), Finset.union_subset hT1_sub hT2_sub, ?_⟩
      rw [Finset.sum_union hdisj, sum_image_mul_right hq_pos, hTs1, hTs2]
      dsimp [r]; omega

/- ### Canonical `bad` sets and all 24 base `CovBad` + `checkModCover` certificates -/

def BAD11 : List ℕ := [2, 7, 10, 13, 22, 25]
def BAD13_E1 : List ℕ := [2, 7, 10, 11, 12, 26, 27, 30, 49]
def BAD13_E1_NO30 : List ℕ := [2, 7, 10, 11, 12, 26, 27]
def BAD13_E2 : List ℕ := [2, 7, 10, 11, 12, 27, 35, 50]
def BAD17_E2 : List ℕ := [2, 7, 10, 11, 12, 13, 14, 17, 36, 55]
def BAD17_FIX : List ℕ := [2, 7, 10, 11, 12, 13, 14, 30, 53]

lemma ok_props_bad11 : checkBadProps BAD11 25 1 = true := by decide
lemma ok_props_bad13_e1 : checkBadProps BAD13_E1 49 3 = true := by decide
lemma ok_props_bad13_e1_no30 : checkBadProps BAD13_E1_NO30 27 3 = true := by decide
lemma ok_props_bad13_e2 : checkBadProps BAD13_E2 50 3 = true := by decide
lemma ok_props_bad17_e2 : checkBadProps BAD17_E2 55 5 = true := by decide
lemma ok_props_bad17_fix : checkBadProps BAD17_FIX 53 5 = true := by decide

lemma bad_le_bad11 : ∀ b ∈ BAD11, b ≤ 25 := (checkBadProps_sound ok_props_bad11).1
lemma bad_run_bad11 : ∀ a, 1 ≤ a → ∃ d ≤ 1, (a - d) ∉ BAD11 := (checkBadProps_sound ok_props_bad11).2
lemma bad_le_bad13_e1 : ∀ b ∈ BAD13_E1, b ≤ 49 := (checkBadProps_sound ok_props_bad13_e1).1
lemma bad_run_bad13_e1 : ∀ a, 3 ≤ a → ∃ d ≤ 3, (a - d) ∉ BAD13_E1 := (checkBadProps_sound ok_props_bad13_e1).2
lemma bad_le_bad13_e1_no30 : ∀ b ∈ BAD13_E1_NO30, b ≤ 27 := (checkBadProps_sound ok_props_bad13_e1_no30).1
lemma bad_run_bad13_e1_no30 : ∀ a, 3 ≤ a → ∃ d ≤ 3, (a - d) ∉ BAD13_E1_NO30 := (checkBadProps_sound ok_props_bad13_e1_no30).2
lemma bad_le_bad13_e2 : ∀ b ∈ BAD13_E2, b ≤ 50 := (checkBadProps_sound ok_props_bad13_e2).1
lemma bad_run_bad13_e2 : ∀ a, 3 ≤ a → ∃ d ≤ 3, (a - d) ∉ BAD13_E2 := (checkBadProps_sound ok_props_bad13_e2).2
lemma bad_le_bad17_e2 : ∀ b ∈ BAD17_E2, b ≤ 55 := (checkBadProps_sound ok_props_bad17_e2).1
lemma bad_run_bad17_e2 : ∀ a, 5 ≤ a → ∃ d ≤ 5, (a - d) ∉ BAD17_E2 := (checkBadProps_sound ok_props_bad17_e2).2
lemma bad_le_bad17_fix : ∀ b ∈ BAD17_FIX, b ≤ 53 := (checkBadProps_sound ok_props_bad17_fix).1
lemma bad_run_bad17_fix : ∀ a, 5 ≤ a → ∃ d ≤ 5, (a - d) ∉ BAD17_FIX := (checkBadProps_sound ok_props_bad17_fix).2

lemma ok_cov_15_11_13 : checkCovBad BAD11 25 2145 70 [1, 3, 5, 11, 13, 15, 33] [39, 55, 65, 143, 165, 195, 429, 715] = true := by decide +kernel
lemma cov_15_11_13 : CovBad BAD11 2145 1876 := covBad_of_check ok_cov_15_11_13
lemma ok_cov_15_11_17 : checkCovBad BAD11 25 2805 122 [1, 3, 5, 11, 15, 17, 33, 51] [55, 85, 165, 187, 255, 561, 935] = true := by decide +kernel
lemma cov_15_11_17 : CovBad BAD11 2805 2365 := covBad_of_check ok_cov_15_11_17
lemma ok_cov_15_11_19 : checkCovBad BAD11 25 3135 128 [1, 3, 5, 11, 15, 19, 33, 55] [57, 95, 165, 209, 285, 627, 1045] = true := by decide +kernel
lemma cov_15_11_19 : CovBad BAD11 3135 2611 := covBad_of_check ok_cov_15_11_19
lemma ok_cov_15_11_23 : checkCovBad BAD11 25 3795 120 [1, 3, 5, 11, 15, 23, 33, 55] [69, 115, 165, 253, 345, 759, 1265] = true := by decide +kernel
lemma cov_15_11_23 : CovBad BAD11 3795 3091 := covBad_of_check ok_cov_15_11_23
lemma ok_cov_15_13_17 : checkCovBad BAD13_E1_NO30 27 3315 116 [1, 3, 5, 13, 15, 17, 39, 51] [65, 85, 195, 221, 255, 663, 1105] = true := by decide +kernel +kernel
lemma cov_15_13_17 : CovBad BAD13_E1_NO30 3315 2705 := covBad_of_check ok_cov_15_13_17
lemma ok_cov_15_13_19_23 : checkCovBad BAD13_E1 49 85215 190 [1, 3, 5, 13, 15, 19, 23, 39, 57, 65] [69, 95, 115, 195, 247, 285, 299, 345, 437, 741, 897, 1235, 1311, 1495, 2185, 3705, 4485, 5681, 6555, 17043, 28405] = true := by decide +kernel +kernel
lemma cov_15_13_19_23 : CovBad BAD13_E1 85215 76015 := covBad_of_check ok_cov_15_13_19_23
lemma ok_cov_15_13_19_29 : checkCovBad BAD13_E1 49 107445 154 [1, 3, 5, 13, 15, 19, 29, 39, 57] [65, 87, 95, 145, 195, 247, 285, 377, 435, 551, 741, 1131, 1235, 1653, 1885, 2755, 3705, 5655, 7163, 8265, 21489, 35815] = true := by decide +kernel +kernel
lemma cov_15_13_19_29 : CovBad BAD13_E1 107445 94128 := covBad_of_check ok_cov_15_13_19_29
lemma ok_cov_15_17_19_23 : checkCovBad BAD17_FIX 53 111435 137 [1, 3, 5, 15, 17, 19, 23, 51, 57] [69, 85, 95, 115, 255, 285, 323, 345, 391, 437, 969, 1173, 1311, 1615, 1955, 2185, 4845, 5865, 6555, 7429, 22287, 37145] = true := by decide +kernel +kernel
lemma cov_15_17_19_23 : CovBad BAD17_FIX 111435 95871 := covBad_of_check ok_cov_15_17_19_23
lemma ok_cov_75_11_13 : checkCovBad BAD11 25 10725 62 [1, 3, 5, 11, 13, 15, 25] [33, 39, 55, 65, 75, 143, 165, 195, 275, 325, 429, 715, 825, 975, 2145, 3575] = true := by decide +kernel
lemma cov_75_11_13 : CovBad BAD11 10725 10096 := covBad_of_check ok_cov_75_11_13
lemma ok_cov_75_11_17 : checkCovBad BAD11 25 14025 63 [1, 3, 5, 11, 15, 17, 25] [33, 51, 55, 75, 85, 165, 187, 255, 275, 425, 561, 825, 935, 1275, 2805, 4675] = true := by decide +kernel
lemma cov_75_11_17 : CovBad BAD11 14025 12745 := covBad_of_check ok_cov_75_11_17
lemma ok_cov_75_11_19 : checkCovBad BAD11 25 15675 65 [1, 3, 5, 11, 15, 19, 25] [33, 55, 57, 75, 95, 165, 209, 275, 285, 475, 627, 825, 1045, 1425, 3135, 5225] = true := by decide +kernel
lemma cov_75_11_19 : CovBad BAD11 15675 14071 := covBad_of_check ok_cov_75_11_19
lemma ok_cov_75_11_23 : checkCovBad BAD11 25 18975 60 [1, 3, 5, 11, 15, 23, 25] [33, 55, 69, 75, 115, 165, 253, 275, 345, 575, 759, 825, 1265, 1725, 3795, 6325] = true := by decide +kernel
lemma cov_75_11_23 : CovBad BAD11 18975 16714 := covBad_of_check ok_cov_75_11_23
lemma ok_cov_75_11_29 : checkCovBad BAD11 25 23925 66 [1, 3, 5, 11, 15, 25, 29] [33, 55, 75, 87, 145, 165, 275, 319, 435, 725, 825, 957, 1595, 2175, 4785, 7975] = true := by decide +kernel
lemma cov_75_11_29 : CovBad BAD11 23925 20692 := covBad_of_check ok_cov_75_11_29
lemma ok_cov_75_11_31 : checkCovBad BAD11 25 25575 101 [1, 3, 5, 11, 15, 25, 31, 33] [55, 75, 93, 155, 165, 275, 341, 465, 775, 825, 1023, 1705, 2325, 5115, 8525] = true := by decide +kernel
lemma cov_75_11_31 : CovBad BAD11 25575 22018 := covBad_of_check ok_cov_75_11_31
lemma ok_cov_75_11_37 : checkCovBad BAD11 25 30525 70 [1, 3, 5, 11, 15, 25, 33] [37, 55, 75, 111, 165, 185, 275, 407, 555, 825, 925, 1221, 2035, 2775, 6105, 10175] = true := by decide +kernel
lemma cov_75_11_37 : CovBad BAD11 30525 25996 := covBad_of_check ok_cov_75_11_37
lemma ok_cov_75_11_41 : checkCovBad BAD11 25 33825 70 [1, 3, 5, 11, 15, 25, 33] [41, 55, 75, 123, 165, 205, 275, 451, 615, 825, 1025, 1353, 2255, 3075, 6765, 11275] = true := by decide +kernel
lemma cov_75_11_41 : CovBad BAD11 33825 28648 := covBad_of_check ok_cov_75_11_41
lemma ok_cov_75_13_17 : checkCovBad BAD13_E2 50 16575 141 [1, 3, 5, 13, 15, 17, 25, 39, 51] [65, 75, 85, 195, 221, 255, 325, 425, 663, 975, 1105, 1275, 3315, 5525] = true := by decide +kernel +kernel
lemma cov_75_13_17 : CovBad BAD13_E2 16575 14645 := covBad_of_check ok_cov_75_13_17
lemma ok_cov_75_13_19 : checkCovBad BAD13_E2 50 18525 107 [1, 3, 5, 13, 15, 19, 25, 39] [57, 65, 75, 95, 195, 247, 285, 325, 475, 741, 975, 1235, 1425, 3705, 6175] = true := by decide +kernel
lemma cov_75_13_19 : CovBad BAD13_E2 18525 16182 := covBad_of_check ok_cov_75_13_19
lemma ok_cov_75_13_23 : checkCovBad BAD13_E2 50 22425 138 [1, 3, 5, 13, 15, 23, 25, 39, 65] [69, 75, 115, 195, 299, 325, 345, 575, 897, 975, 1495, 1725, 4485, 7475] = true := by decide +kernel +kernel
lemma cov_75_13_23 : CovBad BAD13_E2 22425 19188 := covBad_of_check ok_cov_75_13_23
lemma ok_cov_75_13_29 : checkCovBad BAD13_E2 50 28275 167 [1, 3, 5, 13, 15, 25, 29, 39, 65] [75, 87, 145, 195, 325, 377, 435, 725, 975, 1131, 1885, 2175, 5655, 9425] = true := by decide +kernel +kernel
lemma cov_75_13_29 : CovBad BAD13_E2 28275 23777 := covBad_of_check ok_cov_75_13_29
lemma ok_cov_75_13_31 : checkCovBad BAD13_E2 50 30225 169 [1, 3, 5, 13, 15, 25, 31, 39, 65] [75, 93, 155, 195, 325, 403, 465, 775, 975, 1209, 2015, 2325, 6045, 10075] = true := by decide +kernel +kernel
lemma cov_75_13_31 : CovBad BAD13_E2 30225 25299 := covBad_of_check ok_cov_75_13_31
lemma ok_cov_75_17_19 : checkCovBad BAD17_E2 55 24225 121 [1, 3, 5, 15, 17, 19, 25, 51] [57, 75, 85, 95, 255, 285, 323, 425, 475, 969, 1275, 1425, 1615, 4845, 8075] = true := by decide +kernel
lemma cov_75_17_19 : CovBad BAD17_E2 24225 20400 := covBad_of_check ok_cov_75_17_19
lemma ok_cov_75_17_23 : checkCovBad BAD17_E2 55 29325 125 [1, 3, 5, 15, 17, 23, 25, 51] [69, 75, 85, 115, 255, 345, 391, 425, 575, 1173, 1275, 1725, 1955, 5865, 9775] = true := by decide +kernel
lemma cov_75_17_23 : CovBad BAD17_E2 29325 24228 := covBad_of_check ok_cov_75_17_23
lemma ok_cov_75_19_23 : checkCovBad BAD17_E2 55 32775 161 [1, 3, 5, 15, 19, 23, 25, 57, 69] [75, 95, 115, 285, 345, 437, 475, 575, 1311, 1425, 1725, 2185, 6555, 10925] = true := by decide +kernel +kernel
lemma cov_75_19_23 : CovBad BAD17_E2 32775 26689 := covBad_of_check ok_cov_75_19_23

lemma ok_mod_15_11_13_11 : checkModCover 2145 11 21 [1, 3, 5, 13] = true := by decide +kernel
lemma ok_mod_15_11_13_13 : checkModCover 2145 13 23 [1, 3, 5, 11, 15] = true := by decide +kernel
lemma ok_mod_15_11_17_11 : checkModCover 2805 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_15_11_17_17 : checkModCover 2805 17 30 [1, 3, 5, 11, 15] = true := by decide +kernel
lemma ok_mod_15_11_19_11 : checkModCover 3135 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_15_11_19_19 : checkModCover 3135 19 32 [1, 3, 5, 11, 15] = true := by decide +kernel
lemma ok_mod_15_11_23_11 : checkModCover 3795 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_15_11_23_23 : checkModCover 3795 23 48 [1, 3, 5, 11, 15, 33] = true := by decide +kernel
lemma ok_mod_15_13_17_13 : checkModCover 3315 13 25 [1, 3, 5, 15, 17] = true := by decide +kernel
lemma ok_mod_15_13_17_17 : checkModCover 3315 17 44 [1, 3, 5, 13, 15, 39] = true := by decide +kernel
lemma ok_mod_15_13_19_23_13 : checkModCover 85215 13 25 [1, 3, 5, 15, 19] = true := by decide +kernel
lemma ok_mod_15_13_19_23_19 : checkModCover 85215 19 68 [1, 3, 5, 13, 15, 23, 39] = true := by decide +kernel
lemma ok_mod_15_13_19_23_23 : checkModCover 85215 23 53 [1, 3, 5, 13, 15, 19] = true := by decide +kernel
lemma ok_mod_15_13_19_29_13 : checkModCover 107445 13 25 [1, 3, 5, 15, 19] = true := by decide +kernel
lemma ok_mod_15_13_19_29_19 : checkModCover 107445 19 45 [1, 3, 5, 13, 15, 29] = true := by decide +kernel
lemma ok_mod_15_13_19_29_29 : checkModCover 107445 29 55 [1, 3, 5, 13, 15, 19] = true := by decide +kernel
lemma ok_mod_15_17_19_23_17 : checkModCover 111435 17 47 [1, 3, 5, 15, 19, 23] = true := by decide +kernel
lemma ok_mod_15_17_19_23_19 : checkModCover 111435 19 49 [1, 3, 5, 15, 17, 23] = true := by decide +kernel
lemma ok_mod_15_17_19_23_23 : checkModCover 111435 23 76 [1, 3, 5, 15, 17, 19, 51] = true := by decide +kernel
lemma ok_mod_75_11_13_5 : checkModCover 10725 5 12 [1, 3, 11] = true := by decide +kernel
lemma ok_mod_75_11_13_11 : checkModCover 10725 11 21 [1, 3, 5, 13] = true := by decide +kernel
lemma ok_mod_75_11_13_13 : checkModCover 10725 13 23 [1, 3, 5, 11, 15] = true := by decide +kernel
lemma ok_mod_75_11_17_5 : checkModCover 14025 5 12 [1, 3, 11] = true := by decide +kernel
lemma ok_mod_75_11_17_11 : checkModCover 14025 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_75_11_17_17 : checkModCover 14025 17 30 [1, 3, 5, 11, 15] = true := by decide +kernel
lemma ok_mod_75_11_19_5 : checkModCover 15675 5 12 [1, 3, 11] = true := by decide +kernel
lemma ok_mod_75_11_19_11 : checkModCover 15675 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_75_11_19_19 : checkModCover 15675 19 32 [1, 3, 5, 11, 15] = true := by decide +kernel
lemma ok_mod_75_11_23_5 : checkModCover 18975 5 12 [1, 3, 11] = true := by decide +kernel
lemma ok_mod_75_11_23_11 : checkModCover 18975 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_75_11_23_23 : checkModCover 18975 23 45 [1, 3, 5, 11, 15, 25] = true := by decide +kernel
lemma ok_mod_75_11_29_5 : checkModCover 23925 5 12 [1, 3, 11] = true := by decide +kernel
lemma ok_mod_75_11_29_11 : checkModCover 23925 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_75_11_29_29 : checkModCover 23925 29 51 [1, 3, 5, 11, 15, 25] = true := by decide +kernel
lemma ok_mod_75_11_31_5 : checkModCover 25575 5 12 [1, 3, 11] = true := by decide +kernel
lemma ok_mod_75_11_31_11 : checkModCover 25575 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_75_11_31_31 : checkModCover 25575 31 53 [1, 3, 5, 11, 15, 25, 33] = true := by decide +kernel
lemma ok_mod_75_11_37_5 : checkModCover 30525 5 12 [1, 3, 11] = true := by decide +kernel
lemma ok_mod_75_11_37_11 : checkModCover 30525 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_75_11_37_37 : checkModCover 30525 37 59 [1, 3, 5, 11, 15, 25, 33] = true := by decide +kernel
lemma ok_mod_75_11_41_5 : checkModCover 33825 5 12 [1, 3, 11] = true := by decide +kernel
lemma ok_mod_75_11_41_11 : checkModCover 33825 11 24 [1, 3, 5, 15] = true := by decide +kernel
lemma ok_mod_75_11_41_41 : checkModCover 33825 41 63 [1, 3, 5, 11, 15, 25, 33] = true := by decide +kernel
lemma ok_mod_75_13_17_5 : checkModCover 16575 5 17 [1, 3, 13] = true := by decide +kernel
lemma ok_mod_75_13_17_13 : checkModCover 16575 13 25 [1, 3, 5, 15, 17] = true := by decide +kernel
lemma ok_mod_75_13_17_17 : checkModCover 16575 17 44 [1, 3, 5, 13, 15, 25] = true := by decide +kernel
lemma ok_mod_75_13_19_5 : checkModCover 18525 5 17 [1, 3, 13] = true := by decide +kernel
lemma ok_mod_75_13_19_13 : checkModCover 18525 13 25 [1, 3, 5, 15, 19] = true := by decide +kernel
lemma ok_mod_75_13_19_19 : checkModCover 18525 19 31 [1, 3, 5, 13, 15, 25] = true := by decide +kernel
lemma ok_mod_75_13_23_5 : checkModCover 22425 5 17 [1, 3, 13] = true := by decide +kernel
lemma ok_mod_75_13_23_13 : checkModCover 22425 13 38 [1, 3, 5, 15, 23] = true := by decide +kernel
lemma ok_mod_75_13_23_23 : checkModCover 22425 23 58 [1, 3, 5, 13, 15, 25] = true := by decide +kernel
lemma ok_mod_75_13_29_5 : checkModCover 28275 5 17 [1, 3, 13] = true := by decide +kernel
lemma ok_mod_75_13_29_13 : checkModCover 28275 13 25 [1, 3, 5, 15, 25] = true := by decide +kernel
lemma ok_mod_75_13_29_29 : checkModCover 28275 29 56 [1, 3, 5, 13, 15, 25] = true := by decide +kernel
lemma ok_mod_75_13_31_5 : checkModCover 30225 5 17 [1, 3, 13] = true := by decide +kernel
lemma ok_mod_75_13_31_13 : checkModCover 30225 13 25 [1, 3, 5, 15, 25] = true := by decide +kernel
lemma ok_mod_75_13_31_31 : checkModCover 30225 31 58 [1, 3, 5, 13, 15, 25] = true := by decide +kernel
lemma ok_mod_75_17_19_5 : checkModCover 24225 5 17 [1, 3, 17] = true := by decide +kernel
lemma ok_mod_75_17_19_17 : checkModCover 24225 17 31 [1, 3, 5, 15, 19, 25] = true := by decide +kernel
lemma ok_mod_75_17_19_19 : checkModCover 24225 19 33 [1, 3, 5, 15, 17, 25] = true := by decide +kernel
lemma ok_mod_75_17_23_5 : checkModCover 29325 5 17 [1, 3, 17] = true := by decide +kernel
lemma ok_mod_75_17_23_17 : checkModCover 29325 17 47 [1, 3, 5, 15, 23] = true := by decide +kernel
lemma ok_mod_75_17_23_23 : checkModCover 29325 23 37 [1, 3, 5, 15, 17, 25] = true := by decide +kernel
lemma ok_mod_75_19_23_5 : checkModCover 32775 5 22 [1, 3, 19] = true := by decide +kernel
lemma ok_mod_75_19_23_19 : checkModCover 32775 19 74 [1, 3, 5, 15, 23, 25, 69] = true := by decide +kernel
lemma ok_mod_75_19_23_23 : checkModCover 32775 23 59 [1, 3, 5, 15, 19, 25] = true := by decide +kernel

/- ### Base-lifting dispatchers for `w4` and `w5` -/

lemma covBad_base_e1_p11 {p4 e3 e4 : ℕ} (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp4 : p4 = 13 ∨ p4 = 17 ∨ p4 = 19 ∨ p4 = 23) :
    ∃ U4, CovBad BAD11 (3 * 5 ^ 1 * 11 ^ e3 * p4 ^ e4) U4 ∧
      81 * (3 * 5 ^ 1 * 11 ^ e3 * p4 ^ e4) ≤ 100 * U4 := by
  rcases hp4 with rfl | rfl | rfl | rfl
  · have h0 : CovBad BAD11 2145 1876 := cov_15_11_13
    have h1 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11) (by decide : 0 < 2145) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_15_11_13_11) (by decide) (e3 - 1)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_15_11_13_13) (11 ^ (e3 - 1)))
      (by
        have hmb : 13 * (25 + 1) + 23 ≤ 1876 + 1 := by decide
        have hle : 1876 ≤ 11 ^ (e3 - 1) * 1876 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 2145 * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) = 3 * 5 ^ 1 * 11 ^ e3 * 13 ^ e4 := by
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 13 * 13 ^ (e4 - 1) = 13 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 2145 * 11 ^ (e3 - 1) * 13 ^ (e4 - 1)
          = 3 * 5 ^ 1 * (11 * 11 ^ (e3 - 1)) * (13 * 13 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ 1 * 11 ^ e3 * 13 ^ e4 := by rw [hp3, hp4]
    rw [hm_eq] at h2
    refine ⟨13 ^ (e4 - 1) * (11 ^ (e3 - 1) * 1876), h2, ?_⟩
    have hrat : 81 * 2145 ≤ 100 * 1876 := by decide
    have hmul := Nat.mul_le_mul_left (13 ^ (e4 - 1) * 11 ^ (e3 - 1)) hrat
    have hlhs : 13 ^ (e4 - 1) * 11 ^ (e3 - 1) * (81 * 2145) = 81 * (3 * 5 ^ 1 * 11 ^ e3 * 13 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 13 ^ (e4 - 1) * 11 ^ (e3 - 1) * (100 * 1876) = 100 * (13 ^ (e4 - 1) * (11 ^ (e3 - 1) * 1876)) := by ring
    omega
  · have h0 : CovBad BAD11 2805 2365 := cov_15_11_17
    have h1 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11) (by decide : 0 < 2805) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_15_11_17_11) (by decide) (e3 - 1)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 17)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_15_11_17_17) (11 ^ (e3 - 1)))
      (by
        have hmb : 17 * (25 + 1) + 30 ≤ 2365 + 1 := by decide
        have hle : 2365 ≤ 11 ^ (e3 - 1) * 2365 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 2805 * 11 ^ (e3 - 1) * 17 ^ (e4 - 1) = 3 * 5 ^ 1 * 11 ^ e3 * 17 ^ e4 := by
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 17 * 17 ^ (e4 - 1) = 17 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 2805 * 11 ^ (e3 - 1) * 17 ^ (e4 - 1)
          = 3 * 5 ^ 1 * (11 * 11 ^ (e3 - 1)) * (17 * 17 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ 1 * 11 ^ e3 * 17 ^ e4 := by rw [hp3, hp4]
    rw [hm_eq] at h2
    refine ⟨17 ^ (e4 - 1) * (11 ^ (e3 - 1) * 2365), h2, ?_⟩
    have hrat : 81 * 2805 ≤ 100 * 2365 := by decide
    have hmul := Nat.mul_le_mul_left (17 ^ (e4 - 1) * 11 ^ (e3 - 1)) hrat
    have hlhs : 17 ^ (e4 - 1) * 11 ^ (e3 - 1) * (81 * 2805) = 81 * (3 * 5 ^ 1 * 11 ^ e3 * 17 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 17 ^ (e4 - 1) * 11 ^ (e3 - 1) * (100 * 2365) = 100 * (17 ^ (e4 - 1) * (11 ^ (e3 - 1) * 2365)) := by ring
    omega
  · have h0 : CovBad BAD11 3135 2611 := cov_15_11_19
    have h1 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11) (by decide : 0 < 3135) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_15_11_19_11) (by decide) (e3 - 1)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 19)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_15_11_19_19) (11 ^ (e3 - 1)))
      (by
        have hmb : 19 * (25 + 1) + 32 ≤ 2611 + 1 := by decide
        have hle : 2611 ≤ 11 ^ (e3 - 1) * 2611 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 3135 * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) = 3 * 5 ^ 1 * 11 ^ e3 * 19 ^ e4 := by
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 3135 * 11 ^ (e3 - 1) * 19 ^ (e4 - 1)
          = 3 * 5 ^ 1 * (11 * 11 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ 1 * 11 ^ e3 * 19 ^ e4 := by rw [hp3, hp4]
    rw [hm_eq] at h2
    refine ⟨19 ^ (e4 - 1) * (11 ^ (e3 - 1) * 2611), h2, ?_⟩
    have hrat : 81 * 3135 ≤ 100 * 2611 := by decide
    have hmul := Nat.mul_le_mul_left (19 ^ (e4 - 1) * 11 ^ (e3 - 1)) hrat
    have hlhs : 19 ^ (e4 - 1) * 11 ^ (e3 - 1) * (81 * 3135) = 81 * (3 * 5 ^ 1 * 11 ^ e3 * 19 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 19 ^ (e4 - 1) * 11 ^ (e3 - 1) * (100 * 2611) = 100 * (19 ^ (e4 - 1) * (11 ^ (e3 - 1) * 2611)) := by ring
    omega
  · have h0 : CovBad BAD11 3795 3091 := cov_15_11_23
    have h1 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11) (by decide : 0 < 3795) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_15_11_23_11) (by decide) (e3 - 1)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 23)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_15_11_23_23) (11 ^ (e3 - 1)))
      (by
        have hmb : 23 * (25 + 1) + 48 ≤ 3091 + 1 := by decide
        have hle : 3091 ≤ 11 ^ (e3 - 1) * 3091 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 3795 * 11 ^ (e3 - 1) * 23 ^ (e4 - 1) = 3 * 5 ^ 1 * 11 ^ e3 * 23 ^ e4 := by
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 23 * 23 ^ (e4 - 1) = 23 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 3795 * 11 ^ (e3 - 1) * 23 ^ (e4 - 1)
          = 3 * 5 ^ 1 * (11 * 11 ^ (e3 - 1)) * (23 * 23 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ 1 * 11 ^ e3 * 23 ^ e4 := by rw [hp3, hp4]
    rw [hm_eq] at h2
    refine ⟨23 ^ (e4 - 1) * (11 ^ (e3 - 1) * 3091), h2, ?_⟩
    have hrat : 81 * 3795 ≤ 100 * 3091 := by decide
    have hmul := Nat.mul_le_mul_left (23 ^ (e4 - 1) * 11 ^ (e3 - 1)) hrat
    have hlhs : 23 ^ (e4 - 1) * 11 ^ (e3 - 1) * (81 * 3795) = 81 * (3 * 5 ^ 1 * 11 ^ e3 * 23 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 23 ^ (e4 - 1) * 11 ^ (e3 - 1) * (100 * 3091) = 100 * (23 ^ (e4 - 1) * (11 ^ (e3 - 1) * 3091)) := by ring
    omega

lemma covBad_base_e1_13_17 {e3 e4 : ℕ} (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) :
    ∃ U4, CovBad BAD13_E1_NO30 (3 * 5 ^ 1 * 13 ^ e3 * 17 ^ e4) U4 ∧
      81 * (3 * 5 ^ 1 * 13 ^ e3 * 17 ^ e4) ≤ 100 * U4 := by
    have h0 : CovBad BAD13_E1_NO30 3315 2705 := cov_15_13_17
    have h1 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13) (by decide : 0 < 3315) h0
      (bad_le_bad13_e1_no30) (checkModCover_sound ok_mod_15_13_17_13) (by decide) (e3 - 1)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 17)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) h1
      (bad_le_bad13_e1_no30) (modCover_mul_right (checkModCover_sound ok_mod_15_13_17_17) (13 ^ (e3 - 1)))
      (by
        have hmb : 17 * (27 + 1) + 44 ≤ 2705 + 1 := by decide
        have hle : 2705 ≤ 13 ^ (e3 - 1) * 2705 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 3315 * 13 ^ (e3 - 1) * 17 ^ (e4 - 1) = 3 * 5 ^ 1 * 13 ^ e3 * 17 ^ e4 := by
      have hp3 : 13 * 13 ^ (e3 - 1) = 13 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 17 * 17 ^ (e4 - 1) = 17 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 3315 * 13 ^ (e3 - 1) * 17 ^ (e4 - 1)
          = 3 * 5 ^ 1 * (13 * 13 ^ (e3 - 1)) * (17 * 17 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ 1 * 13 ^ e3 * 17 ^ e4 := by rw [hp3, hp4]
    rw [hm_eq] at h2
    refine ⟨17 ^ (e4 - 1) * (13 ^ (e3 - 1) * 2705), h2, ?_⟩
    have hrat : 81 * 3315 ≤ 100 * 2705 := by decide
    have hmul := Nat.mul_le_mul_left (17 ^ (e4 - 1) * 13 ^ (e3 - 1)) hrat
    have hlhs : 17 ^ (e4 - 1) * 13 ^ (e3 - 1) * (81 * 3315) = 81 * (3 * 5 ^ 1 * 13 ^ e3 * 17 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 17 ^ (e4 - 1) * 13 ^ (e3 - 1) * (100 * 2705) = 100 * (17 ^ (e4 - 1) * (13 ^ (e3 - 1) * 2705)) := by ring
    omega

lemma covBad_base_e1_13_19_23 {e3 e4 e5' : ℕ} (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') :
    ∃ U5, CovBad BAD13_E1 (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5') U5 ∧
      81 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5') ≤ 100 * U5 ∧ 76015 ≤ U5 := by
    have h0 : CovBad BAD13_E1 85215 76015 := cov_15_13_19_23
    have h1 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13) (by decide : 0 < 85215) h0
      (bad_le_bad13_e1) (checkModCover_sound ok_mod_15_13_19_23_13) (by decide) (e3 - 1)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 19)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) h1
      (bad_le_bad13_e1) (modCover_mul_right (checkModCover_sound ok_mod_15_13_19_23_19) (13 ^ (e3 - 1)))
      (by
        have hmb : 19 * (49 + 1) + 68 ≤ 76015 + 1 := by decide
        have hle : 76015 ≤ 13 ^ (e3 - 1) * 76015 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 23)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) (pow_pos (by decide) (e4 - 1))) h2
      (bad_le_bad13_e1) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_15_13_19_23_23) (13 ^ (e3 - 1))) (19 ^ (e4 - 1)))
      (by
        have hmb : 23 * (49 + 1) + 53 ≤ 76015 + 1 := by decide
        have hle1 : 76015 ≤ 13 ^ (e3 - 1) * 76015 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 13 ^ (e3 - 1) * 76015 ≤ 19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 76015) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e5' - 1)
    have hm_eq : 85215 * 13 ^ (e3 - 1) * 19 ^ (e4 - 1) * 23 ^ (e5' - 1) = 3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' := by
      have hp3 : 13 * 13 ^ (e3 - 1) = 13 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      have hp5 : 23 * 23 ^ (e5' - 1) = 23 ^ e5' := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he5']
      calc 85215 * 13 ^ (e3 - 1) * 19 ^ (e4 - 1) * 23 ^ (e5' - 1)
          = 3 * 5 ^ 1 * (13 * 13 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1)) * (23 * 23 ^ (e5' - 1)) := by ring
        _ = 3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' := by rw [hp3, hp4, hp5]
    rw [hm_eq] at h3
    refine ⟨23 ^ (e5' - 1) * (19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 76015)), h3, ?_, ?_⟩
    · have hrat : 81 * 85215 ≤ 100 * 76015 := by decide
      have hmul := Nat.mul_le_mul_left (23 ^ (e5' - 1) * 19 ^ (e4 - 1) * 13 ^ (e3 - 1)) hrat
      have hlhs : 23 ^ (e5' - 1) * 19 ^ (e4 - 1) * 13 ^ (e3 - 1) * (81 * 85215) = 81 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5') := by
        rw [← hm_eq]; ring
      have hrhs : 23 ^ (e5' - 1) * 19 ^ (e4 - 1) * 13 ^ (e3 - 1) * (100 * 76015) = 100 * (23 ^ (e5' - 1) * (19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 76015))) := by ring
      omega
    · have hle1 : 76015 ≤ 13 ^ (e3 - 1) * 76015 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      have hle2 : 13 ^ (e3 - 1) * 76015 ≤ 19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 76015) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      have hle3 : 19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 76015) ≤ 23 ^ (e5' - 1) * (19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 76015)) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      omega

lemma covBad_base_e1_13_19_29 {e3 e4 e5' : ℕ} (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') :
    ∃ U5, CovBad BAD13_E1 (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 29 ^ e5') U5 ∧
      81 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 29 ^ e5') ≤ 100 * U5 ∧ 94128 ≤ U5 := by
    have h0 : CovBad BAD13_E1 107445 94128 := cov_15_13_19_29
    have h1 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13) (by decide : 0 < 107445) h0
      (bad_le_bad13_e1) (checkModCover_sound ok_mod_15_13_19_29_13) (by decide) (e3 - 1)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 19)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) h1
      (bad_le_bad13_e1) (modCover_mul_right (checkModCover_sound ok_mod_15_13_19_29_19) (13 ^ (e3 - 1)))
      (by
        have hmb : 19 * (49 + 1) + 45 ≤ 94128 + 1 := by decide
        have hle : 94128 ≤ 13 ^ (e3 - 1) * 94128 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 29)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) (pow_pos (by decide) (e4 - 1))) h2
      (bad_le_bad13_e1) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_15_13_19_29_29) (13 ^ (e3 - 1))) (19 ^ (e4 - 1)))
      (by
        have hmb : 29 * (49 + 1) + 55 ≤ 94128 + 1 := by decide
        have hle1 : 94128 ≤ 13 ^ (e3 - 1) * 94128 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 13 ^ (e3 - 1) * 94128 ≤ 19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 94128) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e5' - 1)
    have hm_eq : 107445 * 13 ^ (e3 - 1) * 19 ^ (e4 - 1) * 29 ^ (e5' - 1) = 3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 29 ^ e5' := by
      have hp3 : 13 * 13 ^ (e3 - 1) = 13 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      have hp5 : 29 * 29 ^ (e5' - 1) = 29 ^ e5' := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he5']
      calc 107445 * 13 ^ (e3 - 1) * 19 ^ (e4 - 1) * 29 ^ (e5' - 1)
          = 3 * 5 ^ 1 * (13 * 13 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1)) * (29 * 29 ^ (e5' - 1)) := by ring
        _ = 3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 29 ^ e5' := by rw [hp3, hp4, hp5]
    rw [hm_eq] at h3
    refine ⟨29 ^ (e5' - 1) * (19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 94128)), h3, ?_, ?_⟩
    · have hrat : 81 * 107445 ≤ 100 * 94128 := by decide
      have hmul := Nat.mul_le_mul_left (29 ^ (e5' - 1) * 19 ^ (e4 - 1) * 13 ^ (e3 - 1)) hrat
      have hlhs : 29 ^ (e5' - 1) * 19 ^ (e4 - 1) * 13 ^ (e3 - 1) * (81 * 107445) = 81 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 29 ^ e5') := by
        rw [← hm_eq]; ring
      have hrhs : 29 ^ (e5' - 1) * 19 ^ (e4 - 1) * 13 ^ (e3 - 1) * (100 * 94128) = 100 * (29 ^ (e5' - 1) * (19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 94128))) := by ring
      omega
    · have hle1 : 94128 ≤ 13 ^ (e3 - 1) * 94128 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      have hle2 : 13 ^ (e3 - 1) * 94128 ≤ 19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 94128) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      have hle3 : 19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 94128) ≤ 29 ^ (e5' - 1) * (19 ^ (e4 - 1) * (13 ^ (e3 - 1) * 94128)) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      omega

lemma covBad_base_e1_17_19_23 {e3 e4 e5' : ℕ} (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') :
    ∃ U5, CovBad BAD17_FIX (3 * 5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5') U5 ∧
      81 * (3 * 5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5') ≤ 100 * U5 ∧ 95871 ≤ U5 := by
    have h0 : CovBad BAD17_FIX 111435 95871 := cov_15_17_19_23
    have h1 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 17) (by decide : 0 < 111435) h0
      (bad_le_bad17_fix) (checkModCover_sound ok_mod_15_17_19_23_17) (by decide) (e3 - 1)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 19)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) h1
      (bad_le_bad17_fix) (modCover_mul_right (checkModCover_sound ok_mod_15_17_19_23_19) (17 ^ (e3 - 1)))
      (by
        have hmb : 19 * (53 + 1) + 49 ≤ 95871 + 1 := by decide
        have hle : 95871 ≤ 17 ^ (e3 - 1) * 95871 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 23)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e3 - 1))) (pow_pos (by decide) (e4 - 1))) h2
      (bad_le_bad17_fix) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_15_17_19_23_23) (17 ^ (e3 - 1))) (19 ^ (e4 - 1)))
      (by
        have hmb : 23 * (53 + 1) + 76 ≤ 95871 + 1 := by decide
        have hle1 : 95871 ≤ 17 ^ (e3 - 1) * 95871 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 17 ^ (e3 - 1) * 95871 ≤ 19 ^ (e4 - 1) * (17 ^ (e3 - 1) * 95871) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e5' - 1)
    have hm_eq : 111435 * 17 ^ (e3 - 1) * 19 ^ (e4 - 1) * 23 ^ (e5' - 1) = 3 * 5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5' := by
      have hp3 : 17 * 17 ^ (e3 - 1) = 17 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      have hp5 : 23 * 23 ^ (e5' - 1) = 23 ^ e5' := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he5']
      calc 111435 * 17 ^ (e3 - 1) * 19 ^ (e4 - 1) * 23 ^ (e5' - 1)
          = 3 * 5 ^ 1 * (17 * 17 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1)) * (23 * 23 ^ (e5' - 1)) := by ring
        _ = 3 * 5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5' := by rw [hp3, hp4, hp5]
    rw [hm_eq] at h3
    refine ⟨23 ^ (e5' - 1) * (19 ^ (e4 - 1) * (17 ^ (e3 - 1) * 95871)), h3, ?_, ?_⟩
    · have hrat : 81 * 111435 ≤ 100 * 95871 := by decide
      have hmul := Nat.mul_le_mul_left (23 ^ (e5' - 1) * 19 ^ (e4 - 1) * 17 ^ (e3 - 1)) hrat
      have hlhs : 23 ^ (e5' - 1) * 19 ^ (e4 - 1) * 17 ^ (e3 - 1) * (81 * 111435) = 81 * (3 * 5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5') := by
        rw [← hm_eq]; ring
      have hrhs : 23 ^ (e5' - 1) * 19 ^ (e4 - 1) * 17 ^ (e3 - 1) * (100 * 95871) = 100 * (23 ^ (e5' - 1) * (19 ^ (e4 - 1) * (17 ^ (e3 - 1) * 95871))) := by ring
      omega
    · have hle1 : 95871 ≤ 17 ^ (e3 - 1) * 95871 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      have hle2 : 17 ^ (e3 - 1) * 95871 ≤ 19 ^ (e4 - 1) * (17 ^ (e3 - 1) * 95871) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      have hle3 : 19 ^ (e4 - 1) * (17 ^ (e3 - 1) * 95871) ≤ 23 ^ (e5' - 1) * (19 ^ (e4 - 1) * (17 ^ (e3 - 1) * 95871)) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      omega

lemma covBad_base_e2_p11 {p4 e5 e3 e4 : ℕ} (he5_2 : 2 ≤ e5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp4 : p4 = 13 ∨ p4 = 17 ∨ p4 = 19 ∨ p4 = 23 ∨ p4 = 29 ∨ p4 = 31 ∨ p4 = 37 ∨ p4 = 41) :
    ∃ U4, CovBad BAD11 (3 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4) U4 ∧
      81 * (3 * 5 ^ e5 * 11 ^ e3 * p4 ^ e4) ≤ 100 * U4 := by
  rcases hp4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : CovBad BAD11 10725 10096 := cov_75_11_13
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 10725) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_75_11_13_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_75_11_13_11) (5 ^ (e5 - 2)))
      (by
        have hmb : 11 * (25 + 1) + 21 ≤ 10096 + 1 := by decide
        have hle : 10096 ≤ 5 ^ (e5 - 2) * 10096 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad11) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_11_13_13) (5 ^ (e5 - 2))) (11 ^ (e3 - 1)))
      (by
        have hmb : 13 * (25 + 1) + 23 ≤ 10096 + 1 := by decide
        have hle1 : 10096 ≤ 5 ^ (e5 - 2) * 10096 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 10096 ≤ 11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 10096) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 10725 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1) = 3 * 5 ^ e5 * 11 ^ e3 * 13 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 13 * 13 ^ (e4 - 1) = 13 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 10725 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 13 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e3 - 1)) * (13 * 13 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 11 ^ e3 * 13 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨13 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 10096)), h3, ?_⟩
    have hrat : 81 * 10725 ≤ 100 * 10096 := by decide
    have hmul := Nat.mul_le_mul_left (13 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 13 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 10725) = 81 * (3 * 5 ^ e5 * 11 ^ e3 * 13 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 13 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 10096) = 100 * (13 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 10096))) := by ring
    omega
  · have h0 : CovBad BAD11 14025 12745 := cov_75_11_17
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 14025) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_75_11_17_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_75_11_17_11) (5 ^ (e5 - 2)))
      (by
        have hmb : 11 * (25 + 1) + 24 ≤ 12745 + 1 := by decide
        have hle : 12745 ≤ 5 ^ (e5 - 2) * 12745 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 17)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad11) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_11_17_17) (5 ^ (e5 - 2))) (11 ^ (e3 - 1)))
      (by
        have hmb : 17 * (25 + 1) + 30 ≤ 12745 + 1 := by decide
        have hle1 : 12745 ≤ 5 ^ (e5 - 2) * 12745 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 12745 ≤ 11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 12745) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 14025 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 17 ^ (e4 - 1) = 3 * 5 ^ e5 * 11 ^ e3 * 17 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 17 * 17 ^ (e4 - 1) = 17 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 14025 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 17 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e3 - 1)) * (17 * 17 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 11 ^ e3 * 17 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨17 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 12745)), h3, ?_⟩
    have hrat : 81 * 14025 ≤ 100 * 12745 := by decide
    have hmul := Nat.mul_le_mul_left (17 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 17 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 14025) = 81 * (3 * 5 ^ e5 * 11 ^ e3 * 17 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 17 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 12745) = 100 * (17 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 12745))) := by ring
    omega
  · have h0 : CovBad BAD11 15675 14071 := cov_75_11_19
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 15675) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_75_11_19_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_75_11_19_11) (5 ^ (e5 - 2)))
      (by
        have hmb : 11 * (25 + 1) + 24 ≤ 14071 + 1 := by decide
        have hle : 14071 ≤ 5 ^ (e5 - 2) * 14071 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 19)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad11) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_11_19_19) (5 ^ (e5 - 2))) (11 ^ (e3 - 1)))
      (by
        have hmb : 19 * (25 + 1) + 32 ≤ 14071 + 1 := by decide
        have hle1 : 14071 ≤ 5 ^ (e5 - 2) * 14071 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 14071 ≤ 11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 14071) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 15675 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1) = 3 * 5 ^ e5 * 11 ^ e3 * 19 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 15675 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 19 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 11 ^ e3 * 19 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨19 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 14071)), h3, ?_⟩
    have hrat : 81 * 15675 ≤ 100 * 14071 := by decide
    have hmul := Nat.mul_le_mul_left (19 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 19 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 15675) = 81 * (3 * 5 ^ e5 * 11 ^ e3 * 19 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 19 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 14071) = 100 * (19 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 14071))) := by ring
    omega
  · have h0 : CovBad BAD11 18975 16714 := cov_75_11_23
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 18975) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_75_11_23_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_75_11_23_11) (5 ^ (e5 - 2)))
      (by
        have hmb : 11 * (25 + 1) + 24 ≤ 16714 + 1 := by decide
        have hle : 16714 ≤ 5 ^ (e5 - 2) * 16714 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 23)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad11) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_11_23_23) (5 ^ (e5 - 2))) (11 ^ (e3 - 1)))
      (by
        have hmb : 23 * (25 + 1) + 45 ≤ 16714 + 1 := by decide
        have hle1 : 16714 ≤ 5 ^ (e5 - 2) * 16714 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 16714 ≤ 11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 16714) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 18975 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 23 ^ (e4 - 1) = 3 * 5 ^ e5 * 11 ^ e3 * 23 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 23 * 23 ^ (e4 - 1) = 23 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 18975 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 23 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e3 - 1)) * (23 * 23 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 11 ^ e3 * 23 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨23 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 16714)), h3, ?_⟩
    have hrat : 81 * 18975 ≤ 100 * 16714 := by decide
    have hmul := Nat.mul_le_mul_left (23 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 23 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 18975) = 81 * (3 * 5 ^ e5 * 11 ^ e3 * 23 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 23 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 16714) = 100 * (23 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 16714))) := by ring
    omega
  · have h0 : CovBad BAD11 23925 20692 := cov_75_11_29
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 23925) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_75_11_29_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_75_11_29_11) (5 ^ (e5 - 2)))
      (by
        have hmb : 11 * (25 + 1) + 24 ≤ 20692 + 1 := by decide
        have hle : 20692 ≤ 5 ^ (e5 - 2) * 20692 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 29)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad11) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_11_29_29) (5 ^ (e5 - 2))) (11 ^ (e3 - 1)))
      (by
        have hmb : 29 * (25 + 1) + 51 ≤ 20692 + 1 := by decide
        have hle1 : 20692 ≤ 5 ^ (e5 - 2) * 20692 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 20692 ≤ 11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 20692) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 23925 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 29 ^ (e4 - 1) = 3 * 5 ^ e5 * 11 ^ e3 * 29 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 29 * 29 ^ (e4 - 1) = 29 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 23925 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 29 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e3 - 1)) * (29 * 29 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 11 ^ e3 * 29 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨29 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 20692)), h3, ?_⟩
    have hrat : 81 * 23925 ≤ 100 * 20692 := by decide
    have hmul := Nat.mul_le_mul_left (29 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 29 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 23925) = 81 * (3 * 5 ^ e5 * 11 ^ e3 * 29 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 29 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 20692) = 100 * (29 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 20692))) := by ring
    omega
  · have h0 : CovBad BAD11 25575 22018 := cov_75_11_31
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 25575) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_75_11_31_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_75_11_31_11) (5 ^ (e5 - 2)))
      (by
        have hmb : 11 * (25 + 1) + 24 ≤ 22018 + 1 := by decide
        have hle : 22018 ≤ 5 ^ (e5 - 2) * 22018 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 31)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad11) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_11_31_31) (5 ^ (e5 - 2))) (11 ^ (e3 - 1)))
      (by
        have hmb : 31 * (25 + 1) + 53 ≤ 22018 + 1 := by decide
        have hle1 : 22018 ≤ 5 ^ (e5 - 2) * 22018 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 22018 ≤ 11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 22018) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 25575 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 31 ^ (e4 - 1) = 3 * 5 ^ e5 * 11 ^ e3 * 31 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 31 * 31 ^ (e4 - 1) = 31 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 25575 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 31 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e3 - 1)) * (31 * 31 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 11 ^ e3 * 31 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨31 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 22018)), h3, ?_⟩
    have hrat : 81 * 25575 ≤ 100 * 22018 := by decide
    have hmul := Nat.mul_le_mul_left (31 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 31 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 25575) = 81 * (3 * 5 ^ e5 * 11 ^ e3 * 31 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 31 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 22018) = 100 * (31 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 22018))) := by ring
    omega
  · have h0 : CovBad BAD11 30525 25996 := cov_75_11_37
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 30525) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_75_11_37_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_75_11_37_11) (5 ^ (e5 - 2)))
      (by
        have hmb : 11 * (25 + 1) + 24 ≤ 25996 + 1 := by decide
        have hle : 25996 ≤ 5 ^ (e5 - 2) * 25996 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 37)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad11) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_11_37_37) (5 ^ (e5 - 2))) (11 ^ (e3 - 1)))
      (by
        have hmb : 37 * (25 + 1) + 59 ≤ 25996 + 1 := by decide
        have hle1 : 25996 ≤ 5 ^ (e5 - 2) * 25996 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 25996 ≤ 11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 25996) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 30525 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 37 ^ (e4 - 1) = 3 * 5 ^ e5 * 11 ^ e3 * 37 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 37 * 37 ^ (e4 - 1) = 37 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 30525 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 37 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e3 - 1)) * (37 * 37 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 11 ^ e3 * 37 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨37 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 25996)), h3, ?_⟩
    have hrat : 81 * 30525 ≤ 100 * 25996 := by decide
    have hmul := Nat.mul_le_mul_left (37 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 37 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 30525) = 81 * (3 * 5 ^ e5 * 11 ^ e3 * 37 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 37 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 25996) = 100 * (37 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 25996))) := by ring
    omega
  · have h0 : CovBad BAD11 33825 28648 := cov_75_11_41
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 33825) h0
      (bad_le_bad11) (checkModCover_sound ok_mod_75_11_41_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 11)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad11) (modCover_mul_right (checkModCover_sound ok_mod_75_11_41_11) (5 ^ (e5 - 2)))
      (by
        have hmb : 11 * (25 + 1) + 24 ≤ 28648 + 1 := by decide
        have hle : 28648 ≤ 5 ^ (e5 - 2) * 28648 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 41)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad11) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_11_41_41) (5 ^ (e5 - 2))) (11 ^ (e3 - 1)))
      (by
        have hmb : 41 * (25 + 1) + 63 ≤ 28648 + 1 := by decide
        have hle1 : 28648 ≤ 5 ^ (e5 - 2) * 28648 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 28648 ≤ 11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 28648) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 33825 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 41 ^ (e4 - 1) = 3 * 5 ^ e5 * 11 ^ e3 * 41 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 41 * 41 ^ (e4 - 1) = 41 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 33825 * 5 ^ (e5 - 2) * 11 ^ (e3 - 1) * 41 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e3 - 1)) * (41 * 41 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 11 ^ e3 * 41 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨41 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 28648)), h3, ?_⟩
    have hrat : 81 * 33825 ≤ 100 * 28648 := by decide
    have hmul := Nat.mul_le_mul_left (41 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 41 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 33825) = 81 * (3 * 5 ^ e5 * 11 ^ e3 * 41 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 41 ^ (e4 - 1) * 11 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 28648) = 100 * (41 ^ (e4 - 1) * (11 ^ (e3 - 1) * (5 ^ (e5 - 2) * 28648))) := by ring
    omega

lemma covBad_base_e2_p13 {p4 e5 e3 e4 : ℕ} (he5_2 : 2 ≤ e5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp4 : p4 = 17 ∨ p4 = 19 ∨ p4 = 23 ∨ p4 = 29 ∨ p4 = 31) :
    ∃ U4, CovBad BAD13_E2 (3 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4) U4 ∧
      81 * (3 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4) ≤ 100 * U4 := by
  rcases hp4 with rfl | rfl | rfl | rfl | rfl
  · have h0 : CovBad BAD13_E2 16575 14645 := cov_75_13_17
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 16575) h0
      (bad_le_bad13_e2) (checkModCover_sound ok_mod_75_13_17_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad13_e2) (modCover_mul_right (checkModCover_sound ok_mod_75_13_17_13) (5 ^ (e5 - 2)))
      (by
        have hmb : 13 * (50 + 1) + 25 ≤ 14645 + 1 := by decide
        have hle : 14645 ≤ 5 ^ (e5 - 2) * 14645 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 17)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad13_e2) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_13_17_17) (5 ^ (e5 - 2))) (13 ^ (e3 - 1)))
      (by
        have hmb : 17 * (50 + 1) + 44 ≤ 14645 + 1 := by decide
        have hle1 : 14645 ≤ 5 ^ (e5 - 2) * 14645 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 14645 ≤ 13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 14645) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 16575 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1) = 3 * 5 ^ e5 * 13 ^ e3 * 17 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 13 * 13 ^ (e3 - 1) = 13 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 17 * 17 ^ (e4 - 1) = 17 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 16575 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e3 - 1)) * (17 * 17 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 13 ^ e3 * 17 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨17 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 14645)), h3, ?_⟩
    have hrat : 81 * 16575 ≤ 100 * 14645 := by decide
    have hmul := Nat.mul_le_mul_left (17 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 17 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 16575) = 81 * (3 * 5 ^ e5 * 13 ^ e3 * 17 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 17 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 14645) = 100 * (17 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 14645))) := by ring
    omega
  · have h0 : CovBad BAD13_E2 18525 16182 := cov_75_13_19
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 18525) h0
      (bad_le_bad13_e2) (checkModCover_sound ok_mod_75_13_19_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad13_e2) (modCover_mul_right (checkModCover_sound ok_mod_75_13_19_13) (5 ^ (e5 - 2)))
      (by
        have hmb : 13 * (50 + 1) + 25 ≤ 16182 + 1 := by decide
        have hle : 16182 ≤ 5 ^ (e5 - 2) * 16182 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 19)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad13_e2) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_13_19_19) (5 ^ (e5 - 2))) (13 ^ (e3 - 1)))
      (by
        have hmb : 19 * (50 + 1) + 31 ≤ 16182 + 1 := by decide
        have hle1 : 16182 ≤ 5 ^ (e5 - 2) * 16182 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 16182 ≤ 13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 16182) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 18525 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 19 ^ (e4 - 1) = 3 * 5 ^ e5 * 13 ^ e3 * 19 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 13 * 13 ^ (e3 - 1) = 13 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 18525 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 19 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 13 ^ e3 * 19 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨19 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 16182)), h3, ?_⟩
    have hrat : 81 * 18525 ≤ 100 * 16182 := by decide
    have hmul := Nat.mul_le_mul_left (19 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 19 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 18525) = 81 * (3 * 5 ^ e5 * 13 ^ e3 * 19 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 19 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 16182) = 100 * (19 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 16182))) := by ring
    omega
  · have h0 : CovBad BAD13_E2 22425 19188 := cov_75_13_23
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 22425) h0
      (bad_le_bad13_e2) (checkModCover_sound ok_mod_75_13_23_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad13_e2) (modCover_mul_right (checkModCover_sound ok_mod_75_13_23_13) (5 ^ (e5 - 2)))
      (by
        have hmb : 13 * (50 + 1) + 38 ≤ 19188 + 1 := by decide
        have hle : 19188 ≤ 5 ^ (e5 - 2) * 19188 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 23)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad13_e2) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_13_23_23) (5 ^ (e5 - 2))) (13 ^ (e3 - 1)))
      (by
        have hmb : 23 * (50 + 1) + 58 ≤ 19188 + 1 := by decide
        have hle1 : 19188 ≤ 5 ^ (e5 - 2) * 19188 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 19188 ≤ 13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 19188) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 22425 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 23 ^ (e4 - 1) = 3 * 5 ^ e5 * 13 ^ e3 * 23 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 13 * 13 ^ (e3 - 1) = 13 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 23 * 23 ^ (e4 - 1) = 23 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 22425 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 23 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e3 - 1)) * (23 * 23 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 13 ^ e3 * 23 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨23 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 19188)), h3, ?_⟩
    have hrat : 81 * 22425 ≤ 100 * 19188 := by decide
    have hmul := Nat.mul_le_mul_left (23 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 23 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 22425) = 81 * (3 * 5 ^ e5 * 13 ^ e3 * 23 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 23 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 19188) = 100 * (23 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 19188))) := by ring
    omega
  · have h0 : CovBad BAD13_E2 28275 23777 := cov_75_13_29
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 28275) h0
      (bad_le_bad13_e2) (checkModCover_sound ok_mod_75_13_29_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad13_e2) (modCover_mul_right (checkModCover_sound ok_mod_75_13_29_13) (5 ^ (e5 - 2)))
      (by
        have hmb : 13 * (50 + 1) + 25 ≤ 23777 + 1 := by decide
        have hle : 23777 ≤ 5 ^ (e5 - 2) * 23777 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 29)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad13_e2) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_13_29_29) (5 ^ (e5 - 2))) (13 ^ (e3 - 1)))
      (by
        have hmb : 29 * (50 + 1) + 56 ≤ 23777 + 1 := by decide
        have hle1 : 23777 ≤ 5 ^ (e5 - 2) * 23777 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 23777 ≤ 13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 23777) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 28275 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 29 ^ (e4 - 1) = 3 * 5 ^ e5 * 13 ^ e3 * 29 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 13 * 13 ^ (e3 - 1) = 13 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 29 * 29 ^ (e4 - 1) = 29 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 28275 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 29 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e3 - 1)) * (29 * 29 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 13 ^ e3 * 29 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨29 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 23777)), h3, ?_⟩
    have hrat : 81 * 28275 ≤ 100 * 23777 := by decide
    have hmul := Nat.mul_le_mul_left (29 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 29 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 28275) = 81 * (3 * 5 ^ e5 * 13 ^ e3 * 29 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 29 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 23777) = 100 * (29 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 23777))) := by ring
    omega
  · have h0 : CovBad BAD13_E2 30225 25299 := cov_75_13_31
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 30225) h0
      (bad_le_bad13_e2) (checkModCover_sound ok_mod_75_13_31_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 13)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad13_e2) (modCover_mul_right (checkModCover_sound ok_mod_75_13_31_13) (5 ^ (e5 - 2)))
      (by
        have hmb : 13 * (50 + 1) + 25 ≤ 25299 + 1 := by decide
        have hle : 25299 ≤ 5 ^ (e5 - 2) * 25299 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 31)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad13_e2) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_13_31_31) (5 ^ (e5 - 2))) (13 ^ (e3 - 1)))
      (by
        have hmb : 31 * (50 + 1) + 58 ≤ 25299 + 1 := by decide
        have hle1 : 25299 ≤ 5 ^ (e5 - 2) * 25299 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 25299 ≤ 13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 25299) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 30225 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 31 ^ (e4 - 1) = 3 * 5 ^ e5 * 13 ^ e3 * 31 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 13 * 13 ^ (e3 - 1) = 13 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 31 * 31 ^ (e4 - 1) = 31 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 30225 * 5 ^ (e5 - 2) * 13 ^ (e3 - 1) * 31 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e3 - 1)) * (31 * 31 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 13 ^ e3 * 31 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨31 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 25299)), h3, ?_⟩
    have hrat : 81 * 30225 ≤ 100 * 25299 := by decide
    have hmul := Nat.mul_le_mul_left (31 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 31 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 30225) = 81 * (3 * 5 ^ e5 * 13 ^ e3 * 31 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 31 ^ (e4 - 1) * 13 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 25299) = 100 * (31 ^ (e4 - 1) * (13 ^ (e3 - 1) * (5 ^ (e5 - 2) * 25299))) := by ring
    omega

lemma covBad_base_e2_p1719 {p3 p4 e5 e3 e4 : ℕ} (he5_2 : 2 ≤ e5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp34 : (p3 = 17 ∧ p4 = 19) ∨ (p3 = 17 ∧ p4 = 23) ∨ (p3 = 19 ∧ p4 = 23)) :
    ∃ U4, CovBad BAD17_E2 (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) U4 ∧
      81 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) ≤ 100 * U4 := by
  rcases hp34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h0 : CovBad BAD17_E2 24225 20400 := cov_75_17_19
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 24225) h0
      (bad_le_bad17_e2) (checkModCover_sound ok_mod_75_17_19_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 17)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad17_e2) (modCover_mul_right (checkModCover_sound ok_mod_75_17_19_17) (5 ^ (e5 - 2)))
      (by
        have hmb : 17 * (55 + 1) + 31 ≤ 20400 + 1 := by decide
        have hle : 20400 ≤ 5 ^ (e5 - 2) * 20400 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 19)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad17_e2) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_17_19_19) (5 ^ (e5 - 2))) (17 ^ (e3 - 1)))
      (by
        have hmb : 19 * (55 + 1) + 33 ≤ 20400 + 1 := by decide
        have hle1 : 20400 ≤ 5 ^ (e5 - 2) * 20400 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 20400 ≤ 17 ^ (e3 - 1) * (5 ^ (e5 - 2) * 20400) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 24225 * 5 ^ (e5 - 2) * 17 ^ (e3 - 1) * 19 ^ (e4 - 1) = 3 * 5 ^ e5 * 17 ^ e3 * 19 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 17 * 17 ^ (e3 - 1) = 17 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 19 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 24225 * 5 ^ (e5 - 2) * 17 ^ (e3 - 1) * 19 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (17 * 17 ^ (e3 - 1)) * (19 * 19 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 17 ^ e3 * 19 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨19 ^ (e4 - 1) * (17 ^ (e3 - 1) * (5 ^ (e5 - 2) * 20400)), h3, ?_⟩
    have hrat : 81 * 24225 ≤ 100 * 20400 := by decide
    have hmul := Nat.mul_le_mul_left (19 ^ (e4 - 1) * 17 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 19 ^ (e4 - 1) * 17 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 24225) = 81 * (3 * 5 ^ e5 * 17 ^ e3 * 19 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 19 ^ (e4 - 1) * 17 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 20400) = 100 * (19 ^ (e4 - 1) * (17 ^ (e3 - 1) * (5 ^ (e5 - 2) * 20400))) := by ring
    omega
  · have h0 : CovBad BAD17_E2 29325 24228 := cov_75_17_23
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 29325) h0
      (bad_le_bad17_e2) (checkModCover_sound ok_mod_75_17_23_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 17)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad17_e2) (modCover_mul_right (checkModCover_sound ok_mod_75_17_23_17) (5 ^ (e5 - 2)))
      (by
        have hmb : 17 * (55 + 1) + 47 ≤ 24228 + 1 := by decide
        have hle : 24228 ≤ 5 ^ (e5 - 2) * 24228 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 23)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad17_e2) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_17_23_23) (5 ^ (e5 - 2))) (17 ^ (e3 - 1)))
      (by
        have hmb : 23 * (55 + 1) + 37 ≤ 24228 + 1 := by decide
        have hle1 : 24228 ≤ 5 ^ (e5 - 2) * 24228 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 24228 ≤ 17 ^ (e3 - 1) * (5 ^ (e5 - 2) * 24228) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 29325 * 5 ^ (e5 - 2) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1) = 3 * 5 ^ e5 * 17 ^ e3 * 23 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 17 * 17 ^ (e3 - 1) = 17 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 23 * 23 ^ (e4 - 1) = 23 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 29325 * 5 ^ (e5 - 2) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (17 * 17 ^ (e3 - 1)) * (23 * 23 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 17 ^ e3 * 23 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨23 ^ (e4 - 1) * (17 ^ (e3 - 1) * (5 ^ (e5 - 2) * 24228)), h3, ?_⟩
    have hrat : 81 * 29325 ≤ 100 * 24228 := by decide
    have hmul := Nat.mul_le_mul_left (23 ^ (e4 - 1) * 17 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 23 ^ (e4 - 1) * 17 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 29325) = 81 * (3 * 5 ^ e5 * 17 ^ e3 * 23 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 23 ^ (e4 - 1) * 17 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 24228) = 100 * (23 ^ (e4 - 1) * (17 ^ (e3 - 1) * (5 ^ (e5 - 2) * 24228))) := by ring
    omega
  · have h0 : CovBad BAD17_E2 32775 26689 := cov_75_19_23
    have h1 := covBad_lift_same_prime_pow_of_check Nat.prime_five (by decide : 0 < 32775) h0
      (bad_le_bad17_e2) (checkModCover_sound ok_mod_75_19_23_5) (by decide) (e5 - 2)
    have h2 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 19)
      (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) h1
      (bad_le_bad17_e2) (modCover_mul_right (checkModCover_sound ok_mod_75_19_23_19) (5 ^ (e5 - 2)))
      (by
        have hmb : 19 * (55 + 1) + 74 ≤ 26689 + 1 := by decide
        have hle : 26689 ≤ 5 ^ (e5 - 2) * 26689 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e3 - 1)
    have h3 := covBad_lift_same_prime_pow_of_check (by decide : Nat.Prime 23)
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) (e5 - 2))) (pow_pos (by decide) (e3 - 1))) h2
      (bad_le_bad17_e2) (modCover_mul_right (modCover_mul_right (checkModCover_sound ok_mod_75_19_23_23) (5 ^ (e5 - 2))) (19 ^ (e3 - 1)))
      (by
        have hmb : 23 * (55 + 1) + 59 ≤ 26689 + 1 := by decide
        have hle1 : 26689 ≤ 5 ^ (e5 - 2) * 26689 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        have hle2 : 5 ^ (e5 - 2) * 26689 ≤ 19 ^ (e3 - 1) * (5 ^ (e5 - 2) * 26689) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        omega) (e4 - 1)
    have hm_eq : 32775 * 5 ^ (e5 - 2) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1) = 3 * 5 ^ e5 * 19 ^ e3 * 23 ^ e4 := by
      have hp5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5_2]
      have hp3 : 19 * 19 ^ (e3 - 1) = 19 ^ e3 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he3]
      have hp4 : 23 * 23 ^ (e4 - 1) = 23 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
      calc 32775 * 5 ^ (e5 - 2) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1)
          = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (19 * 19 ^ (e3 - 1)) * (23 * 23 ^ (e4 - 1)) := by ring
        _ = 3 * 5 ^ e5 * 19 ^ e3 * 23 ^ e4 := by rw [hp5, hp3, hp4]
    rw [hm_eq] at h3
    refine ⟨23 ^ (e4 - 1) * (19 ^ (e3 - 1) * (5 ^ (e5 - 2) * 26689)), h3, ?_⟩
    have hrat : 81 * 32775 ≤ 100 * 26689 := by decide
    have hmul := Nat.mul_le_mul_left (23 ^ (e4 - 1) * 19 ^ (e3 - 1) * 5 ^ (e5 - 2)) hrat
    have hlhs : 23 ^ (e4 - 1) * 19 ^ (e3 - 1) * 5 ^ (e5 - 2) * (81 * 32775) = 81 * (3 * 5 ^ e5 * 19 ^ e3 * 23 ^ e4) := by
      rw [← hm_eq]; ring
    have hrhs : 23 ^ (e4 - 1) * 19 ^ (e3 - 1) * 5 ^ (e5 - 2) * (100 * 26689) = 100 * (23 ^ (e4 - 1) * (19 ^ (e3 - 1) * (5 ^ (e5 - 2) * 26689))) := by ring
    omega

/- ## Section 3: Kernel verification of `258 ≤ D4 ∧ 86 ≤ D5`, small `w6 < 40M`, and `E = 30` -/

def PAIRS_E1 : List (ℕ × ℕ) := [(11, 13), (11, 17), (11, 19), (11, 23), (13, 17), (13, 19)]
def PAIRS_E2 : List (ℕ × ℕ) :=
  [(11, 13), (11, 17), (11, 19), (11, 23), (11, 29), (11, 31), (11, 37), (11, 41),
   (13, 17), (13, 19), (13, 23), (13, 29), (13, 31), (17, 19), (17, 23), (19, 23)]

def checkD5Pow (w4 s4 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * (q + 2) * (q + 4)) then true
    else if Nat.ble (2 * w4 * pe5) (s4 * s5p) then true
    else
      let d5 := 2 * w4 * pe5 - s4 * s5p
      Nat.ble 86 d5 && checkD5Pow w4 s4 q fuel (pe5 * q) (s5p * q + 1)

def checkW4D4D5 (w4 s4 p4 : ℕ) : Bool :=
  if Nat.ble (2 * w4) s4 then true
  else
    let d4 := 2 * w4 - s4
    let okD4 := Nat.ble 258 d4
    let q := s4 / d4 + 1
    let okD5 :=
      if Nat.ble q p4 || Nat.beq (q % 2) 0 || Nat.beq (q % 3) 0 ||
         Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
         Nat.ble LIMIT (w4 * q * (q + 2) * (q + 4)) then true
      else checkD5Pow w4 s4 q 25 q (q + 1)
    okD4 && okD5

def checkP4D4D5 (w3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * (p4 + 2) * (p4 + 4) * (p4 + 6)) then true
    else checkW4D4D5 (w3 * pe4) (s3 * s4p) p4 &&
         checkP4D4D5 w3 s3 p4 fuel (pe4 * p4) (s4p * p4 + 1)

def checkP3D4D5 (w2 s2 p3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (w2 * pe3 * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6)) then true
    else checkP4D4D5 (w2 * pe3) (s2 * s3p) p4 20 p4 (p4 + 1) &&
         checkP3D4D5 w2 s2 p3 p4 fuel (pe3 * p3) (s3p * p3 + 1)

def checkE5D4D5_E2 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5 =>
    if Nat.ble LIMIT (3 * pe5 * 11 * 13 * 15 * 17 * 19) then true
    else (PAIRS_E2.all fun pr => checkP3D4D5 (3 * pe5) (4 * s5) pr.1 pr.2 20 pr.1 (pr.1 + 1)) &&
         checkE5D4D5_E2 fuel (pe5 * 5) (s5 * 5 + 1)

def checkD4D5All : Bool :=
  (PAIRS_E1.all fun pr => checkP3D4D5 15 24 pr.1 pr.2 20 pr.1 (pr.1 + 1)) &&
  checkE5D4D5_E2 30 25 31

theorem ok_h3_d4_d5 : checkD4D5All = true := by decide +kernel

lemma checkD5Pow_sound : ∀ (fuel : ℕ) {w4 s4 q k : ℕ},
    1 ≤ q → checkD5Pow w4 s4 q fuel (q ^ k) (powSum q k) = true →
    ∀ e, k ≤ e → w4 * q ^ e * (q + 2) * (q + 4) < LIMIT →
    s4 * powSum q e < 2 * (w4 * q ^ e) →
    86 ≤ 2 * (w4 * q ^ e) - s4 * powSum q e
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkD5Pow] at h
  | fuel + 1, w4, s4, q, k, hq1, h, e, hke, hlim, hdef => by
    simp only [checkD5Pow] at h
    by_cases hlim_k : LIMIT ≤ w4 * q ^ k * (q + 2) * (q + 4)
    · have hmono : w4 * q ^ k * (q + 2) * (q + 4) ≤ w4 * q ^ e * (q + 2) * (q + 4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hke)))
      omega
    · have hbl1 : Nat.ble LIMIT (w4 * q ^ k * (q + 2) * (q + 4)) = false := ble_false (by omega)
      rw [hbl1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hab_k : 2 * w4 * q ^ k ≤ s4 * powSum q k
      · obtain ⟨d, rfl⟩ : ∃ d, e = k + d := ⟨e - k, by omega⟩
        have hbad := powSum_ge_ratio_step (w := w4) (sw := s4) (p := q) (e := k) (by linarith) d
        omega
      · have hbl2 : Nat.ble (2 * w4 * q ^ k) (s4 * powSum q k) = false := ble_false (by omega)
        rw [hbl2] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h
        by_cases heq : e = k
        · subst heq; rw [mul_assoc] at h; exact h.1
        · have hnext : checkD5Pow w4 s4 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
            rw [pow_succ, powSum]; exact h.2
          exact checkD5Pow_sound fuel hq1 hnext e (by omega) hlim hdef

lemma checkW4D4D5_sound {w4 s4 p4 : ℕ} (hchk : checkW4D4D5 w4 s4 p4 = true)
    (hdef4 : s4 < 2 * w4) :
    258 ≤ 2 * w4 - s4 ∧
    (∀ p5 e5', p5.Prime → p4 < p5 → 7 < p5 → 1 ≤ e5' →
      w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) < LIMIT →
      s4 * powSum p5 e5' < 2 * (w4 * p5 ^ e5') →
      (2 * w4 - s4) * (p5 - 1) < 3 * s4 →
      86 ≤ 2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5') := by
  simp only [checkW4D4D5] at hchk
  have hbl : Nat.ble (2 * w4) s4 = false := ble_false (by omega)
  rw [hbl] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨hd4_258, hok5⟩ := hchk
  set d4 := 2 * w4 - s4
  have hd4_pos : 0 < d4 := by omega
  refine ⟨hd4_258, ?_⟩
  intro p5 e5' hp5 hp45 hp5_7 he5' hlim5 hdef5 htail3
  have hnot_small : p5 % 2 ≠ 0 ∧ p5 % 3 ≠ 0 ∧ p5 % 5 ≠ 0 ∧ p5 % 7 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
  by_contra hlt86
  have hlow : s4 < d4 * p5 := deficient_lower_p hp5.pos he5' hdef4 hdef5
  have hhi : d4 * p5 < s4 + d4 := by
    by_contra hge
    have hge' : 2 * w4 ≤ d4 * p5 := by omega
    have h86p : 86 * (p5 - 1) < s4 := by
      have h1 : 258 * (p5 - 1) ≤ d4 * (p5 - 1) := Nat.mul_le_mul_right _ hd4_258
      omega
    have hps := powSum_mul_sub_one hp5.one_lt e5'
    have hpow : p5 ^ (e5' + 1) = p5 ^ e5' * p5 := pow_succ p5 e5'
    have hw : 2 * w4 = s4 + d4 := by omega
    have hex : (2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5') * (p5 - 1) +
        s4 * (powSum p5 e5' * (p5 - 1)) = 2 * w4 * p5 ^ e5' * (p5 - 1) := by
      rw [Nat.sub_mul]
      have hle : s4 * powSum p5 e5' * (p5 - 1) ≤ 2 * (w4 * p5 ^ e5') * (p5 - 1) :=
        Nat.mul_le_mul_right _ (le_of_lt hdef5)
      have h1 : s4 * (powSum p5 e5' * (p5 - 1)) = s4 * powSum p5 e5' * (p5 - 1) := by ring
      have h2 : 2 * (w4 * p5 ^ e5') * (p5 - 1) = 2 * w4 * p5 ^ e5' * (p5 - 1) := by ring
      rw [h1, ← h2, Nat.sub_add_cancel hle]
    have h3 : 2 * w4 * p5 ^ e5' * (p5 - 1) + 2 * w4 * p5 ^ e5' = 2 * w4 * p5 ^ e5' * p5 := by
      have hp1 : (p5 - 1) + 1 = p5 := by have := hp5.pos; omega
      calc 2 * w4 * p5 ^ e5' * (p5 - 1) + 2 * w4 * p5 ^ e5'
          = 2 * w4 * p5 ^ e5' * ((p5 - 1) + 1) := by ring
        _ = 2 * w4 * p5 ^ e5' * p5 := by rw [hp1]
    have h4 : s4 * (powSum p5 e5' * (p5 - 1)) + s4 = s4 * (p5 ^ e5' * p5) := by
      calc s4 * (powSum p5 e5' * (p5 - 1)) + s4
          = s4 * (powSum p5 e5' * (p5 - 1) + 1) := by ring
        _ = s4 * p5 ^ (e5' + 1) := by rw [hps]
        _ = s4 * (p5 ^ e5' * p5) := by rw [hpow]
    have h5 : 2 * w4 * p5 ^ e5' * p5 = s4 * (p5 ^ e5' * p5) + (d4 * p5) * p5 ^ e5' := by
      rw [hw]; ring
    have h6 : 2 * w4 * p5 ^ e5' ≤ (d4 * p5) * p5 ^ e5' := Nat.mul_le_mul_right _ hge'
    have h7 : s4 ≤ (2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5') * (p5 - 1) := by omega
    have h8 : 86 * (p5 - 1) < (2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5') * (p5 - 1) := by omega
    have h9 := Nat.lt_of_mul_lt_mul_right h8
    omega
  have hp5_eq : s4 / d4 + 1 = p5 := by
    have hdm := Nat.div_add_mod s4 d4
    have hmr := Nat.mod_lt s4 hd4_pos
    have h1 : d4 * (s4 / d4) < d4 * p5 := by omega
    have h2 : d4 * p5 < d4 * (s4 / d4 + 2) := by
      have : d4 * (s4 / d4 + 2) = d4 * (s4 / d4) + d4 + d4 := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left h1
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  rw [hp5_eq] at hok5
  have hlim1 : w4 * p5 * (p5 + 2) * (p5 + 4) < LIMIT := by
    have hle : w4 * p5 * (p5 + 2) * (p5 + 4) ≤ w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) p5)))
    omega
  have hcond_false : (Nat.ble p5 p4 || Nat.beq (p5 % 2) 0 || Nat.beq (p5 % 3) 0 ||
      Nat.beq (p5 % 5) 0 || Nat.beq (p5 % 7) 0 ||
      Nat.ble LIMIT (w4 * p5 * (p5 + 2) * (p5 + 4))) = false := by
    rw [ble_false (by omega), beq_false hnot_small.1, beq_false hnot_small.2.1,
      beq_false hnot_small.2.2.1, beq_false hnot_small.2.2.2, ble_false (by omega)]
    rfl
  rw [hcond_false] at hok5
  simp only [Bool.false_eq_true, ↓reduceIte] at hok5
  have h1 : checkD5Pow w4 s4 p5 25 (p5 ^ 1) (powSum p5 1) = true := by simpa [powSum] using hok5
  have h86 := checkD5Pow_sound 25 hp5.pos h1 e5' he5' hlim5 hdef5
  omega

lemma checkP4D4D5_sound : ∀ (fuel : ℕ) {w3 s3 p4 k : ℕ},
    1 ≤ p4 → checkP4D4D5 w3 s3 p4 fuel (p4 ^ k) (powSum p4 k) = true →
    ∀ e4, k ≤ e4 → w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT →
    checkW4D4D5 (w3 * p4 ^ e4) (s3 * powSum p4 e4) p4 = true
  | 0, _, _, _, _, _, h, _, _, _ => by simp [checkP4D4D5] at h
  | fuel + 1, w3, s3, p4, k, hp4, h, e4, hke, hlim => by
    simp only [checkP4D4D5] at h
    by_cases hlim_k : LIMIT ≤ w3 * p4 ^ k * (p4 + 2) * (p4 + 4) * (p4 + 6)
    · have hmono := Nat.mul_le_mul_right (p4 + 6) (Nat.mul_le_mul_right (p4 + 4)
        (Nat.mul_le_mul_right (p4 + 2) (Nat.mul_le_mul_left w3 (Nat.pow_le_pow_right hp4 hke))))
      omega
    · have hbl : Nat.ble LIMIT (w3 * p4 ^ k * (p4 + 2) * (p4 + 4) * (p4 + 6)) = false := ble_false (by omega)
      rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e4 = k
      · subst heq; exact h.1
      · have hnext : checkP4D4D5 w3 s3 p4 fuel (p4 ^ (k + 1)) (powSum p4 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkP4D4D5_sound fuel hp4 hnext e4 (by omega) hlim

lemma checkP3D4D5_sound : ∀ (fuel : ℕ) {w2 s2 p3 p4 k : ℕ},
    1 ≤ p3 → checkP3D4D5 w2 s2 p3 p4 fuel (p3 ^ k) (powSum p3 k) = true →
    ∀ e3, k ≤ e3 → w2 * p3 ^ e3 * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT →
    checkP4D4D5 (w2 * p3 ^ e3) (s2 * powSum p3 e3) p4 20 (p4 ^ 1) (powSum p4 1) = true
  | 0, _, _, _, _, _, _, h, _, _, _ => by simp [checkP3D4D5] at h
  | fuel + 1, w2, s2, p3, p4, k, hp3, h, e3, hke, hlim => by
    simp only [checkP3D4D5] at h
    by_cases hlim_k : LIMIT ≤ w2 * p3 ^ k * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6)
    · have hmono := Nat.mul_le_mul_right (p4 + 6) (Nat.mul_le_mul_right (p4 + 4)
        (Nat.mul_le_mul_right (p4 + 2) (Nat.mul_le_mul_right p4
          (Nat.mul_le_mul_left w2 (Nat.pow_le_pow_right hp3 hke)))))
      omega
    · have hbl : Nat.ble LIMIT (w2 * p3 ^ k * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6)) = false := ble_false (by omega)
      rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e3 = k
      · subst heq; simpa [powSum] using h.1
      · have hnext : checkP3D4D5 w2 s2 p3 p4 fuel (p3 ^ (k + 1)) (powSum p3 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkP3D4D5_sound fuel hp3 hnext e3 (by omega) hlim

lemma checkE5D4D5_E2_sound : ∀ (fuel : ℕ) {k : ℕ},
    checkE5D4D5_E2 fuel (5 ^ k) (powSum 5 k) = true →
    ∀ e5, k ≤ e5 → 3 * 5 ^ e5 * 11 * 13 * 15 * 17 * 19 < LIMIT →
    ∀ pr ∈ PAIRS_E2, checkP3D4D5 (3 * 5 ^ e5) (4 * powSum 5 e5) pr.1 pr.2 20 (pr.1 ^ 1) (powSum pr.1 1) = true
  | 0, _, h, _, _, _, _, _ => by simp [checkE5D4D5_E2] at h
  | fuel + 1, k, h, e5, hke, hlim, pr, hpr => by
    simp only [checkE5D4D5_E2] at h
    by_cases hlim_k : LIMIT ≤ 3 * 5 ^ k * 11 * 13 * 15 * 17 * 19
    · have hmono : 3 * 5 ^ k * 11 * 13 * 15 * 17 * 19 ≤ 3 * 5 ^ e5 * 11 * 13 * 15 * 17 * 19 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3
            (Nat.pow_le_pow_right (by decide) hke))))))
      omega
    · have hbl : Nat.ble LIMIT (3 * 5 ^ k * 11 * 13 * 15 * 17 * 19) = false := ble_false (by omega)
      rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
      by_cases heq : e5 = k
      · subst heq; simpa [powSum] using h.1 pr hpr
      · have hnext : checkE5D4D5_E2 fuel (5 ^ (k + 1)) (powSum 5 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkE5D4D5_E2_sound fuel hnext e5 (by omega) hlim pr hpr

lemma h3_d4_d5_bounds {e5 p3 e3 p4 e4 : ℕ}
    (he5 : 1 ≤ e5) (hp3 : p3.Prime) (hp4 : p4.Prime) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (h11 : 11 ≤ p3) (h13 : 13 ≤ p4)
    (hpair : (e5 = 1 ∧ (p3, p4) ∈ PAIRS_E1) ∨ (2 ≤ e5 ∧ (p3, p4) ∈ PAIRS_E2))
    (hlim4 : 3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT)
    (hdef4 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 < 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4)) :
    258 ≤ 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) - 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 ∧
    (∀ p5 e5', p5.Prime → p4 < p5 → 7 < p5 → 1 ≤ e5' →
      3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) < LIMIT →
      4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' <
        2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5') →
      (2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) - 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4) * (p5 - 1) <
        3 * (4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4) →
      86 ≤ 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5') -
        4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5') := by
  have hall := ok_h3_d4_d5
  simp only [checkD4D5All, Bool.and_eq_true, List.all_eq_true] at hall
  have hlim3 : 3 * 5 ^ e5 * p3 ^ e3 * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT := by
    have hp4_le : p4 ≤ p4 ^ e4 := Nat.le_self_pow (by omega) p4
    have hle : 3 * 5 ^ e5 * p3 ^ e3 * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤
        3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp4_le)))
    omega
  have hok_p3 : checkP3D4D5 (3 * 5 ^ e5) (4 * powSum 5 e5) p3 p4 20 (p3 ^ 1) (powSum p3 1) = true := by
    rcases hpair with ⟨rfl, hmem⟩ | ⟨he5_2, hmem⟩
    · have h1 := hall.1 (p3, p4) hmem
      simpa [powSum] using h1
    · have hlim2 : 3 * 5 ^ e5 * 11 * 13 * 15 * 17 * 19 < LIMIT := by
        have h1 : 11 ≤ p3 ^ e3 := le_trans h11 (Nat.le_self_pow (by omega) p3)
        have h2 : 13 ≤ p4 ^ e4 := le_trans h13 (Nat.le_self_pow (by omega) p4)
        have hle : 3 * 5 ^ e5 * 11 * 13 * 15 * 17 * 19 ≤
            3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2)
            (by omega)) (by omega)) (by omega)
        omega
      have hstart : checkE5D4D5_E2 30 (5 ^ 2) (powSum 5 2) = true := by
        have h25 : (5 : ℕ) ^ 2 = 25 := by decide
        have hs2 : powSum 5 2 = 31 := by decide
        rw [h25, hs2]; exact hall.2
      exact checkE5D4D5_E2_sound 30 hstart e5 he5_2 hlim2 (p3, p4) hmem
  have hok_p4 := checkP3D4D5_sound 20 hp3.pos hok_p3 e3 he3 hlim3
  have hok_w4 := checkP4D4D5_sound 20 hp4.pos hok_p4 e4 he4 hlim4
  exact checkW4D4D5_sound hok_w4 hdef4

/- ### Small `w6 < 40,000,000` check for `p3 ∈ {13, 17, 19}` -/

def LIM6 : ℕ := 40000000
def PAIRS_SW6_E1 : List (ℕ × ℕ) := [(13, 17), (13, 19)]
def PAIRS_SW6_E2 : List (ℕ × ℕ) := [(13, 17), (13, 19), (13, 23), (13, 29), (13, 31), (17, 19), (17, 23), (19, 23)]

def checkSmallP6Pow (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIM6 (w5 * pe6) then true
    else if Nat.ble (2 * w5 * pe6) (s5 * s6p) then true
    else
      Nat.ble 18 (2 * w5 * pe6 - s5 * s6p) &&
      checkSmallP6Pow w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkSmallP6Tree (w5 s5 lo : ℕ) : ℕ → ℕ → Bool
  | 0, i =>
    let p6 := lo + 2 * i
    if Nat.ble LIM6 (w5 * p6) then true
    else if Nat.beq (p6 % 3) 0 || Nat.beq (p6 % 5) 0 || Nat.beq (p6 % 7) 0 then true
    else checkSmallP6Pow w5 s5 p6 10 p6 (p6 + 1)
  | d + 1, i =>
    if Nat.ble LIM6 (w5 * (lo + 2 * i)) then true
    else checkSmallP6Tree w5 s5 lo d i &&
         checkSmallP6Tree w5 s5 lo d (i + (1 <<< d))

def checkSmallP5Pow (w4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIM6 (w4 * pe5 * (p5 + 2)) then true
    else if Nat.ble (2 * w4 * pe5) (s4 * s5p) then true
    else checkSmallP6Tree (w4 * pe5) (s4 * s5p) (p5 + 2) 10 0 &&
         checkSmallP5Pow w4 s4 p5 fuel (pe5 * p5) (s5p * p5 + 1)

def checkSmallP5Tree (w4 s4 lo : ℕ) : ℕ → ℕ → Bool
  | 0, i =>
    let p5 := lo + 2 * i
    if Nat.ble LIM6 (w4 * p5 * (p5 + 2)) then true
    else if Nat.beq (p5 % 3) 0 || Nat.beq (p5 % 5) 0 || Nat.beq (p5 % 7) 0 then true
    else checkSmallP5Pow w4 s4 p5 10 p5 (p5 + 1)
  | d + 1, i =>
    if Nat.ble LIM6 (w4 * (lo + 2 * i) * (lo + 2 * i + 2)) then true
    else checkSmallP5Tree w4 s4 lo d i &&
         checkSmallP5Tree w4 s4 lo d (i + (1 <<< d))

def checkSmallP4Pow (w3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIM6 (w3 * pe4 * (p4 + 2) * (p4 + 4)) then true
    else if Nat.ble (2 * w3 * pe4) (s3 * s4p) then true
    else checkSmallP5Tree (w3 * pe4) (s3 * s4p) (p4 + 2) 7 0 &&
         checkSmallP4Pow w3 s3 p4 fuel (pe4 * p4) (s4p * p4 + 1)

def checkSmallP3Pow (w2 s2 p3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIM6 (w2 * pe3 * p4 * (p4 + 2) * (p4 + 4)) then true
    else checkSmallP4Pow (w2 * pe3) (s2 * s3p) p4 10 p4 (p4 + 1) &&
         checkSmallP3Pow w2 s2 p3 p4 fuel (pe3 * p3) (s3p * p3 + 1)

def checkSmallE5_E2 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5 =>
    if Nat.ble LIM6 (3 * pe5 * 13 * 17 * 19 * 21) then true
    else (PAIRS_SW6_E2.all fun pr => checkSmallP3Pow (3 * pe5) (4 * s5) pr.1 pr.2 10 pr.1 (pr.1 + 1)) &&
         checkSmallE5_E2 fuel (pe5 * 5) (s5 * 5 + 1)

def checkSmallAll : Bool :=
  (PAIRS_SW6_E1.all fun pr => checkSmallP3Pow 15 24 pr.1 pr.2 10 pr.1 (pr.1 + 1)) &&
  checkSmallE5_E2 10 25 31

theorem ok_h3_small_w6 : checkSmallAll = true := by decide +kernel

lemma shiftLeft_one_eq (d : ℕ) : (1 : ℕ) <<< d = 2 ^ d := by
  rw [Nat.shiftLeft_eq, one_mul]

lemma checkSmallP6Pow_sound : ∀ (fuel : ℕ) {w5 s5 p6 k : ℕ},
    1 ≤ p6 → checkSmallP6Pow w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 < LIM6 → s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) →
    18 ≤ 2 * (w5 * p6 ^ e6) - s5 * powSum p6 e6
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkSmallP6Pow] at h
  | fuel + 1, w5, s5, p6, k, hp6, h, e6, hke, hlim, hdef => by
    simp only [checkSmallP6Pow] at h
    have hlim_k : w5 * p6 ^ k < LIM6 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6 hke)) hlim
    have hb1 : Nat.ble LIM6 (w5 * p6 ^ k) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hab_k : 2 * w5 * p6 ^ k ≤ s5 * powSum p6 k
    · obtain ⟨d, rfl⟩ : ∃ d, e6 = k + d := ⟨e6 - k, by omega⟩
      have hbad := powSum_ge_ratio_step (w := w5) (sw := s5) (p := p6) (e := k) (by linarith) d
      omega
    · have hb2 : Nat.ble (2 * w5 * p6 ^ k) (s5 * powSum p6 k) = false := ble_false (by omega)
      rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h
      by_cases heq : e6 = k
      · subst heq; rw [mul_assoc] at h; exact h.1
      · have hnext : checkSmallP6Pow w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkSmallP6Pow_sound fuel hp6 hnext e6 (by omega) hlim hdef

lemma checkSmallP6Tree_sound : ∀ (d i : ℕ) {w5 s5 lo : ℕ},
    checkSmallP6Tree w5 s5 lo d i = true →
    ∀ j, i ≤ j → j < i + 2 ^ d →
    let p6 := lo + 2 * j
    w5 * p6 < LIM6 → p6 % 3 ≠ 0 → p6 % 5 ≠ 0 → p6 % 7 ≠ 0 →
    checkSmallP6Pow w5 s5 p6 10 (p6 ^ 1) (powSum p6 1) = true
  | 0, i, w5, s5, lo, h, j, hj1, hj2, hlim, h3, h5, h7 => by
    have : j = i := by omega
    subst this; simp only [checkSmallP6Tree] at h
    set p6 := lo + 2 * j
    have hb1 : Nat.ble LIM6 (w5 * p6) = false := ble_false (by omega)
    have hb2 : (Nat.beq (p6 % 3) 0 || Nat.beq (p6 % 5) 0 || Nat.beq (p6 % 7) 0) = false := by
      rw [beq_false h3, beq_false h5, beq_false h7]; rfl
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    simpa [powSum] using h
  | d + 1, i, w5, s5, lo, h, j, hj1, hj2, hlim, h3, h5, h7 => by
    simp only [checkSmallP6Tree] at h
    have hlim_i : w5 * (lo + 2 * i) < LIM6 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w5 (by omega)) hlim
    have hb1 : Nat.ble LIM6 (w5 * (lo + 2 * i)) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
    by_cases hmid : j < i + 2 ^ d
    · exact checkSmallP6Tree_sound d i h.1 j hj1 hmid hlim h3 h5 h7
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      exact checkSmallP6Tree_sound d (i + 2 ^ d) h.2 j (by omega) (by omega) hlim h3 h5 h7

lemma checkSmallP5Pow_sound : ∀ (fuel : ℕ) {w4 s4 p5 k : ℕ},
    1 ≤ p5 → checkSmallP5Pow w4 s4 p5 fuel (p5 ^ k) (powSum p5 k) = true →
    ∀ e5', k ≤ e5' → w4 * p5 ^ e5' * (p5 + 2) < LIM6 → s4 * powSum p5 e5' < 2 * (w4 * p5 ^ e5') →
    checkSmallP6Tree (w4 * p5 ^ e5') (s4 * powSum p5 e5') (p5 + 2) 10 0 = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkSmallP5Pow] at h
  | fuel + 1, w4, s4, p5, k, hp5, h, e5', hke, hlim, hdef => by
    simp only [checkSmallP5Pow] at h
    have hlim_k : w4 * p5 ^ k * (p5 + 2) < LIM6 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp5 hke))) hlim
    have hb1 : Nat.ble LIM6 (w4 * p5 ^ k * (p5 + 2)) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hab_k : 2 * w4 * p5 ^ k ≤ s4 * powSum p5 k
    · obtain ⟨d, rfl⟩ : ∃ d, e5' = k + d := ⟨e5' - k, by omega⟩
      have hbad := powSum_ge_ratio_step (w := w4) (sw := s4) (p := p5) (e := k) (by linarith) d
      omega
    · have hb2 : Nat.ble (2 * w4 * p5 ^ k) (s4 * powSum p5 k) = false := ble_false (by omega)
      rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e5' = k
      · subst heq; exact h.1
      · have hnext : checkSmallP5Pow w4 s4 p5 fuel (p5 ^ (k + 1)) (powSum p5 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkSmallP5Pow_sound fuel hp5 hnext e5' (by omega) hlim hdef

lemma checkSmallP5Tree_sound : ∀ (d i : ℕ) {w4 s4 lo : ℕ},
    checkSmallP5Tree w4 s4 lo d i = true →
    ∀ j, i ≤ j → j < i + 2 ^ d →
    let p5 := lo + 2 * j
    w4 * p5 * (p5 + 2) < LIM6 → p5 % 3 ≠ 0 → p5 % 5 ≠ 0 → p5 % 7 ≠ 0 →
    checkSmallP5Pow w4 s4 p5 10 (p5 ^ 1) (powSum p5 1) = true
  | 0, i, w4, s4, lo, h, j, hj1, hj2, hlim, h3, h5, h7 => by
    have : j = i := by omega
    subst this; simp only [checkSmallP5Tree] at h
    set p5 := lo + 2 * j
    have hb1 : Nat.ble LIM6 (w4 * p5 * (p5 + 2)) = false := ble_false (by omega)
    have hb2 : (Nat.beq (p5 % 3) 0 || Nat.beq (p5 % 5) 0 || Nat.beq (p5 % 7) 0) = false := by
      rw [beq_false h3, beq_false h5, beq_false h7]; rfl
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    simpa [powSum] using h
  | d + 1, i, w4, s4, lo, h, j, hj1, hj2, hlim, h3, h5, h7 => by
    simp only [checkSmallP5Tree] at h
    have hlim_i : w4 * (lo + 2 * i) * (lo + 2 * i + 2) < LIM6 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w4 (by omega)) (by omega)) hlim
    have hb1 : Nat.ble LIM6 (w4 * (lo + 2 * i) * (lo + 2 * i + 2)) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
    by_cases hmid : j < i + 2 ^ d
    · exact checkSmallP5Tree_sound d i h.1 j hj1 hmid hlim h3 h5 h7
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      exact checkSmallP5Tree_sound d (i + 2 ^ d) h.2 j (by omega) (by omega) hlim h3 h5 h7

lemma checkSmallP4Pow_sound : ∀ (fuel : ℕ) {w3 s3 p4 k : ℕ},
    1 ≤ p4 → checkSmallP4Pow w3 s3 p4 fuel (p4 ^ k) (powSum p4 k) = true →
    ∀ e4, k ≤ e4 → w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) < LIM6 → s3 * powSum p4 e4 < 2 * (w3 * p4 ^ e4) →
    checkSmallP5Tree (w3 * p4 ^ e4) (s3 * powSum p4 e4) (p4 + 2) 7 0 = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkSmallP4Pow] at h
  | fuel + 1, w3, s3, p4, k, hp4, h, e4, hke, hlim, hdef => by
    simp only [checkSmallP4Pow] at h
    have hlim_k : w3 * p4 ^ k * (p4 + 2) * (p4 + 4) < LIM6 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4 hke)))) hlim
    have hb1 : Nat.ble LIM6 (w3 * p4 ^ k * (p4 + 2) * (p4 + 4)) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hab_k : 2 * w3 * p4 ^ k ≤ s3 * powSum p4 k
    · obtain ⟨d, rfl⟩ : ∃ d, e4 = k + d := ⟨e4 - k, by omega⟩
      have hbad := powSum_ge_ratio_step (w := w3) (sw := s3) (p := p4) (e := k) (by linarith) d
      omega
    · have hb2 : Nat.ble (2 * w3 * p4 ^ k) (s3 * powSum p4 k) = false := ble_false (by omega)
      rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e4 = k
      · subst heq; exact h.1
      · have hnext : checkSmallP4Pow w3 s3 p4 fuel (p4 ^ (k + 1)) (powSum p4 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkSmallP4Pow_sound fuel hp4 hnext e4 (by omega) hlim hdef

lemma checkSmallP3Pow_sound : ∀ (fuel : ℕ) {w2 s2 p3 p4 k : ℕ},
    1 ≤ p3 → checkSmallP3Pow w2 s2 p3 p4 fuel (p3 ^ k) (powSum p3 k) = true →
    ∀ e3, k ≤ e3 → w2 * p3 ^ e3 * p4 * (p4 + 2) * (p4 + 4) < LIM6 →
    checkSmallP4Pow (w2 * p3 ^ e3) (s2 * powSum p3 e3) p4 10 (p4 ^ 1) (powSum p4 1) = true
  | 0, _, _, _, _, _, _, h, _, _, _ => by simp [checkSmallP3Pow] at h
  | fuel + 1, w2, s2, p3, p4, k, hp3, h, e3, hke, hlim => by
    simp only [checkSmallP3Pow] at h
    have hlim_k : w2 * p3 ^ k * p4 * (p4 + 2) * (p4 + 4) < LIM6 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3 hke))))) hlim
    have hb1 : Nat.ble LIM6 (w2 * p3 ^ k * p4 * (p4 + 2) * (p4 + 4)) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3 = k
    · subst heq; simpa [powSum] using h.1
    · have hnext : checkSmallP3Pow w2 s2 p3 p4 fuel (p3 ^ (k + 1)) (powSum p3 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkSmallP3Pow_sound fuel hp3 hnext e3 (by omega) hlim

lemma checkSmallE5_E2_sound : ∀ (fuel : ℕ) {k : ℕ},
    checkSmallE5_E2 fuel (5 ^ k) (powSum 5 k) = true →
    ∀ e5, k ≤ e5 → 3 * 5 ^ e5 * 13 * 17 * 19 * 21 < LIM6 →
    ∀ pr ∈ PAIRS_SW6_E2, checkSmallP3Pow (3 * 5 ^ e5) (4 * powSum 5 e5) pr.1 pr.2 10 (pr.1 ^ 1) (powSum pr.1 1) = true
  | 0, _, h, _, _, _, _, _ => by simp [checkSmallE5_E2] at h
  | fuel + 1, k, h, e5, hke, hlim, pr, hpr => by
    simp only [checkSmallE5_E2] at h
    have hlim_k : 3 * 5 ^ k * 13 * 17 * 19 * 21 < LIM6 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hke)))))) hlim
    have hb1 : Nat.ble LIM6 (3 * 5 ^ k * 13 * 17 * 19 * 21) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
    by_cases heq : e5 = k
    · subst heq; simpa [powSum] using h.1 pr hpr
    · have hnext : checkSmallE5_E2 fuel (5 ^ (k + 1)) (powSum 5 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkSmallE5_E2_sound fuel hnext e5 (by omega) hlim pr hpr

lemma h3_small_w6_d6_ge18 {e5 p3 e3 p4 e4 p5 e5' p6 e6 : ℕ}
    (he5 : 1 ≤ e5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h13 : 13 ≤ p3) (h17 : 17 ≤ p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hpair : (e5 = 1 ∧ (p3, p4) ∈ PAIRS_SW6_E1) ∨ (2 ≤ e5 ∧ (p3, p4) ∈ PAIRS_SW6_E2))
    (hsmall : 3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIM6)
    (hdef4 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 < 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4))
    (hdef5 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' <
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5'))
    (hdef6 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 <
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6)) :
    18 ≤ 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) -
      4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have h45 : p4 + 2 ≤ p5 := by omega
  have h56 : p5 + 2 ≤ p6 := by omega
  set w4 := 3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4
  set s4 := 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4
  set w5 := w4 * p5 ^ e5'
  set s5 := s4 * powSum p5 e5'
  have hw4_ge : 3315 ≤ w4 := by
    have : 3 * 5 * 13 * 17 ≤ w4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow (by omega) 5))
        (le_trans h13 (Nat.le_self_pow (by omega) p3))) (le_trans h17 (Nat.le_self_pow (by omega) p4))
    omega
  have hw5_ge : 62985 ≤ w5 := by
    have : 3315 * 19 ≤ w4 * p5 ^ e5' := Nat.mul_le_mul hw4_ge (le_trans (by omega) (Nat.le_self_pow (by omega) p5))
    omega
  have hlim_5p : w5 * p6 < LIM6 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w5 (Nat.le_self_pow (by omega) p6)) hsmall
  have hlim_5 : w4 * p5 ^ e5' * (p5 + 2) < LIM6 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w5 h56) hlim_5p
  have hlim_4p : w4 * p5 * (p5 + 2) < LIM6 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left w4 (Nat.le_self_pow (by omega) p5))) hlim_5
  have hlim_4 : w4 * (p4 + 2) * (p4 + 4) < LIM6 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w4 h45) (by omega)) hlim_4p
  have hlim_3 : 3 * 5 ^ e5 * p3 ^ e3 * p4 * (p4 + 2) * (p4 + 4) < LIM6 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) p4)))) hlim_4
  have hall := ok_h3_small_w6
  simp only [checkSmallAll, Bool.and_eq_true, List.all_eq_true] at hall
  have hok_p3 : checkSmallP3Pow (3 * 5 ^ e5) (4 * powSum 5 e5) p3 p4 10 (p3 ^ 1) (powSum p3 1) = true := by
    rcases hpair with ⟨rfl, hmem⟩ | ⟨he5_2, hmem⟩
    · simpa [powSum] using hall.1 (p3, p4) hmem
    · have hlim_2 : 3 * 5 ^ e5 * 13 * 17 * 19 * 21 < LIM6 := by
        have h1 : 13 ≤ p3 ^ e3 := le_trans h13 (Nat.le_self_pow (by omega) p3)
        have h2 : 17 ≤ p4 ^ e4 := le_trans h17 (Nat.le_self_pow (by omega) p4)
        have : 3 * 5 ^ e5 * 13 * 17 * 19 * 21 ≤ w4 * (p4 + 2) * (p4 + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) (by omega)) (by omega)
        omega
      have hstart : checkSmallE5_E2 10 (5 ^ 2) (powSum 5 2) = true := by
        have h25 : (5 : ℕ) ^ 2 = 25 := by decide
        have hs2 : powSum 5 2 = 31 := by decide
        rw [h25, hs2]; exact hall.2
      exact checkSmallE5_E2_sound 10 hstart e5 he5_2 hlim_2 (p3, p4) hmem
  have hok_p4 := checkSmallP3Pow_sound 10 hp3.pos hok_p3 e3 he3 hlim_3
  have hok_t5 := checkSmallP4Pow_sound 10 hp4.pos hok_p4 e4 he4 hlim_4 hdef4
  have hp5_le : p5 ≤ 115 := by
    by_contra hgt
    have : 3315 * 116 * 118 ≤ w4 * p5 * (p5 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hw4_ge (by omega)) (by omega)
    dsimp [LIM6] at hlim_4p; omega
  have hp5_mods : p5 % 3 ≠ 0 ∧ p5 % 5 ≠ 0 ∧ p5 % 7 ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
  set j5 := (p5 - (p4 + 2)) / 2
  have hj5_eq : p4 + 2 + 2 * j5 = p5 := by dsimp [j5]; omega
  have hok_p5 := checkSmallP5Tree_sound 7 0 hok_t5 j5 (Nat.zero_le _) (by dsimp [j5]; omega)
    (by rwa [hj5_eq]) (by rw [hj5_eq]; exact hp5_mods.1) (by rw [hj5_eq]; exact hp5_mods.2.1) (by rw [hj5_eq]; exact hp5_mods.2.2)
  rw [hj5_eq] at hok_p5
  have hok_t6 := checkSmallP5Pow_sound 10 hp5.pos hok_p5 e5' he5' hlim_5 hdef5
  have hp6_le : p6 ≤ 650 := by
    by_contra hgt
    have : 62985 * 651 ≤ w5 * p6 := Nat.mul_le_mul hw5_ge (by omega)
    dsimp [LIM6] at hlim_5p; omega
  have hp6_mods : p6 % 3 ≠ 0 ∧ p6 % 5 ≠ 0 ∧ p6 % 7 ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp6).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp6).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp6).mp (Nat.dvd_of_mod_eq_zero h); omega
  set j6 := (p6 - (p5 + 2)) / 2
  have hj6_eq : p5 + 2 + 2 * j6 = p6 := by dsimp [j6]; omega
  have hok_p6 := checkSmallP6Tree_sound 10 0 hok_t6 j6 (Nat.zero_le _) (by dsimp [j6]; omega)
    (by rwa [hj6_eq]) (by rw [hj6_eq]; exact hp6_mods.1) (by rw [hj6_eq]; exact hp6_mods.2.1) (by rw [hj6_eq]; exact hp6_mods.2.2)
  rw [hj6_eq] at hok_p6
  exact checkSmallP6Pow_sound 10 hp6.pos hok_p6 e6 he6 hsmall hdef6

/- ### `E = 30` check for `15 * 13^e3 * 19^e4 * 23^e5' * p6^e6` (`p6 ∈ {31, 37, 41, 43}`) -/

def checkE7PowE30 (w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7 =>
    if Nat.ble LIMIT (w6 * pe7) then true
    else if Nat.blt (2 * w6 * pe7) (s6 * s7) then
      !(Nat.beq (s6 * s7 - 2 * w6 * pe7) 30)
    else checkE7PowE30 w6 s6 p7 fuel (pe7 * p7) (s7 * p7 + 1)

def checkW6E30 (w6 s6 p6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let ok1 := !(Nat.beq ((s6 - 30) % d6) 0)
    let ok2 :=
      if Nat.ble LIMIT (w6 * p6 * p6) then true
      else if Nat.beq ((2 * w6) % d6) 0 then true
      else
        let q := (2 * w6) / d6
        if Nat.ble q p6 then true
        else if Nat.ble LIMIT (w6 * q * q) then true
        else checkE7PowE30 w6 s6 q 20 (q * q) (q * q + q + 1)
    ok1 && ok2

def checkE30P6 (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2)) then true
    else checkW6E30 (w5 * pe6) (s5 * s6p) p6 &&
         checkE30P6 w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkE30P5 (w4 s4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * 31 * 33) then true
    else if Nat.ble (2 * w4 * pe5) (s4 * s5p) then true
    else (([31, 37, 41, 43] : List ℕ).all fun p6 => checkE30P6 (w4 * pe5) (s4 * s5p) p6 15 p6 (p6 + 1)) &&
         checkE30P5 w4 s4 fuel (pe5 * 23) (s5p * 23 + 1)

def checkE30P4 (w3 s3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * 23 * 31 * 33) then true
    else checkE30P5 (w3 * pe4) (s3 * s4p) 15 23 24 &&
         checkE30P4 w3 s3 fuel (pe4 * 19) (s4p * 19 + 1)

def checkE30P3 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (15 * pe3 * 19 * 23 * 31 * 33) then true
    else checkE30P4 (15 * pe3) (24 * s3p) 15 19 20 &&
         checkE30P3 fuel (pe3 * 13) (s3p * 13 + 1)

theorem ok_h3_e30 : checkE30P3 15 13 14 = true := by decide +kernel

lemma checkE7PowE30_sound : ∀ (fuel : ℕ) {w6 s6 p7 k : ℕ},
    1 ≤ p7 → checkE7PowE30 w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7', k ≤ e7' → w6 * p7 ^ e7' < LIMIT →
    2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7' →
    (∀ j, k ≤ j → j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j)) →
    s6 * powSum p7 e7' - 2 * (w6 * p7 ^ e7') ≠ 30
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkE7PowE30] at h
  | fuel + 1, w6, s6, p7, k, hp7, h, e7', hke, hlim, hab, hdef_prev => by
    simp only [checkE7PowE30] at h
    have hlim_k : w6 * p7 ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke)) hlim
    have hb1 : Nat.ble LIMIT (w6 * p7 ^ k) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e7' = k
    · subst heq
      have hlt : Nat.blt (2 * w6 * p7 ^ e7') (s6 * powSum p7 e7') = true := by
        rw [Nat.blt_eq]; linarith
      rw [hlt] at h; simp only [↓reduceIte, Bool.not_eq_true'] at h
      have heq_mul : 2 * w6 * p7 ^ e7' = 2 * (w6 * p7 ^ e7') := by ring
      rw [heq_mul] at h
      intro h30; rw [h30] at h; exact absurd h (by decide)
    · have hdef_k := hdef_prev k le_rfl (by omega)
      have hb2 : Nat.blt (2 * w6 * p7 ^ k) (s6 * powSum p7 k) = false := blt_false (by linarith)
      rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE7PowE30 w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE7PowE30_sound fuel hp7 hnext e7' (by omega) hlim hab
        (fun j hj1 hj2 => hdef_prev j (by omega) hj2)

lemma checkW6E30_sound {w6 s6 p6 p7 e7' : ℕ}
    (hp7 : p7.Prime) (hp67 : p6 < p7) (he7' : 1 ≤ e7') (hs6_ge30 : 30 ≤ s6)
    (hdef6 : s6 < 2 * w6) (hlim : w6 * p7 ^ e7' < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7')
    (hdef_prev : ∀ j, j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j))
    (hchk : checkW6E30 w6 s6 p6 = true) :
    s6 * powSum p7 e7' - 2 * (w6 * p7 ^ e7') ≠ 30 := by
  simp only [checkW6E30] at hchk
  have hbl : Nat.ble (2 * w6) s6 = false := ble_false (by omega)
  rw [hbl] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hok1, hok2⟩ := hchk
  set d6 := 2 * w6 - s6
  have hd6_pos : 0 < d6 := by omega
  by_cases he1 : e7' = 1
  · subst he1
    have hp1 : powSum p7 1 = p7 + 1 := by simp [powSum]
    rw [pow_one, hp1] at hab ⊢
    have hE : s6 * (p7 + 1) - 2 * (w6 * p7) = s6 - d6 * p7 := by
      have hw : 2 * w6 = s6 + d6 := by omega
      have : s6 * (p7 + 1) = s6 * p7 + s6 := by ring
      have : 2 * (w6 * p7) = s6 * p7 + d6 * p7 := by nlinarith
      omega
    rw [hE]; intro h30
    have hdp_lt : d6 * p7 < s6 := by
      have hw : 2 * w6 = s6 + d6 := by omega
      nlinarith
    have hmod : (s6 - 30) % d6 = 0 := by
      have : s6 - 30 = d6 * p7 := by omega
      rw [this]; exact Nat.mul_mod_right d6 p7
    simp only [Bool.not_eq_true'] at hok1
    rw [hmod] at hok1; exact absurd hok1 (by decide)
  · have he2 : 2 ≤ e7' := by omega
    have huq : d6 * p7 < 2 * w6 ∧ 2 * w6 < d6 * (p7 + 1) :=
      unique_q_bounds hp7 he2 hdef6 hab (hdef_prev (e7' - 1) (by omega))
    have hmod_ne0 : (2 * w6) % d6 ≠ 0 := by
      intro h0
      have hdiv := Nat.div_add_mod (2 * w6) d6; rw [h0, add_zero] at hdiv
      have := Nat.lt_of_mul_lt_mul_left (show d6 * p7 < d6 * (2 * w6 / d6) by omega)
      have := Nat.lt_of_mul_lt_mul_left (show d6 * (2 * w6 / d6) < d6 * (p7 + 1) by omega)
      omega
    have hq_eq : (2 * w6) / d6 = p7 := by
      have hdiv := Nat.div_add_mod (2 * w6) d6
      have hmr := Nat.mod_lt (2 * w6) hd6_pos
      have h1 : d6 * p7 < d6 * ((2 * w6) / d6 + 1) := by
        have : d6 * ((2 * w6) / d6 + 1) = d6 * ((2 * w6) / d6) + d6 := by ring
        omega
      have h2 : d6 * ((2 * w6) / d6) < d6 * (p7 + 1) := by omega
      have := Nat.lt_of_mul_lt_mul_left h1; have := Nat.lt_of_mul_lt_mul_left h2; omega
    have hlim_q2 : w6 * p7 * p7 < LIMIT := by
      have hsq : p7 * p7 ≤ p7 ^ e7' := by rw [← sq]; exact Nat.pow_le_pow_right hp7.pos he2
      have : w6 * p7 * p7 ≤ w6 * p7 ^ e7' := by
        calc w6 * p7 * p7 = w6 * (p7 * p7) := by ring
          _ ≤ w6 * p7 ^ e7' := Nat.mul_le_mul_left w6 hsq
      omega
    have hlim_p6 : w6 * p6 * p6 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w6 (le_of_lt hp67)) (le_of_lt hp67)) hlim_q2
    rw [ble_false (by omega : w6 * p6 * p6 < LIMIT)] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    rw [beq_false hmod_ne0] at hok2; simp only [Bool.false_eq_true, ↓reduceIte, hq_eq] at hok2
    rw [ble_false (by omega : p6 < p7)] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    rw [ble_false (by omega : w6 * p7 * p7 < LIMIT)] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    have hp2 : p7 * p7 = p7 ^ 2 := by ring
    have hs2 : p7 ^ 2 + p7 + 1 = powSum p7 2 := by simp [powSum]; ring
    rw [hp2, hs2] at hok2
    exact checkE7PowE30_sound 20 hp7.pos hok2 e7' he2 hlim hab (fun j _ hj => hdef_prev j hj)

lemma checkE30P6_sound : ∀ (fuel : ℕ) {w5 s5 p6 k : ℕ},
    1 ≤ p6 → checkE30P6 w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) < LIMIT →
    checkW6E30 (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true
  | 0, _, _, _, _, _, h, _, _, _ => by simp [checkE30P6] at h
  | fuel + 1, w5, s5, p6, k, hp6, h, e6, hke, hlim => by
    simp only [checkE30P6] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp6 hke))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq; exact h.1
    · have hnext : checkE30P6 w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE30P6_sound fuel hp6 hnext e6 (by omega) hlim

lemma checkE30P5_sound : ∀ (fuel : ℕ) {w4 s4 k : ℕ},
    checkE30P5 w4 s4 fuel (23 ^ k) (powSum 23 k) = true →
    ∀ e5', k ≤ e5' → w4 * 23 ^ e5' * 31 * 33 < LIMIT → s4 * powSum 23 e5' < 2 * (w4 * 23 ^ e5') →
    ∀ p6 ∈ ([31, 37, 41, 43] : List ℕ), checkE30P6 (w4 * 23 ^ e5') (s4 * powSum 23 e5') p6 15 (p6 ^ 1) (powSum p6 1) = true
  | 0, _, _, _, h, _, _, _, _, _, _ => by simp [checkE30P5] at h
  | fuel + 1, w4, s4, k, h, e5', hke, hlim, hdef, p6, hp6 => by
    simp only [checkE30P5] at h
    have hlim_k : w4 * 23 ^ k * 31 * 33 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hke)))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hab_k : 2 * w4 * 23 ^ k ≤ s4 * powSum 23 k
    · obtain ⟨d, rfl⟩ : ∃ d, e5' = k + d := ⟨e5' - k, by omega⟩
      have := powSum_ge_ratio_step (w := w4) (sw := s4) (p := 23) (e := k) (by linarith) d
      omega
    · rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h
      by_cases heq : e5' = k
      · subst heq; simpa [powSum] using h.1 p6 hp6
      · have hnext : checkE30P5 w4 s4 fuel (23 ^ (k + 1)) (powSum 23 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkE30P5_sound fuel hnext e5' (by omega) hlim hdef p6 hp6

lemma checkE30P4_sound : ∀ (fuel : ℕ) {w3 s3 k : ℕ},
    checkE30P4 w3 s3 fuel (19 ^ k) (powSum 19 k) = true →
    ∀ e4, k ≤ e4 → w3 * 19 ^ e4 * 23 * 31 * 33 < LIMIT →
    checkE30P5 (w3 * 19 ^ e4) (s3 * powSum 19 e4) 15 (23 ^ 1) (powSum 23 1) = true
  | 0, _, _, _, h, _, _, _ => by simp [checkE30P4] at h
  | fuel + 1, w3, s3, k, h, e4, hke, hlim => by
    simp only [checkE30P4] at h
    have hlim_k : w3 * 19 ^ k * 23 * 31 * 33 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hke))))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e4 = k
    · subst heq; simpa [powSum] using h.1
    · have hnext : checkE30P4 w3 s3 fuel (19 ^ (k + 1)) (powSum 19 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE30P4_sound fuel hnext e4 (by omega) hlim

lemma checkE30P3_sound : ∀ (fuel : ℕ) {k : ℕ},
    checkE30P3 fuel (13 ^ k) (powSum 13 k) = true →
    ∀ e3, k ≤ e3 → 15 * 13 ^ e3 * 19 * 23 * 31 * 33 < LIMIT →
    checkE30P4 (15 * 13 ^ e3) (24 * powSum 13 e3) 15 (19 ^ 1) (powSum 19 1) = true
  | 0, _, h, _, _, _ => by simp [checkE30P3] at h
  | fuel + 1, k, h, e3, hke, hlim => by
    simp only [checkE30P3] at h
    have hlim_k : 15 * 13 ^ k * 19 * 23 * 31 * 33 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_right (by decide) hke)))))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3 = k
    · subst heq; simpa [powSum] using h.1
    · have hnext : checkE30P3 fuel (13 ^ (k + 1)) (powSum 13 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE30P3_sound fuel hnext e3 (by omega) hlim

lemma h3_e30_ne30 {e3 e4 e5' p6 e6 p7 e7' : ℕ}
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp67 : p6 < p7)
    (hp6_mem : p6 ∈ ([31, 37, 41, 43] : List ℕ))
    (hlim : 3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' * p6 ^ e6 * p7 ^ e7' < LIMIT)
    (hdef5 : 4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum 23 e5' <
      2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5'))
    (hdef6 : 4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum 23 e5' * powSum p6 e6 <
      2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' * p6 ^ e6))
    (hab : 2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' * p6 ^ e6 * p7 ^ e7') <
      4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum 23 e5' * powSum p6 e6 * powSum p7 e7')
    (hdef_prev : ∀ j, j < e7' →
      4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum 23 e5' * powSum p6 e6 * powSum p7 j <
      2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' * p6 ^ e6 * p7 ^ j)) :
    4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum 23 e5' * powSum p6 e6 * powSum p7 e7' -
      2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' * p6 ^ e6 * p7 ^ e7') ≠ 30 := by
  have hp6_31 : 31 ≤ p6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6_mem
    rcases hp6_mem with rfl | rfl | rfl | rfl <;> omega
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have h67 : p6 + 2 ≤ p7 := by omega
  have h15 : 3 * 5 ^ 1 = 15 := by decide
  have h24 : 4 * powSum 5 1 = 24 := by decide
  rw [h15] at hlim hdef5 hdef6 hab hdef_prev ⊢
  rw [h24] at hdef5 hdef6 hab hdef_prev ⊢
  have hlim6 : 15 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' * p6 ^ e6 * (p6 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans h67 (Nat.le_self_pow (by omega) p7))) hlim
  have hlim5 : 15 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' * 31 * 33 < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hp6_31 (Nat.le_self_pow (by omega) p6))) (by omega)) hlim6
  have hlim4 : 15 * 13 ^ e3 * 19 ^ e4 * 23 * 31 * 33 < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 23)))) hlim5
  have hlim3 : 15 * 13 ^ e3 * 19 * 23 * 31 * 33 < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 19))))) hlim4
  have hstart : checkE30P3 15 (13 ^ 1) (powSum 13 1) = true := by simpa [powSum] using ok_h3_e30
  have h4 := checkE30P3_sound 15 hstart e3 he3 hlim3
  have h5 := checkE30P4_sound 15 h4 e4 he4 hlim4
  have h6 := checkE30P5_sound 15 h5 e5' he5' hlim5 hdef5 p6 hp6_mem
  have hw6 := checkE30P6_sound 15 hp6.pos h6 e6 he6 hlim6
  have hs6_ge : 30 ≤ 24 * powSum 13 e3 * powSum 19 e4 * powSum 23 e5' * powSum p6 e6 := by
    have h1 : 1 ≤ powSum 13 e3 := powSum_pos 13 e3
    have h2 : 1 ≤ powSum 19 e4 := powSum_pos 19 e4
    have h3 : 1 ≤ powSum 23 e5' := powSum_pos 23 e5'
    have h4 : 2 ≤ powSum p6 e6 := by cases e6 with | zero => omega | succ k => simp [powSum]; nlinarith [powSum_pos p6 k]
    have : 24 * 1 * 1 * 1 * 2 ≤ 24 * powSum 13 e3 * powSum 19 e4 * powSum 23 e5' * powSum p6 e6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 24 h1) h2) h3) h4
    omega
  exact checkW6E30_sound hp7 hp67 he7' hs6_ge hdef6 hlim hab hdef_prev hw6

/- ## Section 4: Kernel verification ruling out `E ∈ {2, 10, 14, 22, 50}` when `2 ≤ e5 ∧ 3 ∤ sigma 1 n` -/

def ilog2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if Nat.ble n 1 then 0 else 1 + ilog2Aux fuel (n / 2)

def ilog2 (n : ℕ) : ℕ := ilog2Aux 64 n

def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    if Nat.beq x 0 then 0
    else
      let x' := (x + n / x) / 2
      if Nat.ble x x' then x else isqrtAux n fuel x'

def isqrtCeil (n : ℕ) : ℕ :=
  if Nat.beq n 0 then 0
  else isqrtAux n 16 (1 <<< (ilog2 n / 2 + 1)) + 1

def checkE7Pow (w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7 =>
    if Nat.ble LIMIT (w6 * pe7) then true
    else if Nat.blt (2 * w6 * pe7) (s6 * s7) then
      let E := s6 * s7 - 2 * w6 * pe7
      !(Nat.beq E 2) && !(Nat.beq E 10) && !(Nat.beq E 14) && !(Nat.beq E 22) && !(Nat.beq E 50)
    else checkE7Pow w6 s6 p7 fuel (pe7 * p7) (s7 * p7 + 1)

def checkW6 (w6 s6 p6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let ok1 :=
      if Nat.ble 50 d6 then
        let r := (s6 - 2) % d6
        !(Nat.beq r 0) && !(Nat.beq r 8) && !(Nat.beq r 12) && !(Nat.beq r 20) && !(Nat.beq r 48)
      else
        !(Nat.beq ((s6 - 2) % d6) 0) && !(Nat.beq ((s6 - 10) % d6) 0) &&
        !(Nat.beq ((s6 - 14) % d6) 0) && !(Nat.beq ((s6 - 22) % d6) 0) &&
        !(Nat.beq ((s6 - 50) % d6) 0)
    let ok2 :=
      if Nat.ble LIMIT (w6 * p6 * p6) then true
      else if Nat.beq ((2 * w6) % d6) 0 then true
      else
        let q := (2 * w6) / d6
        if Nat.ble q p6 then true
        else if Nat.ble LIMIT (w6 * q * q) then true
        else checkE7Pow w6 s6 q 20 (q * q) (q * q + q + 1)
    ok1 && ok2

def MOD210_E1_3 : List ℕ :=
  [1, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 121, 127, 139, 151, 157, 163, 169, 181, 187, 193, 199]

def MOD30_E2 : List ℕ := [11, 17, 23, 29]

def MOD30_ODD : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]

def P4_11 : List ℕ := [13, 17, 19, 23, 29, 31, 37, 41]
def P4_13 : List ℕ := [17, 19, 23, 29, 31]
def P4_17 : List ℕ := [19, 23]
def P4_19 : List ℕ := [23]

def checkP6E1Block (w5 s5 lo hi base : ℕ) : Bool :=
  if Nat.blt hi base then true
  else
    MOD210_E1_3.all fun r =>
      let p6 := base + r
      if Nat.blt p6 lo || Nat.blt hi p6 then true
      else if Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 ||
              (Nat.blt 19 p6 && Nat.beq (p6 % 19) 0) then true
      else if Nat.ble LIMIT (w5 * p6 * (p6 + 2)) then true
      else checkW6 (w5 * p6) (s5 * (p6 + 1)) p6

def checkP6E1Tree (w5 s5 lo hi startB : ℕ) : ℕ → ℕ → Bool
  | 0, b => checkP6E1Block w5 s5 lo hi (startB + 210 * b)
  | d + 1, b =>
    if Nat.blt hi (startB + 210 * b) then true
    else checkP6E1Tree w5 s5 lo hi startB d b &&
         checkP6E1Tree w5 s5 lo hi startB d (b + (1 <<< d))

def checkP6E2Block (w5 s5 lo hi base : ℕ) : Bool :=
  if Nat.blt hi base then true
  else
    MOD30_E2.all fun r =>
      let p6 := base + r
      if Nat.blt p6 lo || Nat.blt hi p6 then true
      else if Nat.beq (p6 % 7) 0 || Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 ||
              Nat.beq (p6 % 17) 0 || (Nat.blt 19 p6 && Nat.beq (p6 % 19) 0) then true
      else if Nat.ble LIMIT (w5 * p6 * p6 * (p6 + 2)) then true
      else checkW6 (w5 * p6 * p6) (s5 * (p6 * p6 + p6 + 1)) p6

def checkP6E2Tree (w5 s5 lo hi startB : ℕ) : ℕ → ℕ → Bool
  | 0, b => checkP6E2Block w5 s5 lo hi (startB + 30 * b)
  | d + 1, b =>
    if Nat.blt hi (startB + 30 * b) then true
    else checkP6E2Tree w5 s5 lo hi startB d b &&
         checkP6E2Tree w5 s5 lo hi startB d (b + (1 <<< d))

def checkP6E3Pow (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6 =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2)) then true
    else
      let ok :=
        if Nat.beq (s6 % 3) 0 then true
        else checkW6 (w5 * pe6) (s5 * s6) p6
      ok && checkP6E3Pow w5 s5 p6 fuel (pe6 * p6) (s6 * p6 + 1)

def checkP6E3Tree (w5 s5 lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, i =>
    let p6 := lo + 2 * i
    if Nat.blt hi p6 then true
    else if Nat.beq (p6 % 3) 0 || Nat.beq (p6 % 5) 0 || Nat.beq (p6 % 7) 0 ||
            Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 ||
            (Nat.blt 19 p6 && Nat.beq (p6 % 19) 0) then true
    else if Nat.ble LIMIT (w5 * p6 * p6 * p6 * (p6 + 2)) then true
    else checkP6E3Pow w5 s5 p6 20 (p6 * p6 * p6) (p6 * p6 * p6 + p6 * p6 + p6 + 1)
  | d + 1, i =>
    if Nat.blt hi (lo + 2 * i) then true
    else checkP6E3Tree w5 s5 lo hi d i &&
         checkP6E3Tree w5 s5 lo hi d (i + (1 <<< d))

def checkW5 (w5 s5 p5 : ℕ) : Bool :=
  if Nat.ble (2 * w5) s5 then true
  else if Nat.ble LIMIT (w5 * (p5 + 2) * (p5 + 4)) then true
  else
    let d5 := 2 * w5 - s5
    let lim1 := LIMIT / w5 + 1
    let sq1 := isqrtCeil lim1
    let ub1 := min ((2 * s5) / d5 + 1) sq1
    let lo1 := max (p5 + 2) (s5 / d5 + 1)
    let startB1 := (lo1 / 210) * 210
    let ok1 :=
      Nat.ble lim1 (sq1 * sq1) &&
      (if Nat.blt ub1 lo1 then true
       else if Nat.ble LIMIT (w5 * lo1 * (lo1 + 2)) then true
       else
         let cnt1 := (ub1 - startB1) / 210 + 1
         let dep1 := ilog2 cnt1 + 1
         Nat.blt ub1 (startB1 + 210 * (1 <<< dep1)) &&
         checkP6E1Tree w5 s5 lo1 ub1 startB1 dep1 0)
    let startB2 := (lo1 / 30) * 30
    let ok2 :=
      if Nat.ble LIMIT (w5 * lo1 * lo1 * (lo1 + 2)) then true
      else
        let lim2 := LIMIT / (w5 * lo1) + 1
        let sq2 := isqrtCeil lim2
        let ub2 := min ub1 sq2
        Nat.ble lim2 (sq2 * sq2) &&
        (if Nat.blt ub2 lo1 then true
         else
           let cnt2 := (ub2 - startB2) / 30 + 1
           let dep2 := ilog2 cnt2 + 1
           Nat.blt ub2 (startB2 + 30 * (1 <<< dep2)) &&
           checkP6E2Tree w5 s5 lo1 ub2 startB2 dep2 0)
    let lo3 := if Nat.beq (lo1 % 2) 0 then lo1 + 1 else lo1
    let ok3 :=
      if Nat.ble LIMIT (w5 * lo3 * lo3 * lo3 * (lo3 + 2)) then true
      else
        let lim3 := LIMIT / (w5 * lo3 * lo3) + 1
        let sq3 := isqrtCeil lim3
        let ub3 := min ub1 sq3
        Nat.ble lim3 (sq3 * sq3) &&
        (if Nat.blt ub3 lo3 then true
         else
           let cnt3 := (ub3 - lo3) / 2 + 1
           let dep3 := ilog2 cnt3 + 1
           Nat.blt ub3 (lo3 + 2 * (1 <<< dep3)) &&
           checkP6E3Tree w5 s5 lo3 ub3 dep3 0)
    ok1 && ok2 && ok3

def checkP5Pow (w4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * (p5 + 2) * (p5 + 4)) then true
    else
      let ok :=
        if Nat.beq (s5p % 3) 0 then true
        else checkW5 (w4 * pe5) (s4 * s5p) p5
      ok && checkP5Pow w4 s4 p5 fuel (pe5 * p5) (s5p * p5 + 1)

def checkP5Block (w4 s4 lo5 hi5 base : ℕ) : Bool :=
  if Nat.blt hi5 base then true
  else
    MOD30_ODD.all fun r =>
      let p5 := base + r
      if Nat.blt p5 lo5 || Nat.blt hi5 p5 then true
      else if Nat.beq (p5 % 7) 0 then true
      else if (Nat.blt 11 p5 && Nat.beq (p5 % 11) 0) ||
              (Nat.blt 13 p5 && Nat.beq (p5 % 13) 0) ||
              (Nat.blt 17 p5 && Nat.beq (p5 % 17) 0) ||
              (Nat.blt 19 p5 && Nat.beq (p5 % 19) 0) then true
      else if Nat.beq (s4 % p5) 0 then true
      else if Nat.ble LIMIT (w4 * p5 * (p5 + 2) * (p5 + 4)) then true
      else if Nat.ble (s4 * p5 * (p5 + 2) * (p5 + 4)) (2 * w4 * (p5 - 1) * (p5 + 1) * (p5 + 3)) then true
      else checkP5Pow w4 s4 p5 20 p5 (p5 + 1)

def checkP5Tree (w4 s4 lo5 hi5 startB : ℕ) : ℕ → ℕ → Bool
  | 0, b => checkP5Block w4 s4 lo5 hi5 (startB + 30 * b)
  | d + 1, b =>
    if Nat.blt hi5 (startB + 30 * b) then true
    else checkP5Tree w4 s4 lo5 hi5 startB d b &&
         checkP5Tree w4 s4 lo5 hi5 startB d (b + (1 <<< d))

def checkW4 (w4 s4 p4 : ℕ) : Bool :=
  if Nat.ble (2 * w4) s4 then true
  else if Nat.ble LIMIT (w4 * (p4 + 2) * (p4 + 4) * (p4 + 6)) then true
  else
    let d4 := 2 * w4 - s4
    let ub5 := (3 * s4) / d4 + 1
    let lo5 := max (p4 + 2) (s4 / d4 + 1)
    let startB := (lo5 / 30) * 30
    if Nat.blt ub5 lo5 then true
    else
      let cnt := (ub5 - startB) / 30 + 1
      let dep := ilog2 cnt + 1
      Nat.blt ub5 (startB + 30 * (1 <<< dep)) &&
      checkP5Tree w4 s4 lo5 ub5 startB dep 0

def checkP4Pow (w3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * (p4 + 2) * (p4 + 4) * (p4 + 6)) then true
    else
      let ok :=
        if Nat.beq (s4p % 3) 0 then true
        else checkW4 (w3 * pe4) (s3 * s4p) p4
      ok && checkP4Pow w3 s3 p4 fuel (pe4 * p4) (s4p * p4 + 1)

def checkW3 (w3 s3 : ℕ) (p4s : List ℕ) : Bool :=
  p4s.all fun p4 =>
    if Nat.beq (s3 % p4) 0 then true
    else checkP4Pow w3 s3 p4 20 p4 (p4 + 1)

def checkP3Pow (w2 s2 p3 : ℕ) (p4s : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, s3p =>
    if Nat.ble LIMIT (w2 * pe3 * (p3 + 2) * (p3 + 4) * (p3 + 6) * (p3 + 8)) then true
    else
      let ok :=
        if Nat.beq (s3p % 3) 0 then true
        else checkW3 (w2 * pe3) (s2 * s3p) p4s
      ok && checkP3Pow w2 s2 p3 p4s fuel (pe3 * p3) (s3p * p3 + 1)

def checkW2All (w2 s2 : ℕ) : Bool :=
  checkP3Pow w2 s2 11 P4_11 20 11 12 &&
  checkP3Pow w2 s2 13 P4_13 20 13 14 &&
  checkP3Pow w2 s2 17 P4_17 20 17 18 &&
  checkP3Pow w2 s2 19 P4_19 20 19 20

def checkE5Loop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5 =>
    if Nat.ble LIMIT (3 * pe5 * 11 * 13 * 15 * 17 * 19) then true
    else checkW2All (3 * pe5) (4 * s5) &&
         checkE5Loop fuel (pe5 * 25) (s5 * 25 + 6)

theorem ok_h3_e_5_2_p11 : checkP3Pow (3 * 5 ^ 2) (4 * 31) 11 P4_11 20 11 12 = true := by decide +kernel
theorem ok_h3_e_5_2_other :
    (checkP3Pow (3 * 5 ^ 2) (4 * 31) 13 P4_13 20 13 14 &&
     checkP3Pow (3 * 5 ^ 2) (4 * 31) 17 P4_17 20 17 18 &&
     checkP3Pow (3 * 5 ^ 2) (4 * 31) 19 P4_19 20 19 20) = true := by decide +kernel
theorem ok_h3_e_5_4_p11 : checkP3Pow (3 * 5 ^ 4) (4 * 781) 11 P4_11 20 11 12 = true := by decide +kernel
theorem ok_h3_e_5_4_other :
    (checkP3Pow (3 * 5 ^ 4) (4 * 781) 13 P4_13 20 13 14 &&
     checkP3Pow (3 * 5 ^ 4) (4 * 781) 17 P4_17 20 17 18 &&
     checkP3Pow (3 * 5 ^ 4) (4 * 781) 19 P4_19 20 19 20) = true := by decide +kernel
theorem ok_h3_e_5_6 : checkW2All (3 * 5 ^ 6) (4 * powSum 5 6) = true := by decide +kernel
theorem ok_h3_e_5_ge8 : checkE5Loop 12 (5 ^ (2 * 4)) (powSum 5 (2 * 4)) = true := by decide +kernel

/- ### Soundness lemmas for Section 4 -/

def NotSmallE (E : ℕ) : Prop := E ≠ 2 ∧ E ≠ 10 ∧ E ≠ 14 ∧ E ≠ 22 ∧ E ≠ 50

lemma checkE7Pow_sound : ∀ (fuel : ℕ) {w6 s6 p7 k : ℕ},
    1 ≤ p7 → checkE7Pow w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7', k ≤ e7' → w6 * p7 ^ e7' < LIMIT →
    2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7' →
    (∀ j, k ≤ j → j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j)) →
    NotSmallE (s6 * powSum p7 e7' - 2 * (w6 * p7 ^ e7'))
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkE7Pow] at h
  | fuel + 1, w6, s6, p7, k, hp7, h, e7', hke, hlim, hab, hdef_prev => by
    simp only [checkE7Pow] at h
    have hlim_k : w6 * p7 ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke)) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e7' = k
    · subst heq
      have hlt : Nat.blt (2 * w6 * p7 ^ e7') (s6 * powSum p7 e7') = true := by
        rw [Nat.blt_eq]; linarith
      rw [hlt] at h; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      have heq_mul : 2 * w6 * p7 ^ e7' = 2 * (w6 * p7 ^ e7') := by ring
      rw [heq_mul] at h
      obtain ⟨⟨⟨⟨h2, h10⟩, h14⟩, h22⟩, h50⟩ := h
      exact ⟨fun he => by rw [he] at h2; exact absurd h2 (by decide),
             fun he => by rw [he] at h10; exact absurd h10 (by decide),
             fun he => by rw [he] at h14; exact absurd h14 (by decide),
             fun he => by rw [he] at h22; exact absurd h22 (by decide),
             fun he => by rw [he] at h50; exact absurd h50 (by decide)⟩
    · have hdef_k := hdef_prev k le_rfl (by omega)
      rw [blt_false (by linarith)] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE7Pow w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE7Pow_sound fuel hp7 hnext e7' (by omega) hlim hab
        (fun j hj1 hj2 => hdef_prev j (by omega) hj2)

lemma checkW6_sound {w6 s6 p6 p7 e7' : ℕ}
    (hp7 : p7.Prime) (hp67 : p6 < p7) (he7' : 1 ≤ e7') (hs6_ge50 : 50 ≤ s6)
    (hdef6 : s6 < 2 * w6) (hlim : w6 * p7 ^ e7' < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7')
    (hdef_prev : ∀ j, j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j))
    (hchk : checkW6 w6 s6 p6 = true) :
    NotSmallE (s6 * powSum p7 e7' - 2 * (w6 * p7 ^ e7')) := by
  simp only [checkW6] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hok1, hok2⟩ := hchk
  set d6 := 2 * w6 - s6
  have hd6_pos : 0 < d6 := by omega
  by_cases he1 : e7' = 1
  · subst he1
    have hp1 : powSum p7 1 = p7 + 1 := by simp [powSum]
    rw [pow_one, hp1] at hab ⊢
    have hE : s6 * (p7 + 1) - 2 * (w6 * p7) = s6 - d6 * p7 := by
      have hw : 2 * w6 = s6 + d6 := by omega
      have : s6 * (p7 + 1) = s6 * p7 + s6 := by ring
      have : 2 * (w6 * p7) = s6 * p7 + d6 * p7 := by nlinarith
      omega
    rw [hE]
    have hdp_lt : d6 * p7 < s6 := by
      have hw : 2 * w6 = s6 + d6 := by omega
      nlinarith
    have hmod_ne : (s6 - 2) % d6 ≠ 0 ∧ (s6 - 10) % d6 ≠ 0 ∧ (s6 - 14) % d6 ≠ 0 ∧
        (s6 - 22) % d6 ≠ 0 ∧ (s6 - 50) % d6 ≠ 0 := by
      by_cases h50 : 50 ≤ d6
      · rw [Nat.ble_eq.mpr h50] at hok1
        simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hok1
        obtain ⟨⟨⟨⟨h0, h8⟩, h12⟩, h20⟩, h48⟩ := hok1
        have hshift : ∀ E c, E ≤ 50 → c < d6 → s6 - 2 = (s6 - E) + c →
            Nat.beq ((s6 - 2) % d6) c = false → (s6 - E) % d6 ≠ 0 := by
          intro E c _ hc heq hne hm0
          have hr : (s6 - 2) % d6 = c := by
            rw [heq, Nat.add_mod, hm0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]
          rw [hr] at hne; exact absurd hne (by simp)
        exact ⟨fun hm0 => by rw [hm0] at h0; exact absurd h0 (by decide),
          hshift 10 8 (by omega) (by omega) (by omega) h8,
          hshift 14 12 (by omega) (by omega) (by omega) h12,
          hshift 22 20 (by omega) (by omega) (by omega) h20,
          hshift 50 48 (by omega) (by omega) (by omega) h48⟩
      · rw [ble_false (by omega)] at hok1
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hok1
        obtain ⟨⟨⟨⟨h2, h10⟩, h14⟩, h22⟩, h50'⟩ := hok1
        exact ⟨fun hm => by rw [hm] at h2; exact absurd h2 (by decide),
               fun hm => by rw [hm] at h10; exact absurd h10 (by decide),
               fun hm => by rw [hm] at h14; exact absurd h14 (by decide),
               fun hm => by rw [hm] at h22; exact absurd h22 (by decide),
               fun hm => by rw [hm] at h50'; exact absurd h50' (by decide)⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hmod_ne.1 (by rw [show s6 - 2 = d6 * p7 by omega]; exact Nat.mul_mod_right d6 p7)
    · intro h; exact hmod_ne.2.1 (by rw [show s6 - 10 = d6 * p7 by omega]; exact Nat.mul_mod_right d6 p7)
    · intro h; exact hmod_ne.2.2.1 (by rw [show s6 - 14 = d6 * p7 by omega]; exact Nat.mul_mod_right d6 p7)
    · intro h; exact hmod_ne.2.2.2.1 (by rw [show s6 - 22 = d6 * p7 by omega]; exact Nat.mul_mod_right d6 p7)
    · intro h; exact hmod_ne.2.2.2.2 (by rw [show s6 - 50 = d6 * p7 by omega]; exact Nat.mul_mod_right d6 p7)
  · have he2 : 2 ≤ e7' := by omega
    have huq : d6 * p7 < 2 * w6 ∧ 2 * w6 < d6 * (p7 + 1) :=
      unique_q_bounds hp7 he2 hdef6 hab (hdef_prev (e7' - 1) (by omega))
    have hmod_ne0 : (2 * w6) % d6 ≠ 0 := by
      intro h0
      have hdiv := Nat.div_add_mod (2 * w6) d6; rw [h0, add_zero] at hdiv
      have := Nat.lt_of_mul_lt_mul_left (show d6 * p7 < d6 * (2 * w6 / d6) by omega)
      have := Nat.lt_of_mul_lt_mul_left (show d6 * (2 * w6 / d6) < d6 * (p7 + 1) by omega)
      omega
    have hq_eq : (2 * w6) / d6 = p7 := by
      have hdiv := Nat.div_add_mod (2 * w6) d6
      have hmr := Nat.mod_lt (2 * w6) hd6_pos
      have h1 : d6 * p7 < d6 * ((2 * w6) / d6 + 1) := by
        have : d6 * ((2 * w6) / d6 + 1) = d6 * ((2 * w6) / d6) + d6 := by ring
        omega
      have h2 : d6 * ((2 * w6) / d6) < d6 * (p7 + 1) := by omega
      have := Nat.lt_of_mul_lt_mul_left h1; have := Nat.lt_of_mul_lt_mul_left h2; omega
    have hlim_q2 : w6 * p7 * p7 < LIMIT := by
      have hsq : p7 * p7 ≤ p7 ^ e7' := by rw [← sq]; exact Nat.pow_le_pow_right hp7.pos he2
      have : w6 * p7 * p7 ≤ w6 * p7 ^ e7' := by
        calc w6 * p7 * p7 = w6 * (p7 * p7) := by ring
          _ ≤ w6 * p7 ^ e7' := Nat.mul_le_mul_left w6 hsq
      omega
    have hlim_p6 : w6 * p6 * p6 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w6 (le_of_lt hp67)) (le_of_lt hp67)) hlim_q2
    rw [ble_false (by omega : w6 * p6 * p6 < LIMIT)] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    rw [beq_false hmod_ne0] at hok2; simp only [Bool.false_eq_true, ↓reduceIte, hq_eq] at hok2
    rw [ble_false (by omega : p6 < p7)] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    rw [ble_false (by omega : w6 * p7 * p7 < LIMIT)] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    have hp2 : p7 * p7 = p7 ^ 2 := by ring
    have hs2 : p7 ^ 2 + p7 + 1 = powSum p7 2 := by simp [powSum]; ring
    rw [hp2, hs2] at hok2
    exact checkE7Pow_sound 20 hp7.pos hok2 e7' he2 hlim hab (fun j _ hj => hdef_prev j hj)

lemma checkP6E1Tree_sound : ∀ (d b : ℕ) {w5 s5 lo hi startB : ℕ},
    checkP6E1Tree w5 s5 lo hi startB d b = true →
    ∀ j, b ≤ j → j < b + 2 ^ d →
    checkP6E1Block w5 s5 lo hi (startB + 210 * j) = true
  | 0, b, _, _, _, _, _, h, j, hj1, hj2 => by
    have : j = b := by omega
    subst this; exact h
  | d + 1, b, w5, s5, lo, hi, startB, h, j, hj1, hj2 => by
    simp only [checkP6E1Tree] at h
    by_cases hgt : hi < startB + 210 * b
    · simp only [checkP6E1Block]; rw [Nat.blt_eq.mpr (by nlinarith)]; rfl
    · rw [blt_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
      by_cases hmid : j < b + 2 ^ d
      · exact checkP6E1Tree_sound d b h.1 j hj1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        exact checkP6E1Tree_sound d (b + 2 ^ d) h.2 j (by omega) (by omega)

lemma checkP6E2Tree_sound : ∀ (d b : ℕ) {w5 s5 lo hi startB : ℕ},
    checkP6E2Tree w5 s5 lo hi startB d b = true →
    ∀ j, b ≤ j → j < b + 2 ^ d →
    checkP6E2Block w5 s5 lo hi (startB + 30 * j) = true
  | 0, b, _, _, _, _, _, h, j, hj1, hj2 => by
    have : j = b := by omega
    subst this; exact h
  | d + 1, b, w5, s5, lo, hi, startB, h, j, hj1, hj2 => by
    simp only [checkP6E2Tree] at h
    by_cases hgt : hi < startB + 30 * b
    · simp only [checkP6E2Block]; rw [Nat.blt_eq.mpr (by nlinarith)]; rfl
    · rw [blt_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
      by_cases hmid : j < b + 2 ^ d
      · exact checkP6E2Tree_sound d b h.1 j hj1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        exact checkP6E2Tree_sound d (b + 2 ^ d) h.2 j (by omega) (by omega)

lemma checkP6E3Pow_sound : ∀ (fuel : ℕ) {w5 s5 p6 k : ℕ},
    1 ≤ p6 → checkP6E3Pow w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) < LIMIT → powSum p6 e6 % 3 ≠ 0 →
    checkW6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkP6E3Pow] at h
  | fuel + 1, w5, s5, p6, k, hp6, h, e6, hke, hlim, hm3 => by
    simp only [checkP6E3Pow] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp6 hke))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq
      have h1 := h.1; rw [beq_false hm3] at h1; simpa using h1
    · have hnext : checkP6E3Pow w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6E3Pow_sound fuel hp6 hnext e6 (by omega) hlim hm3

lemma checkP6E3Tree_sound : ∀ (d i : ℕ) {w5 s5 lo hi : ℕ},
    checkP6E3Tree w5 s5 lo hi d i = true →
    ∀ j, i ≤ j → j < i + 2 ^ d →
    let p6 := lo + 2 * j
    p6 ≤ hi → p6 % 3 ≠ 0 → p6 % 5 ≠ 0 → p6 % 7 ≠ 0 → p6 % 11 ≠ 0 →
    p6 % 13 ≠ 0 → p6 % 17 ≠ 0 → (19 < p6 → p6 % 19 ≠ 0) →
    w5 * p6 * p6 * p6 * (p6 + 2) < LIMIT →
    checkP6E3Pow w5 s5 p6 20 (p6 ^ 3) (powSum p6 3) = true
  | 0, i, w5, s5, lo, hi, h, j, hj1, hj2, hhi, h3, h5, h7, h11, h13, h17, h19, hlim => by
    have : j = i := by omega
    subst this; simp only [checkP6E3Tree] at h
    set p6 := lo + 2 * j
    have hb19 : (Nat.blt 19 p6 && Nat.beq (p6 % 19) 0) = false := by
      by_cases hgt : 19 < p6
      · rw [beq_false (h19 hgt)]; simp
      · rw [blt_false (by omega)]; rfl
    have hb2 : (Nat.beq (p6 % 3) 0 || Nat.beq (p6 % 5) 0 || Nat.beq (p6 % 7) 0 ||
        Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 ||
        (Nat.blt 19 p6 && Nat.beq (p6 % 19) 0)) = false := by
      rw [beq_false h3, beq_false h5, beq_false h7, beq_false h11,
        beq_false h13, beq_false h17, hb19]; rfl
    rw [blt_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hp3 : p6 * p6 * p6 = p6 ^ 3 := by ring
    have hs3 : p6 ^ 3 + p6 * p6 + p6 + 1 = powSum p6 3 := by simp [powSum]; ring
    rw [hp3, hs3] at h; exact h
  | d + 1, i, w5, s5, lo, hi, h, j, hj1, hj2, hhi, h3, h5, h7, h11, h13, h17, h19, hlim => by
    simp only [checkP6E3Tree] at h
    rw [blt_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
    by_cases hmid : j < i + 2 ^ d
    · exact checkP6E3Tree_sound d i h.1 j hj1 hmid hhi h3 h5 h7 h11 h13 h17 h19 hlim
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      exact checkP6E3Tree_sound d (i + 2 ^ d) h.2 j (by omega) (by omega) hhi h3 h5 h7 h11 h13 h17 h19 hlim

lemma mem_mod210_e1_3 {r : ℕ} (hr : r < 210)
    (h2 : r % 2 ≠ 0) (h3 : (r + 1) % 3 ≠ 0) (h3' : r % 3 ≠ 0)
    (h5' : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    r ∈ MOD210_E1_3 := by
  interval_cases r <;> first | decide | omega

lemma mem_mod30_e2 {r : ℕ} (hr : r < 30)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h3q : (r * r + r + 1) % 3 ≠ 0) (h5 : r % 5 ≠ 0) :
    r ∈ MOD30_E2 := by
  interval_cases r <;> first | decide | omega

lemma mem_mod30_odd {r : ℕ} (hr : r < 30)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) :
    r ∈ MOD30_ODD := by
  interval_cases r <;> first | decide | omega

lemma mem_mod210_e1_3_of_nat {p : ℕ}
    (h2 : p % 2 ≠ 0) (h3 : (p + 1) % 3 ≠ 0) (h3' : p % 3 ≠ 0)
    (h5' : p % 5 ≠ 0) (h7 : p % 7 ≠ 0) :
    p % 210 ∈ MOD210_E1_3 :=
  mem_mod210_e1_3 (Nat.mod_lt p (by decide)) (by omega) (by omega) (by omega) (by omega) (by omega)

lemma mem_mod30_e2_of_nat {p : ℕ}
    (h2 : p % 2 ≠ 0) (h3 : p % 3 ≠ 0) (h3q : (p * p + p + 1) % 3 ≠ 0) (h5 : p % 5 ≠ 0) :
    p % 30 ∈ MOD30_E2 := by
  refine mem_mod30_e2 (Nat.mod_lt p (by decide)) (by omega) (by omega) ?_ (by omega)
  intro h0; apply h3q
  have h1 : (p * p + p + 1) % 3 = ((p % 3) * (p % 3) + p % 3 + 1) % 3 := by simp [Nat.add_mod, Nat.mul_mod]
  have h2' : ((p % 30) * (p % 30) + p % 30 + 1) % 3 =
      (((p % 30) % 3) * ((p % 30) % 3) + (p % 30) % 3 + 1) % 3 := by simp [Nat.add_mod, Nat.mul_mod]
  have h3p : p % 3 = (p % 30) % 3 := by omega
  rw [h1, h3p, ← h2']; exact h0

lemma mem_mod30_odd_of_nat {p : ℕ}
    (h2 : p % 2 ≠ 0) (h3 : p % 3 ≠ 0) (h5 : p % 5 ≠ 0) :
    p % 30 ∈ MOD30_ODD :=
  mem_mod30_odd (Nat.mod_lt p (by decide)) (by omega) (by omega) (by omega)

lemma prime_ge19_mods {p : ℕ} (hp : p.Prime) (hge : 19 ≤ p) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧
    p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧ p % 17 ≠ 0 ∧ (19 < p → p % 19 ≠ 0) := by
  have hnot : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := fun q hq hlt h0 => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h0); omega
  exact ⟨hnot 2 (by decide) (by omega), hnot 3 Nat.prime_three (by omega),
    hnot 5 Nat.prime_five (by omega), hnot 7 (by decide) (by omega),
    hnot 11 (by decide) (by omega), hnot 13 (by decide) (by omega),
    hnot 17 (by decide) (by omega), fun hlt => hnot 19 (by decide) hlt⟩

lemma checkW5_sound {w5 s5 p5 p6 e6 p7 e7' : ℕ}
    (hp5 : p5.Prime) (hp5_ge : 17 ≤ p5) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp56 : p5 < p6) (hp67 : p6 < p7) (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hdef5 : s5 < 2 * w5) (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7' < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7') < s5 * powSum p6 e6 * powSum p7 e7')
    (hm3 : powSum p6 e6 % 3 ≠ 0)
    (hchk : checkW5 w5 s5 p5 = true) :
    checkW6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true := by
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hodd56 : p5 + 2 ≤ p6 := by omega
  have hodd67 : p6 + 2 ≤ p7 := by omega
  have hp6_mods := prime_ge19_mods hp6 (by omega)
  have hlim_5 : w5 * (p5 + 2) * (p5 + 4) < LIMIT := by
    have h1 : p5 + 2 ≤ p6 ^ e6 := le_trans hodd56 (Nat.le_self_pow (by omega) p6)
    have h2 : p5 + 4 ≤ p7 ^ e7' := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
    have h3 : w5 * (p5 + 2) * (p5 + 4) ≤ w5 * p6 ^ e6 * p7 ^ e7' :=
      Nat.mul_le_mul (Nat.mul_le_mul_left w5 h1) h2
    omega
  simp only [checkW5] at hchk
  rw [ble_false (by omega : s5 < 2 * w5)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [ble_false (by omega : w5 * (p5 + 2) * (p5 + 4) < LIMIT)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨⟨hok1, hok2⟩, hok3⟩ := hchk
  set d5 := 2 * w5 - s5
  have hd5_pos : 0 < d5 := by omega
  have hlo1_le : max (p5 + 2) (s5 / d5 + 1) ≤ p6 := by
    have hlow : s5 < d5 * p6 := deficient_lower_p hp6.pos he6 hdef5 hdef6
    have hdiv := Nat.div_add_mod s5 d5
    have hmr := Nat.mod_lt s5 hd5_pos
    have := Nat.lt_of_mul_lt_mul_left (show d5 * (s5 / d5) < d5 * p6 by omega)
    omega
  have hab2 := ab_tail2 hp6.one_lt hp7.one_lt (by omega : 1 < p6) (by omega : 1 < p6 + 2) le_rfl hodd67 hab
  have hd5_ub : d5 * (p6 - 1) < 2 * s5 := d_bound_tail2 hdef5 (by omega : 3 ≤ p6) hab2
  have hp6_le_d5 : p6 ≤ (2 * s5) / d5 + 1 := by
    have hdiv := Nat.div_add_mod (2 * s5) d5
    have hmr := Nat.mod_lt (2 * s5) hd5_pos
    have h1 : d5 * (p6 - 1) < d5 * ((2 * s5) / d5 + 1) := by
      have : d5 * ((2 * s5) / d5 + 1) = d5 * ((2 * s5) / d5) + d5 := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left h1; omega
  set lim1 := LIMIT / w5 + 1
  set sq1 := isqrtCeil lim1
  set ub1 := min ((2 * s5) / d5 + 1) sq1
  set lo1 := max (p5 + 2) (s5 / d5 + 1)
  have hw5_pos : 0 < w5 := by omega
  have hp6_sq_lt : p6 * p6 < lim1 := by
    have h1 : w5 * (p6 * p6) < LIMIT := by
      have h6p : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
      have h7p : p6 ≤ p7 ^ e7' := le_trans (le_of_lt hp67) (Nat.le_self_pow (by omega) p7)
      have : w5 * (p6 * p6) ≤ w5 * p6 ^ e6 * p7 ^ e7' := by
        calc w5 * (p6 * p6) = w5 * p6 * p6 := by ring
          _ ≤ w5 * p6 ^ e6 * p7 ^ e7' := Nat.mul_le_mul (Nat.mul_le_mul_left w5 h6p) h7p
      omega
    have hdiv := Nat.div_add_mod LIMIT w5; have hmr := Nat.mod_lt LIMIT hw5_pos
    have : w5 * (p6 * p6) < w5 * (LIMIT / w5 + 1) := by
      have : w5 * (LIMIT / w5 + 1) = w5 * (LIMIT / w5) + w5 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hsq1_ge : lim1 ≤ sq1 * sq1 := Nat.ble_eq.mp hok1.1
  have hp6_le_sq1 : p6 ≤ sq1 := by
    by_contra hgt; push Not at hgt
    have : sq1 * sq1 < p6 * p6 := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega
  have hp6_le_ub1 : p6 ≤ ub1 := le_min hp6_le_d5 hp6_le_sq1
  have hb19 : (Nat.blt 19 p6 && Nat.beq (p6 % 19) 0) = false := by
    by_cases hgt : 19 < p6
    · rw [beq_false (hp6_mods.2.2.2.2.2.2.2 hgt)]; simp
    · rw [blt_false (by omega)]; rfl
  rcases (show e6 = 1 ∨ e6 = 2 ∨ 3 ≤ e6 by omega) with rfl | rfl | he6_3
  · -- e6 = 1
    have hlim_lo1 : w5 * lo1 * (lo1 + 2) < LIMIT := by
      have h1 : w5 * lo1 * (lo1 + 2) ≤ w5 * p6 ^ 1 * p7 ^ e7' := by
        rw [pow_one]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left w5 hlo1_le)
          (le_trans (by omega : lo1 + 2 ≤ p7) (Nat.le_self_pow (by omega) p7))
      omega
    have hok1' := hok1.2
    rw [blt_false (by omega : lo1 ≤ ub1)] at hok1'; simp only [Bool.false_eq_true, ↓reduceIte] at hok1'
    rw [ble_false (by omega : w5 * lo1 * (lo1 + 2) < LIMIT)] at hok1'
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq] at hok1'
    set startB1 := (lo1 / 210) * 210
    set cnt1 := (ub1 - startB1) / 210 + 1
    set dep1 := ilog2 cnt1 + 1
    have hstart_le : startB1 ≤ p6 := by have := Nat.div_add_mod lo1 210; dsimp [startB1]; omega
    set j := (p6 - startB1) / 210
    set r := (p6 - startB1) % 210
    have hdiv_j : startB1 + 210 * j + r = p6 := by have := Nat.div_add_mod (p6 - startB1) 210; dsimp [j, r]; omega
    have hj_lt : j < 2 ^ dep1 := Nat.lt_of_mul_lt_mul_left (show 210 * j < 210 * 2 ^ dep1 by omega)
    have hblk := checkP6E1Tree_sound dep1 0 hok1'.2 j (Nat.zero_le j) (by simpa using hj_lt)
    have hbase_le : startB1 + 210 * j ≤ ub1 := by omega
    simp only [checkP6E1Block, blt_false hbase_le, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hblk
    have hr_mod : r = p6 % 210 := by
      have h1 : p6 = 210 * (lo1 / 210 + j) + r := by dsimp [startB1] at hdiv_j; linarith
      have hr_lt : r < 210 := Nat.mod_lt _ (by decide)
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hps1 : powSum p6 1 = p6 + 1 := by simp [powSum]
    rw [hps1] at hm3
    have hr_mem : r ∈ MOD210_E1_3 := by
      rw [hr_mod]
      exact mem_mod210_e1_3_of_nat hp6_mods.1 hm3 hp6_mods.2.1 hp6_mods.2.2.1 hp6_mods.2.2.2.1
    have hres := hblk r hr_mem
    rw [hdiv_j] at hres
    have hlim_p6 : w5 * p6 * (p6 + 2) < LIMIT := by
      rw [pow_one] at hlim
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hodd67 (Nat.le_self_pow (by omega) p7))) hlim
    have hf1 : (Nat.blt p6 lo1 || Nat.blt ub1 p6) = false := by rw [blt_false (by omega), blt_false (by omega)]; rfl
    have hf2 : (Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 ||
        (Nat.blt 19 p6 && Nat.beq (p6 % 19) 0)) = false := by
      rw [beq_false hp6_mods.2.2.2.2.1, beq_false hp6_mods.2.2.2.2.2.1,
        beq_false hp6_mods.2.2.2.2.2.2.1, hb19]; rfl
    rw [hf1] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [hf2] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [ble_false (by omega : w5 * p6 * (p6 + 2) < LIMIT)] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    simpa [powSum] using hres
  · -- e6 = 2
    have hlim_p6 : w5 * p6 * p6 * (p6 + 2) < LIMIT := by
      have : w5 * p6 * p6 * (p6 + 2) ≤ w5 * p6 ^ 2 * p7 ^ e7' := by
        have hp2 : p6 * p6 = p6 ^ 2 := by ring
        calc w5 * p6 * p6 * (p6 + 2) = w5 * p6 ^ 2 * (p6 + 2) := by rw [← hp2]; ring
          _ ≤ w5 * p6 ^ 2 * p7 ^ e7' := Nat.mul_le_mul_left _ (le_trans hodd67 (Nat.le_self_pow (by omega) p7))
      omega
    have hlim_lo2 : w5 * lo1 * lo1 * (lo1 + 2) < LIMIT := by
      have : w5 * lo1 * lo1 * (lo1 + 2) ≤ w5 * p6 * p6 * (p6 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w5 hlo1_le) hlo1_le) (by omega)
      omega
    rw [ble_false (by omega : w5 * lo1 * lo1 * (lo1 + 2) < LIMIT)] at hok2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok2
    set lim2 := LIMIT / (w5 * lo1) + 1
    set sq2 := isqrtCeil lim2
    set ub2 := min ub1 sq2
    have hsq2_ge : lim2 ≤ sq2 * sq2 := Nat.ble_eq.mp hok2.1
    have hp6_le_sq2 : p6 ≤ sq2 := by
      have h1 : (w5 * lo1) * (p6 * p6) < LIMIT := by
        have : (w5 * lo1) * (p6 * p6) ≤ w5 * p6 * p6 * (p6 + 2) := by
          calc (w5 * lo1) * (p6 * p6) = w5 * lo1 * p6 * p6 := by ring
            _ ≤ w5 * p6 * p6 * (p6 + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right p6 (Nat.mul_le_mul_left w5 hlo1_le)) (by omega)
        omega
      have hwlo_pos : 0 < w5 * lo1 := Nat.mul_pos hw5_pos (by omega)
      have hdiv := Nat.div_add_mod LIMIT (w5 * lo1); have hmr := Nat.mod_lt LIMIT hwlo_pos
      have hlt2 : p6 * p6 < lim2 := Nat.lt_of_mul_lt_mul_left (show (w5 * lo1) * (p6 * p6) < (w5 * lo1) * lim2 by
        have : (w5 * lo1) * lim2 = (w5 * lo1) * (LIMIT / (w5 * lo1)) + w5 * lo1 := by dsimp [lim2]; ring
        omega)
      by_contra hgt; push Not at hgt
      have : sq2 * sq2 < p6 * p6 := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
    have hp6_le_ub2 : p6 ≤ ub2 := le_min hp6_le_ub1 hp6_le_sq2
    have hok2' := hok2.2
    rw [blt_false (by omega : lo1 ≤ ub2)] at hok2'
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq] at hok2'
    set startB2 := (lo1 / 30) * 30
    set cnt2 := (ub2 - startB2) / 30 + 1
    set dep2 := ilog2 cnt2 + 1
    have hstart_le : startB2 ≤ p6 := by have := Nat.div_add_mod lo1 30; dsimp [startB2]; omega
    set j := (p6 - startB2) / 30
    set r := (p6 - startB2) % 30
    have hdiv_j : startB2 + 30 * j + r = p6 := by have := Nat.div_add_mod (p6 - startB2) 30; dsimp [j, r]; omega
    have hj_lt : j < 2 ^ dep2 := Nat.lt_of_mul_lt_mul_left (show 30 * j < 30 * 2 ^ dep2 by omega)
    have hblk := checkP6E2Tree_sound dep2 0 hok2'.2 j (Nat.zero_le j) (by simpa using hj_lt)
    have hbase_le : startB2 + 30 * j ≤ ub2 := by omega
    simp only [checkP6E2Block, blt_false hbase_le, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hblk
    have hr_mod : r = p6 % 30 := by
      have h1 : p6 = 30 * (lo1 / 30 + j) + r := by dsimp [startB2] at hdiv_j; linarith
      have hr_lt : r < 30 := Nat.mod_lt _ (by decide)
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hps2 : powSum p6 2 = p6 * p6 + p6 + 1 := by simp [powSum]; ring
    rw [hps2] at hm3
    have hr_mem : r ∈ MOD30_E2 := by
      rw [hr_mod]; exact mem_mod30_e2_of_nat hp6_mods.1 hp6_mods.2.1 hm3 hp6_mods.2.2.1
    have hres := hblk r hr_mem
    rw [hdiv_j] at hres
    have hf1 : (Nat.blt p6 lo1 || Nat.blt ub2 p6) = false := by rw [blt_false (by omega), blt_false (by omega)]; rfl
    have hf2 : (Nat.beq (p6 % 7) 0 || Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 ||
        Nat.beq (p6 % 17) 0 || (Nat.blt 19 p6 && Nat.beq (p6 % 19) 0)) = false := by
      rw [beq_false hp6_mods.2.2.2.1, beq_false hp6_mods.2.2.2.2.1,
        beq_false hp6_mods.2.2.2.2.2.1, beq_false hp6_mods.2.2.2.2.2.2.1, hb19]; rfl
    rw [hf1] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [hf2] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [ble_false (by omega : w5 * p6 * p6 * (p6 + 2) < LIMIT)] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    have hp2 : p6 * p6 = p6 ^ 2 := by ring
    have hs2 : p6 * p6 + p6 + 1 = powSum p6 2 := by simp [powSum]; ring
    have hmw : w5 * p6 * p6 = w5 * p6 ^ 2 := by rw [← hp2]; ring
    rw [hmw, hs2] at hres; exact hres
  · -- e6 >= 3
    set lo3 := if Nat.beq (lo1 % 2) 0 then lo1 + 1 else lo1
    have hlo3_odd : lo3 % 2 = 1 := by
      dsimp [lo3]; by_cases h0 : lo1 % 2 = 0
      · rw [Nat.beq_eq.mpr h0]; simp; omega
      · rw [beq_false h0]; simp; omega
    have hlo3_le : lo3 ≤ p6 := by
      dsimp [lo3]; by_cases h0 : lo1 % 2 = 0
      · rw [Nat.beq_eq.mpr h0]; simp; omega
      · rw [beq_false h0]; simp; omega
    have hlim_p6e : w5 * p6 ^ e6 * (p6 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hodd67 (Nat.le_self_pow (by omega) p7))) hlim
    have hlim_p63 : w5 * p6 * p6 * p6 * (p6 + 2) < LIMIT := by
      have hp3 : p6 * p6 * p6 ≤ p6 ^ e6 := by
        calc p6 * p6 * p6 = p6 ^ 3 := by ring
          _ ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos he6_3
      have : w5 * p6 * p6 * p6 * (p6 + 2) ≤ w5 * p6 ^ e6 * (p6 + 2) := by
        calc w5 * p6 * p6 * p6 * (p6 + 2) = w5 * (p6 * p6 * p6) * (p6 + 2) := by ring
          _ ≤ w5 * p6 ^ e6 * (p6 + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left w5 hp3)
      omega
    have hlim_lo3 : w5 * lo3 * lo3 * lo3 * (lo3 + 2) < LIMIT := by
      have : w5 * lo3 * lo3 * lo3 * (lo3 + 2) ≤ w5 * p6 * p6 * p6 * (p6 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w5 hlo3_le) hlo3_le) hlo3_le) (by omega)
      omega
    rw [ble_false (by omega : w5 * lo3 * lo3 * lo3 * (lo3 + 2) < LIMIT)] at hok3
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok3
    set lim3 := LIMIT / (w5 * lo3 * lo3) + 1
    set sq3 := isqrtCeil lim3
    set ub3 := min ub1 sq3
    have hsq3_ge : lim3 ≤ sq3 * sq3 := Nat.ble_eq.mp hok3.1
    have hp6_le_sq3 : p6 ≤ sq3 := by
      have h1 : (w5 * lo3 * lo3) * (p6 * p6) < LIMIT := by
        have : (w5 * lo3 * lo3) * (p6 * p6) ≤ w5 * p6 * p6 * p6 * (p6 + 2) := by
          calc (w5 * lo3 * lo3) * (p6 * p6) = w5 * lo3 * lo3 * p6 * p6 := by ring
            _ ≤ w5 * p6 * p6 * p6 * (p6 + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right p6 (Nat.mul_le_mul (Nat.mul_le_mul_left w5 hlo3_le) hlo3_le)) (by omega)
        omega
      have hwlo_pos : 0 < w5 * lo3 * lo3 := Nat.mul_pos (Nat.mul_pos hw5_pos (by omega)) (by omega)
      have hdiv := Nat.div_add_mod LIMIT (w5 * lo3 * lo3); have hmr := Nat.mod_lt LIMIT hwlo_pos
      have hlt3 : p6 * p6 < lim3 := Nat.lt_of_mul_lt_mul_left (show (w5 * lo3 * lo3) * (p6 * p6) < (w5 * lo3 * lo3) * lim3 by
        have : (w5 * lo3 * lo3) * lim3 = (w5 * lo3 * lo3) * (LIMIT / (w5 * lo3 * lo3)) + w5 * lo3 * lo3 := by dsimp [lim3]; ring
        omega)
      by_contra hgt; push Not at hgt
      have : sq3 * sq3 < p6 * p6 := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
    have hp6_le_ub3 : p6 ≤ ub3 := le_min hp6_le_ub1 hp6_le_sq3
    have hok3' := hok3.2
    rw [blt_false (by omega : lo3 ≤ ub3)] at hok3'
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq] at hok3'
    set cnt3 := (ub3 - lo3) / 2 + 1
    set dep3 := ilog2 cnt3 + 1
    set j := (p6 - lo3) / 2
    have hdiv_j : lo3 + 2 * j = p6 := by dsimp [j]; omega
    have hj_lt : j < 2 ^ dep3 := by omega
    have hpow := checkP6E3Tree_sound dep3 0 hok3'.2 j (Nat.zero_le j) (by simpa using hj_lt)
      (by rwa [hdiv_j]) (by rw [hdiv_j]; exact hp6_mods.2.1) (by rw [hdiv_j]; exact hp6_mods.2.2.1)
      (by rw [hdiv_j]; exact hp6_mods.2.2.2.1) (by rw [hdiv_j]; exact hp6_mods.2.2.2.2.1)
      (by rw [hdiv_j]; exact hp6_mods.2.2.2.2.2.1) (by rw [hdiv_j]; exact hp6_mods.2.2.2.2.2.2.1)
      (by rw [hdiv_j]; exact hp6_mods.2.2.2.2.2.2.2) (by rwa [hdiv_j])
    rw [hdiv_j] at hpow
    exact checkP6E3Pow_sound 20 hp6.pos hpow e6 he6_3 hlim_p6e hm3

lemma checkP5Pow_sound : ∀ (fuel : ℕ) {w4 s4 p5 k : ℕ},
    1 ≤ p5 → checkP5Pow w4 s4 p5 fuel (p5 ^ k) (powSum p5 k) = true →
    ∀ e5', k ≤ e5' → w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) < LIMIT → powSum p5 e5' % 3 ≠ 0 →
    checkW5 (w4 * p5 ^ e5') (s4 * powSum p5 e5') p5 = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkP5Pow] at h
  | fuel + 1, w4, s4, p5, k, hp5, h, e5', hke, hlim, hm3 => by
    simp only [checkP5Pow] at h
    have hlim_k : w4 * p5 ^ k * (p5 + 2) * (p5 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp5 hke)))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e5' = k
    · subst heq; have h1 := h.1; rw [beq_false hm3] at h1; simpa using h1
    · have hnext : checkP5Pow w4 s4 p5 fuel (p5 ^ (k + 1)) (powSum p5 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP5Pow_sound fuel hp5 hnext e5' (by omega) hlim hm3

lemma checkP5Tree_sound : ∀ (d b : ℕ) {w4 s4 lo5 hi5 startB : ℕ},
    checkP5Tree w4 s4 lo5 hi5 startB d b = true →
    ∀ j, b ≤ j → j < b + 2 ^ d →
    checkP5Block w4 s4 lo5 hi5 (startB + 30 * j) = true
  | 0, b, _, _, _, _, _, h, j, hj1, hj2 => by
    have : j = b := by omega
    subst this; exact h
  | d + 1, b, w4, s4, lo5, hi5, startB, h, j, hj1, hj2 => by
    simp only [checkP5Tree] at h
    by_cases hgt : hi5 < startB + 30 * b
    · simp only [checkP5Block]; rw [Nat.blt_eq.mpr (by nlinarith)]; rfl
    · rw [blt_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
      by_cases hmid : j < b + 2 ^ d
      · exact checkP5Tree_sound d b h.1 j hj1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        exact checkP5Tree_sound d (b + 2 ^ d) h.2 j (by omega) (by omega)

lemma checkW4_sound {w4 s4 p4 p5 e5' p6 e6 p7 e7' : ℕ}
    (hp4 : p4.Prime) (hp4_13 : 13 ≤ p4) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hdef4 : s4 < 2 * w4) (hdef5 : s4 * powSum p5 e5' < 2 * (w4 * p5 ^ e5'))
    (hlim : w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' < LIMIT)
    (hab : 2 * (w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') < s4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hnot_p5_s4 : s4 % p5 ≠ 0) (hm3 : powSum p5 e5' % 3 ≠ 0)
    (hchk : checkW4 w4 s4 p4 = true) :
    checkW5 (w4 * p5 ^ e5') (s4 * powSum p5 e5') p5 = true := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hodd45 : p4 + 2 ≤ p5 := by omega
  have hodd56 : p5 + 2 ≤ p6 := by omega
  have hodd67 : p6 + 2 ≤ p7 := by omega
  have hlim_5e : w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) < LIMIT := by
    have : w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) ≤ w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hodd56 (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p7))
    omega
  have hlim_5 : w4 * p5 * (p5 + 2) * (p5 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left w4 (Nat.le_self_pow (by omega) p5)))) hlim_5e
  have hlim_4 : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT := by
    have : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤ w4 * p5 * (p5 + 2) * (p5 + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4 hodd45) (by omega)) (by omega)
    omega
  simp only [checkW4] at hchk
  rw [ble_false (by omega : s4 < 2 * w4)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [ble_false (by omega : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d4 := 2 * w4 - s4
  have hd4_pos : 0 < d4 := by omega
  have hab3 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt (by omega : 1 < p5) (by omega : 1 < p5 + 2)
    (by omega : 1 < p5 + 4) le_rfl hodd56 (by omega) hab
  have hd4_ub : d4 * (p5 - 1) < 3 * s4 := d_bound_tail3 hdef4 (by omega : 3 ≤ p5) hab3
  have hp5_le_ub5 : p5 ≤ (3 * s4) / d4 + 1 := by
    have hdiv := Nat.div_add_mod (3 * s4) d4
    have hmr := Nat.mod_lt (3 * s4) hd4_pos
    have h1 : d4 * (p5 - 1) < d4 * ((3 * s4) / d4 + 1) := by
      have : d4 * ((3 * s4) / d4 + 1) = d4 * ((3 * s4) / d4) + d4 := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left h1; omega
  have hlo5_le : max (p4 + 2) (s4 / d4 + 1) ≤ p5 := by
    have hlow : s4 < d4 * p5 := deficient_lower_p hp5.pos he5' hdef4 hdef5
    have hdiv := Nat.div_add_mod s4 d4; have hmr := Nat.mod_lt s4 hd4_pos
    have := Nat.lt_of_mul_lt_mul_left (show d4 * (s4 / d4) < d4 * p5 by omega)
    omega
  set ub5 := (3 * s4) / d4 + 1
  set lo5 := max (p4 + 2) (s4 / d4 + 1)
  rw [blt_false (by omega : lo5 ≤ ub5)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq] at hchk
  set startB := (lo5 / 30) * 30
  set cnt := (ub5 - startB) / 30 + 1
  set dep := ilog2 cnt + 1
  have hstart_le : startB ≤ p5 := by have := Nat.div_add_mod lo5 30; dsimp [startB]; omega
  set j := (p5 - startB) / 30
  set r := (p5 - startB) % 30
  have hdiv_j : startB + 30 * j + r = p5 := by have := Nat.div_add_mod (p5 - startB) 30; dsimp [j, r]; omega
  have hj_lt : j < 2 ^ dep := Nat.lt_of_mul_lt_mul_left (show 30 * j < 30 * 2 ^ dep by omega)
  have hblk := checkP5Tree_sound dep 0 hchk.2 j (Nat.zero_le j) (by simpa using hj_lt)
  have hbase_le : startB + 30 * j ≤ ub5 := by omega
  simp only [checkP5Block, blt_false hbase_le, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hblk
  have hnot_q : ∀ q : ℕ, q.Prime → q < p5 → p5 % q ≠ 0 := fun q hq hlt h0 => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp5).mp (Nat.dvd_of_mod_eq_zero h0); omega
  have hr_mod : r = p5 % 30 := by
    have h1 : p5 = 30 * (lo5 / 30 + j) + r := by dsimp [startB] at hdiv_j; linarith
    have hr_lt : r < 30 := Nat.mod_lt _ (by decide)
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hr_mem : r ∈ MOD30_ODD := by
    rw [hr_mod]
    exact mem_mod30_odd_of_nat (hnot_q 2 (by decide) (by omega)) (hnot_q 3 Nat.prime_three (by omega))
      (hnot_q 5 Nat.prime_five (by omega))
  have hres := hblk r hr_mem
  rw [hdiv_j] at hres
  have hsf : ∀ q : ℕ, q.Prime → (Nat.blt q p5 && Nat.beq (p5 % q) 0) = false := fun q hq => by
    by_cases hlt : q < p5
    · rw [beq_false (hnot_q q hq hlt)]; simp
    · rw [blt_false (by omega)]; rfl
  have hf1 : (Nat.blt p5 lo5 || Nat.blt ub5 p5) = false := by rw [blt_false (by omega), blt_false (by omega)]; rfl
  have hf3 : ((Nat.blt 11 p5 && Nat.beq (p5 % 11) 0) || (Nat.blt 13 p5 && Nat.beq (p5 % 13) 0) ||
      (Nat.blt 17 p5 && Nat.beq (p5 % 17) 0) || (Nat.blt 19 p5 && Nat.beq (p5 % 19) 0)) = false := by
    rw [hsf 11 (by decide), hsf 13 (by decide), hsf 17 (by decide), hsf 19 (by decide)]; rfl
  have hab3' : 2 * w4 * (p5 - 1) * (p5 + 1) * (p5 + 3) < s4 * p5 * (p5 + 2) * (p5 + 4) := by
    have he1 : p5 + 2 - 1 = p5 + 1 := by omega
    have he2 : p5 + 4 - 1 = p5 + 3 := by omega
    rwa [he1, he2] at hab3
  rw [hf1] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [beq_false (hnot_q 7 (by decide) (by omega))] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [hf3] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [beq_false hnot_p5_s4] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [ble_false (by omega : w4 * p5 * (p5 + 2) * (p5 + 4) < LIMIT)] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [ble_false hab3'] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  have hstart : checkP5Pow w4 s4 p5 20 (p5 ^ 1) (powSum p5 1) = true := by simpa [powSum] using hres
  exact checkP5Pow_sound 20 hp5.pos hstart e5' he5' hlim_5e hm3

lemma checkP4Pow_sound : ∀ (fuel : ℕ) {w3 s3 p4 k : ℕ},
    1 ≤ p4 → checkP4Pow w3 s3 p4 fuel (p4 ^ k) (powSum p4 k) = true →
    ∀ e4, k ≤ e4 → w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT → powSum p4 e4 % 3 ≠ 0 →
    checkW4 (w3 * p4 ^ e4) (s3 * powSum p4 e4) p4 = true
  | 0, _, _, _, _, _, h, _, _, _, _ => by simp [checkP4Pow] at h
  | fuel + 1, w3, s3, p4, k, hp4, h, e4, hke, hlim, hm3 => by
    simp only [checkP4Pow] at h
    have hlim_k : w3 * p4 ^ k * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4 hke))))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e4 = k
    · subst heq; have h1 := h.1; rw [beq_false hm3] at h1; simpa using h1
    · have hnext : checkP4Pow w3 s3 p4 fuel (p4 ^ (k + 1)) (powSum p4 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP4Pow_sound fuel hp4 hnext e4 (by omega) hlim hm3

lemma checkP3Pow_sound : ∀ (fuel : ℕ) {w2 s2 p3 : ℕ} {p4s : List ℕ} {k : ℕ},
    1 ≤ p3 → checkP3Pow w2 s2 p3 p4s fuel (p3 ^ k) (powSum p3 k) = true →
    ∀ e3, k ≤ e3 → w2 * p3 ^ e3 * (p3 + 2) * (p3 + 4) * (p3 + 6) * (p3 + 8) < LIMIT → powSum p3 e3 % 3 ≠ 0 →
    checkW3 (w2 * p3 ^ e3) (s2 * powSum p3 e3) p4s = true
  | 0, _, _, _, _, _, _, h, _, _, _, _ => by simp [checkP3Pow] at h
  | fuel + 1, w2, s2, p3, p4s, k, hp3, h, e3, hke, hlim, hm3 => by
    simp only [checkP3Pow] at h
    have hlim_k : w2 * p3 ^ k * (p3 + 2) * (p3 + 4) * (p3 + 6) * (p3 + 8) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3 hke)))))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e3 = k
    · subst heq; have h1 := h.1; rw [beq_false hm3] at h1; simpa using h1
    · have hnext : checkP3Pow w2 s2 p3 p4s fuel (p3 ^ (k + 1)) (powSum p3 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP3Pow_sound fuel hp3 hnext e3 (by omega) hlim hm3

lemma checkE5Loop_sound : ∀ (fuel : ℕ) {k : ℕ},
    checkE5Loop fuel (5 ^ (2 * k)) (powSum 5 (2 * k)) = true →
    ∀ m, k ≤ m → 3 * 5 ^ (2 * m) * 11 * 13 * 15 * 17 * 19 < LIMIT →
    checkW2All (3 * 5 ^ (2 * m)) (4 * powSum 5 (2 * m)) = true
  | 0, _, h, _, _, _ => by simp [checkE5Loop] at h
  | fuel + 1, k, h, m, hkm, hlim => by
    simp only [checkE5Loop] at h
    have hlim_k : 3 * 5 ^ (2 * k) * 11 * 13 * 15 * 17 * 19 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3
          (Nat.pow_le_pow_right (by decide) (by omega)))))))) hlim
    rw [ble_false (by omega)] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : m = k
    · subst heq; exact h.1
    · have hnext : checkE5Loop fuel (5 ^ (2 * (k + 1))) (powSum 5 (2 * (k + 1))) = true := by
        have hpow : 5 ^ (2 * (k + 1)) = 5 ^ (2 * k) * 25 := by rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
        have hps : powSum 5 (2 * (k + 1)) = powSum 5 (2 * k) * 25 + 6 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact powSum_5_step2 (2 * k)
        rw [hpow, hps]; exact h.2
      exact checkE5Loop_sound fuel hnext m (by omega) hlim

lemma checkW2All_even_ge2 {e5 : ℕ} (he5_2 : 2 ≤ e5) (heven : e5 % 2 = 0)
    (hlim2 : 3 * 5 ^ e5 * 11 * 13 * 15 * 17 * 19 < LIMIT) :
    checkW2All (3 * 5 ^ e5) (4 * powSum 5 e5) = true := by
  by_cases h2 : e5 = 2
  · subst h2
    simp only [checkW2All, Bool.and_eq_true]
    have h31 : powSum 5 2 = 31 := by decide
    rw [h31]
    have hother := ok_h3_e_5_2_other
    simp only [Bool.and_eq_true] at hother
    exact ⟨⟨⟨ok_h3_e_5_2_p11, hother.1.1⟩, hother.1.2⟩, hother.2⟩
  · by_cases h4 : e5 = 4
    · subst h4
      simp only [checkW2All, Bool.and_eq_true]
      have h781 : powSum 5 4 = 781 := by decide
      rw [h781]
      have hother := ok_h3_e_5_4_other
      simp only [Bool.and_eq_true] at hother
      exact ⟨⟨⟨ok_h3_e_5_4_p11, hother.1.1⟩, hother.1.2⟩, hother.2⟩
    · by_cases h6 : e5 = 6
      · subst h6; exact ok_h3_e_5_6
      · set m := e5 / 2
        have he5_eq : e5 = 2 * m := by omega
        rw [he5_eq] at hlim2 ⊢
        exact checkE5Loop_sound 12 ok_h3_e_5_ge8 m (by omega) hlim2

lemma powSum_mono_right {p a b : ℕ} (hp : 1 ≤ p) (h : a ≤ b) : powSum p a ≤ powSum p b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear h
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, powSum]
    exact le_trans ih (le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_succ _))

lemma h3_esmall_all {e5 p3 e3 p4 e4 p5 e5' p6 e6 p7 e7' : ℕ}
    (he5_2 : 2 ≤ e5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp3_mem : (p3 = 11 ∧ p4 ∈ P4_11) ∨ (p3 = 13 ∧ p4 ∈ P4_13) ∨ (p3 = 17 ∧ p4 ∈ P4_17) ∨ (p3 = 19 ∧ p4 ∈ P4_19))
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hlim : 3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' < LIMIT)
    (hdef4 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 < 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4))
    (hdef5 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' <
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5'))
    (hdef6 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 <
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6))
    (hab : 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') <
      4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hdef_prev : ∀ j, j < e7' →
      4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 j <
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * powSum 1 0 * p5 ^ e5' * p6 ^ e6 * p7 ^ j))
    (hnot3 : ¬ 3 ∣ (4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')) :
    NotSmallE (4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7' -
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7')) := by
  have hp3_11 : 11 ≤ p3 := by rcases hp3_mem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hp4_13 : 13 ≤ p4 := by omega
  have hp5_17 : 17 ≤ p5 := by
    by_contra hlt
    have h15 : p5 = 15 := by omega
    subst h15; exact absurd hp5 (by decide)
  set n := 3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7'
  set sn := 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7'
  -- If p4 ∣ s3 or p5 ∣ s4, then p4 ∣ E or p5 ∣ E; since p4 ≥ 13 and p5 ≥ 17, E ∉ {2, 10, 14, 22, 50}!
  have hnot_small_of_dvd : ∀ p, p.Prime → 13 ≤ p → p ∣ n → p ∣ sn → NotSmallE (sn - 2 * n) := by
    intro p hp hp13 hpn hpsn
    have hpE : p ∣ (sn - 2 * n) := Nat.dvd_sub hpsn (dvd_mul_of_dvd_right hpn 2)
    have hndvd : ∀ E ∈ ([2, 10, 14, 22, 50] : List ℕ), ¬ p ∣ E := by
      intro E hE hd
      have hle := Nat.le_of_dvd (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
        rcases hE with rfl | rfl | rfl | rfl | rfl <;> omega) hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · have h14 : p ∣ 2 * 7 := hd
        rcases hp.dvd_mul.mp h14 with h2 | h7
        · exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
        · exact absurd (Nat.le_of_dvd (by decide) h7) (by omega)
      · have h22 : p ∣ 2 * 11 := hd
        rcases hp.dvd_mul.mp h22 with h2 | h11
        · exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
        · exact absurd (Nat.le_of_dvd (by decide) h11) (by omega)
      · have h50 : p ∣ 2 * (5 * 5) := hd
        rcases hp.dvd_mul.mp h50 with h2 | h25
        · exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
        · rcases hp.dvd_mul.mp h25 with h5 | h5
          · exact absurd (Nat.le_of_dvd (by decide) h5) (by omega)
          · exact absurd (Nat.le_of_dvd (by decide) h5) (by omega)
    exact ⟨fun h => hndvd 2 (by simp) (h ▸ hpE),
           fun h => hndvd 10 (by simp) (h ▸ hpE),
           fun h => hndvd 14 (by simp) (h ▸ hpE),
           fun h => hndvd 22 (by simp) (h ▸ hpE),
           fun h => hndvd 50 (by simp) (h ▸ hpE)⟩
  set w2 := 3 * 5 ^ e5
  set s2 := 4 * powSum 5 e5
  set w3 := w2 * p3 ^ e3
  set s3 := s2 * powSum p3 e3
  set w4 := w3 * p4 ^ e4
  set s4 := s3 * powSum p4 e4
  by_cases hp4_s3 : s3 % p4 = 0
  · apply hnot_small_of_dvd p4 hp4 hp4_13
    · dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p4 (by omega)) _) _) _) _
    · dsimp [sn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hp4_s3) _) _) _) _
  · by_cases hp5_s4 : s4 % p5 = 0
    · apply hnot_small_of_dvd p5 hp5 (by omega)
      · dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p5 (by omega)) _) _) _
      · dsimp [sn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hp5_s4) _) _) _
    · have hm3_5 : powSum 5 e5 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) 4) _) _) _) _) _)
      have hm3_3 : powSum p3 e3 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _) _)
      have hm3_4 : powSum p4 e4 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _) _)
      have hm3_5' : powSum p5 e5' % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _) _)
      have hm3_6 : powSum p6 e6 % 3 ≠ 0 := fun h0 => hnot3 (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _) _)
      have he5_even : e5 % 2 = 0 := by
        by_contra hodd
        have : e5 = 2 * (e5 / 2) + 1 := by omega
        rw [this] at hm3_5
        exact hm3_5 (powSum_5_odd_mod3 (e5 / 2))
      have hlim2 : 3 * 5 ^ e5 * 11 * 13 * 15 * 17 * 19 < LIMIT := by
        have h1 : 11 ≤ p3 ^ e3 := le_trans hp3_11 (Nat.le_self_pow (by omega) p3)
        have h2 : 13 ≤ p4 ^ e4 := le_trans hp4_13 (Nat.le_self_pow (by omega) p4)
        have h3 : 15 ≤ p5 ^ e5' := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
        have h4 : 17 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
        have h5 : 19 ≤ p7 ^ e7' := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
        have hle : 3 * 5 ^ e5 * 11 * 13 * 15 * 17 * 19 ≤ n :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3) h4) h5
        omega
      have hw2 := checkW2All_even_ge2 he5_2 he5_even hlim2
      simp only [checkW2All, Bool.and_eq_true] at hw2
      have hlim3 : w2 * p3 ^ e3 * (p3 + 2) * (p3 + 4) * (p3 + 6) * (p3 + 8) < LIMIT := by
        have : w2 * p3 ^ e3 * (p3 + 2) * (p3 + 4) * (p3 + 6) * (p3 + 8) ≤ n :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
            (le_trans (by omega) (Nat.le_self_pow (by omega) p4)))
            (le_trans (by omega) (Nat.le_self_pow (by omega) p5)))
            (le_trans (by omega) (Nat.le_self_pow (by omega) p6)))
            (le_trans (by omega) (Nat.le_self_pow (by omega) p7))
        omega
      have hok_p4pow : checkP4Pow w3 s3 p4 20 (p4 ^ 1) (powSum p4 1) = true := by
        rcases hp3_mem with ⟨rfl, hp4m⟩ | ⟨rfl, hp4m⟩ | ⟨rfl, hp4m⟩ | ⟨rfl, hp4m⟩
        · have hp3_ok : checkP3Pow w2 s2 11 P4_11 20 (11 ^ 1) (powSum 11 1) = true := by simpa [powSum] using hw2.1.1.1
          have hw3 := checkP3Pow_sound 20 (by decide) hp3_ok e3 he3 hlim3 hm3_3
          simp only [checkW3, List.all_eq_true] at hw3
          have h := hw3 p4 hp4m; rw [beq_false hp4_s3] at h; simpa [powSum] using h
        · have hp3_ok : checkP3Pow w2 s2 13 P4_13 20 (13 ^ 1) (powSum 13 1) = true := by simpa [powSum] using hw2.1.1.2
          have hw3 := checkP3Pow_sound 20 (by decide) hp3_ok e3 he3 hlim3 hm3_3
          simp only [checkW3, List.all_eq_true] at hw3
          have h := hw3 p4 hp4m; rw [beq_false hp4_s3] at h; simpa [powSum] using h
        · have hp3_ok : checkP3Pow w2 s2 17 P4_17 20 (17 ^ 1) (powSum 17 1) = true := by simpa [powSum] using hw2.1.2
          have hw3 := checkP3Pow_sound 20 (by decide) hp3_ok e3 he3 hlim3 hm3_3
          simp only [checkW3, List.all_eq_true] at hw3
          have h := hw3 p4 hp4m; rw [beq_false hp4_s3] at h; simpa [powSum] using h
        · have hp3_ok : checkP3Pow w2 s2 19 P4_19 20 (19 ^ 1) (powSum 19 1) = true := by simpa [powSum] using hw2.2
          have hw3 := checkP3Pow_sound 20 (by decide) hp3_ok e3 he3 hlim3 hm3_3
          simp only [checkW3, List.all_eq_true] at hw3
          have h := hw3 p4 hp4m; rw [beq_false hp4_s3] at h; simpa [powSum] using h
      have hlim4 : w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT := by
        have : w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤ n :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
            (le_trans (by omega) (Nat.le_self_pow (by omega) p5)))
            (le_trans (by omega) (Nat.le_self_pow (by omega) p6)))
            (le_trans (by omega) (Nat.le_self_pow (by omega) p7))
        omega
      have hw4 := checkP4Pow_sound 20 hp4.pos hok_p4pow e4 he4 hlim4 hm3_4
      have hw5 := checkW4_sound hp4 hp4_13 hp5 hp6 hp7 hp45 hp56 hp67 he5' he6 he7'
        hdef4 hdef5 hlim hab hp5_s4 hm3_5' hw4
      have hw6 := checkW5_sound hp5 hp5_17 hp6 hp7 hp56 hp67 he6 he7' hdef5 hdef6 hlim hab hm3_6 hw5
      have hs6_ge50 : 50 ≤ s4 * powSum p5 e5' * powSum p6 e6 := by
        have h1 : 31 ≤ powSum 5 e5 := le_trans (by decide : 31 ≤ powSum 5 2) (powSum_mono_right (by decide) he5_2)
        have h2 : 1 ≤ powSum p3 e3 := powSum_pos p3 e3
        have h3 : 1 ≤ powSum p4 e4 := powSum_pos p4 e4
        have h4 : 1 ≤ powSum p5 e5' := powSum_pos p5 e5'
        have h5 : 1 ≤ powSum p6 e6 := powSum_pos p6 e6
        have : 4 * 31 * 1 * 1 * 1 * 1 ≤ s4 * powSum p5 e5' * powSum p6 e6 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2) h3) h4) h5
        omega
      have hdef_prev' : ∀ j, j < e7' →
          s4 * powSum p5 e5' * powSum p6 e6 * powSum p7 j < 2 * (w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ j) := by
        intro j hj
        have h := hdef_prev j hj
        simp only [powSum, mul_one] at h
        exact h
      exact checkW6_sound hp7 hp67 he7' hs6_ge50 hdef6 hlim hab hdef_prev' hw6

/- ## Section 5: Final prime `p7` closer, branch handlers, and `main` -/

lemma close_w6_p7 {bad : List ℕ} {H step n w6 s6 U6 p7 e7' : ℕ}
    (hab_n : n.Abundant) (hsize : n < LIMIT)
    (hp7 : p7.Prime) (hp7_19 : 19 ≤ p7) (he7' : 1 ≤ e7')
    (hw6_pos : 0 < w6) (hw6_ge : 692835 ≤ w6)
    (hcop_w6_p7 : Nat.Coprime w6 (p7 ^ e7')) (hcop_w6_p7p : Nat.Coprime w6 p7)
    (hn_eq : n = w6 * p7 ^ e7') (hsig_w6 : sigma 1 w6 = s6) (hsig_n : sigma 1 n = s6 * powSum p7 e7')
    (hdef_w6 : s6 < 2 * w6) (hD6_mod4 : (2 * w6 - s6) % 4 = 2)
    (hdef_prev7 : ∀ j, j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j))
    (hab_raw : 2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7')
    (hH_le55 : H ≤ 55) (hstep_le5 : step ≤ 5)
    (hH : ∀ b ∈ bad, b ≤ H)
    (hrun : ∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad)
    (hsmall_good : ∀ a ∈ ([0, 1, 3, 4, 5, 6, 8, 9] : List ℕ), a ∉ bad)
    (hsmall_d6 : step = 1 ∨ (w6 < LIM6 → 18 ≤ 2 * w6 - s6))
    (hE_not_bad : sigma 1 n - 2 * n ∉ bad)
    (hcov6 : CovBad bad w6 U6) (hrat6 : 81 * w6 ≤ 100 * U6) :
    n.Pseudoperfect := by
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp7 hp7_19 he7' (by rwa [hsig_w6]) hcop_w6_p7
    rwa [← hn_eq] at this
  have hcomb1 : ∀ a r, a ≤ U6 → a ∉ bad → r ≤ U6 → r ∉ bad →
      ∃ T ⊆ (w6 * p7).properDivisors, T.sum id = r + a * p7 := by
    intro a r ha_le ha_not hr_le hr_not
    obtain ⟨T1, hT1, hTs1⟩ := hcov6 r ⟨hr_le, hr_not⟩
    obtain ⟨T2, hT2, hTs2⟩ := hcov6 a ⟨ha_le, ha_not⟩
    have hdisj : Disjoint T1 (T2.image (· * p7)) := by
      apply disjoint_image_mul_of_not_dvd
      intro y hy hp7y
      have hym := (Nat.mem_properDivisors.mp (hT1 hy)).1
      have hp7w : p7 ∣ w6 := dvd_trans hp7y hym
      have h1 : p7 ∣ Nat.gcd w6 p7 := Nat.dvd_gcd hp7w dvd_rfl
      rw [hcop_w6_p7p.gcd_eq_one] at h1
      exact hp7.not_dvd_one h1
    refine ⟨T1 ∪ T2.image (· * p7),
      Finset.union_subset (hT1.trans (properDivisors_subset_mul hw6_pos hp7.pos))
        (properDivisors_image_mul hp7.pos hT2), ?_⟩
    rw [Finset.sum_union hdisj, sum_image_mul_right hp7.pos, hTs1, hTs2]
  by_cases hstep_full : (step + 1) * p7 + H ≤ U6
  · have hcov_n := covBad_lift_new_prime_pow hp7 hw6_pos hcop_w6_p7p hcov6 hH hrun hstep_full e7'
    rw [← hn_eq] at hcov_n
    have hrat_n : 81 * n ≤ 100 * (p7 ^ e7' * U6) := by
      have := Nat.mul_le_mul_left (p7 ^ e7') hrat6
      rw [hn_eq]
      linarith only [this, show p7 ^ e7' * (81 * w6) = 81 * (w6 * p7 ^ e7') by ring,
        show p7 ^ e7' * (100 * U6) = 100 * (p7 ^ e7' * U6) by ring]
    obtain ⟨T, hT, hTs⟩ := hcov_n E ⟨by omega, hE_not_bad⟩
    exact pseudoperfect_of_excess_subset hab_n hT hTs
  · by_cases hstep2 : 2 * p7 + H ≤ U6
    · -- Intermediate regime: 2*p7 + H <= U6 < (step+1)*p7 + H (impossible when step = 1!)
      have hstep_ne1 : step ≠ 1 := fun h => by subst h; exact hstep_full hstep2
      have hsw6 : w6 < LIM6 → 18 ≤ 2 * w6 - s6 := hsmall_d6.resolve_left hstep_ne1
      have he7_eq1 : e7' = 1 := by
        by_contra hne1
        have he2 : 2 ≤ e7' := by omega
        have hlim_q2 : w6 * (p7 * p7) < LIMIT := by
          have hsq : p7 * p7 ≤ p7 ^ e7' := by rw [← sq]; exact Nat.pow_le_pow_right hp7.pos he2
          have : w6 * (p7 * p7) ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left w6 hsq
          omega
        by_cases hbig : LIM6 ≤ w6
        · have hp7_lt : p7 < 5000000 := by
            by_contra hge
            have : LIM6 * (5000000 * 5000000) ≤ w6 * (p7 * p7) :=
              Nat.mul_le_mul hbig (Nat.mul_le_mul (by omega) (by omega))
            dsimp [LIM6, LIMIT] at this hlim_q2; omega
          have : (step + 1) * p7 + H ≤ 6 * p7 + 55 := by
            have := Nat.mul_le_mul_right p7 (show step + 1 ≤ 6 by omega); omega
          dsimp [LIM6] at hbig; omega
        · have hd18 : 18 ≤ 2 * w6 - s6 := hsw6 (by omega)
          have huq := unique_q_bounds hp7 he2 hdef_w6 hab_raw (hdef_prev7 (e7' - 1) (by omega))
          have h18p : 18 * p7 ≤ (2 * w6 - s6) * p7 := Nat.mul_le_mul_right p7 hd18
          have : (step + 1) * p7 + H ≤ 6 * p7 + 55 := by
            have := Nat.mul_le_mul_right p7 (show step + 1 ≤ 6 by omega); omega
          omega
      subst he7_eq1
      rw [pow_one] at hn_eq hab_raw
      have hps1 : powSum p7 1 = p7 + 1 := by simp [powSum]
      rw [hps1] at hsig_n hab_raw
      have hE_lt : E < 2 * w6 := by
        have h1 : sigma 1 n = s6 * p7 + s6 := by rw [hsig_n]; ring
        have h2 : 2 * n = 2 * w6 * p7 := by rw [hn_eq]; ring
        have h3 : s6 * p7 < 2 * w6 * p7 := Nat.mul_lt_mul_of_pos_right hdef_w6 hp7.pos
        omega
      have h6p_gt : 81 * w6 < 100 * (6 * p7 + 55) := by
        have : (step + 1) * p7 + H ≤ 6 * p7 + 55 := by
          have := Nat.mul_le_mul_right p7 (show step + 1 ≤ 6 by omega); omega
        omega
      have h9pU : 2 * w6 ≤ 9 * p7 + U6 := by omega
      have hU6_ge : 9 ≤ U6 := by omega
      have hcover_r : ∀ a, a ∈ ([0, 1, 3, 4, 5, 6, 8, 9] : List ℕ) →
          a * p7 + H + 1 ≤ E → E ≤ a * p7 + U6 → n.Pseudoperfect := by
        intro a ha hlo hhi
        have hr_le : E - a * p7 ≤ U6 := by omega
        have hr_not : E - a * p7 ∉ bad := fun hm => by have := hH _ hm; omega
        have ha_le : a ≤ U6 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        obtain ⟨T, hT, hTs⟩ := hcomb1 a (E - a * p7) ha_le (hsmall_good a ha) hr_le hr_not
        rw [← hn_eq] at hT
        exact pseudoperfect_of_excess_subset hab_n hT (by omega)
      by_cases c0 : E ≤ U6
      · obtain ⟨T, hT, hTs⟩ := hcov6 E ⟨c0, hE_not_bad⟩
        exact pseudoperfect_of_excess_subset hab_n
          (hT.trans (by rw [hn_eq]; exact properDivisors_subset_mul hw6_pos hp7.pos)) hTs
      · by_cases c1 : E ≤ 1 * p7 + U6
        · exact hcover_r 1 (by simp) (by omega) c1
        · by_cases c3 : E ≤ 3 * p7 + U6
          · exact hcover_r 3 (by simp) (by omega) c3
          · by_cases c4 : E ≤ 4 * p7 + U6
            · exact hcover_r 4 (by simp) (by omega) c4
            · by_cases c5 : E ≤ 5 * p7 + U6
              · exact hcover_r 5 (by simp) (by omega) c5
              · by_cases c6 : E ≤ 6 * p7 + U6
                · exact hcover_r 6 (by simp) (by omega) c6
                · by_cases c8 : E ≤ 8 * p7 + U6
                  · exact hcover_r 8 (by simp) (by omega) c8
                  · exact hcover_r 9 (by simp) (by omega) (by omega)
    · -- Large p7 regime: U6 < 2*p7 + H => D6 = 2, e7' = 1
      have hD6_lt : (2 * w6 - s6) * p7 < 2 * w6 := by
        have hab1 := ab_tail1 hp7.one_lt hp7.one_lt le_rfl hab_raw
        set D6 := 2 * w6 - s6
        have hsum : s6 + D6 = 2 * w6 := by omega
        set q1 := p7 - 1
        have hq_eq : p7 = q1 + 1 := by have := hp7.pos; omega
        rw [hq_eq] at hab1 ⊢
        have hm1 : (s6 + D6) * (q1 + 1) = 2 * w6 * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
        have hx1 : (s6 + D6) * (q1 + 1) = s6 * (q1 + 1) + D6 * (q1 + 1) := by ring
        have hx2 : 2 * w6 * (q1 + 1) = 2 * w6 * q1 + 2 * w6 := by ring
        omega
      have hD6_eq2 : 2 * w6 - s6 = 2 := by
        by_contra hne
        have hge6 : 6 ≤ 2 * w6 - s6 := by omega
        have h6p : 6 * p7 ≤ (2 * w6 - s6) * p7 := Nat.mul_le_mul_right p7 hge6
        omega
      have he7_eq1 : e7' = 1 := by
        by_contra hne
        have huq := unique_q_bounds hp7 (by omega) hdef_w6 hab_raw (hdef_prev7 (e7' - 1) (by omega))
        rw [hD6_eq2] at huq; omega
      subst he7_eq1
      have hps1 : powSum p7 1 = p7 + 1 := by simp [powSum]
      rw [pow_one] at hn_eq hab_raw
      rw [hps1] at hsig_n hab_raw
      have hE_val : E = 2 * w6 - 2 - 2 * p7 := by
        have hs6_eq : s6 = 2 * w6 - 2 := by omega
        have h2n : 2 * n = 2 * w6 * p7 := by rw [hn_eq]; ring
        have hsn : sigma 1 n = (2 * w6 - 2) * p7 + (2 * w6 - 2) := by rw [hsig_n, hs6_eq]; ring
        have hmul : (2 * w6 - 2) * p7 + 2 * p7 = 2 * w6 * p7 := by
          rw [Nat.sub_mul, Nat.sub_add_cancel (by nlinarith)]
        omega
      by_cases hE_le : E ≤ U6
      · obtain ⟨T, hT, hTs⟩ := hcov6 E ⟨hE_le, hE_not_bad⟩
        exact pseudoperfect_of_excess_subset hab_n
          (hT.trans (by rw [hn_eq]; exact properDivisors_subset_mul hw6_pos hp7.pos)) hTs
      · set r := E - p7
        have hr_lo : H + 1 ≤ r := by omega
        have hr_hi : r ≤ U6 := by omega
        have hr_not : r ∉ bad := fun hm => by have := hH r hm; omega
        obtain ⟨T, hT, hTs⟩ := hcov6 r ⟨hr_hi, hr_not⟩
        have hp7_not_T : p7 ∉ T := by
          intro hp7T
          have hdvd := (Nat.mem_properDivisors.mp (hT hp7T)).1
          have h1 : p7 ∣ Nat.gcd w6 p7 := Nat.dvd_gcd hdvd dvd_rfl
          rw [hcop_w6_p7p.gcd_eq_one] at h1
          exact hp7.not_dvd_one h1
        have hp7_mem_n : p7 ∈ n.properDivisors := by
          rw [hn_eq]
          exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left p7 w6, by nlinarith⟩
        have hT_n : insert p7 T ⊆ n.properDivisors :=
          Finset.insert_subset hp7_mem_n (hT.trans (by rw [hn_eq]; exact properDivisors_subset_mul hw6_pos hp7.pos))
        refine pseudoperfect_of_excess_subset hab_n hT_n ?_
        rw [Finset.sum_insert hp7_not_T, hTs]; simp only [id_eq]; dsimp [r]; omega

lemma close_E30_of_29_dvd {n : ℕ} (hab_n : n.Abundant) (h29 : 29 ∣ n) (hn_gt29 : 29 < n)
    (hE30 : sigma 1 n - 2 * n = 30) : n.Pseudoperfect := by
  have h1_mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
  have h29_mem : 29 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨h29, hn_gt29⟩
  refine pseudoperfect_of_excess_subset hab_n (Finset.insert_subset h1_mem (Finset.singleton_subset_iff.mpr h29_mem)) ?_
  rw [hE30]; decide

lemma close_fixed_e1 {n e3 e4 e5' e6 e7' : ℕ}
    (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hn_eq : n = 3 * 5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5' * 29 ^ e6 * 31 ^ e7') :
    n.Pseudoperfect := by
  set w5 := 3 * 5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5'
  set w6 := w5 * 29 ^ e6
  have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e3))
    (pow_pos (by decide) e4)) (pow_pos (by decide) e5')
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos (by decide) e6)
  have hcop5_29 : Nat.Coprime w5 29 := by
    dsimp [w5]
    exact (((Nat.Coprime.mul_left (by decide : Nat.Coprime 3 29) (by decide : Nat.Coprime (5 ^ 1) 29)).mul_left
      ((by decide : Nat.Coprime 17 29).pow_left e3)).mul_left
      ((by decide : Nat.Coprime 19 29).pow_left e4)).mul_left
      ((by decide : Nat.Coprime 23 29).pow_left e5')
  have hcop6_31 : Nat.Coprime w6 31 := by
    dsimp [w6, w5]
    exact ((((Nat.Coprime.mul_left (by decide : Nat.Coprime 3 31) (by decide : Nat.Coprime (5 ^ 1) 31)).mul_left
      ((by decide : Nat.Coprime 17 31).pow_left e3)).mul_left
      ((by decide : Nat.Coprime 19 31).pow_left e4)).mul_left
      ((by decide : Nat.Coprime 23 31).pow_left e5')).mul_left
      ((by decide : Nat.Coprime 29 31).pow_left e6)
  have hcop6_31e : Nat.Coprime w6 (31 ^ e7') := hcop6_31.pow_right e7'
  have hdef6 : sigma 1 w6 < 2 * w6 := by
    apply deficient_sigma_lt (hprim w6 (Nat.mem_properDivisors.mpr ⟨by rw [hn_eq]; exact dvd_mul_right w6 _, ?_⟩))
    rw [hn_eq]
    exact lt_mul_of_one_lt_right hw6_pos (lt_of_lt_of_le (by decide : 1 < 31) (Nat.le_self_pow (by omega) 31))
  obtain ⟨U5, hcov5, hrat5, hU5_ge⟩ := covBad_base_e1_17_19_23 he3 he4 he5'
  have hcov6 := covBad_lift_new_prime_pow (by decide : Nat.Prime 29) hw5_pos hcop5_29 hcov5
    bad_le_bad17_fix bad_run_bad17_fix (by omega) e6
  set U6 := 29 ^ e6 * U5
  have hU6_ge : 95871 ≤ U6 := le_trans hU5_ge (Nat.le_mul_of_pos_left U5 (pow_pos (by decide) e6))
  have hcov_n := covBad_lift_new_prime_pow (by decide : Nat.Prime 31) hw6_pos hcop6_31 hcov6
    bad_le_bad17_fix bad_run_bad17_fix (by omega) e7'
  rw [← hn_eq] at hcov_n
  have hrat_n : 81 * n ≤ 100 * (31 ^ e7' * U6) := by
    change 81 * w5 ≤ 100 * U5 at hrat5
    have h1 := Nat.mul_le_mul_left (31 ^ e7' * 29 ^ e6) hrat5
    rw [hn_eq]
    change 81 * (w5 * 29 ^ e6 * 31 ^ e7') ≤ 100 * (31 ^ e7' * (29 ^ e6 * U5))
    linarith only [h1, show 31 ^ e7' * 29 ^ e6 * (81 * w5) = 81 * (w5 * 29 ^ e6 * 31 ^ e7') by ring,
      show 31 ^ e7' * 29 ^ e6 * (100 * U5) = 100 * (31 ^ e7' * (29 ^ e6 * U5)) by ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 (by decide : Nat.Prime 31) (by decide) he7' hdef6 hcop6_31e
    rwa [← hn_eq] at this
  by_cases hE30 : E = 30
  · have h29dvd : 29 ∣ n := by
      rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) w5) _
    have hn_gt29 : 29 < n := by
      rw [hn_eq]
      have : 111435 * 29 * 31 ≤ w5 * 29 ^ e6 * 31 ^ e7' := by
        have hw5_ge : 111435 ≤ w5 := by
          have : 3 * 5 * 17 * 19 * 23 ≤ w5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by omega) 17))
              (Nat.le_self_pow (by omega) 19)) (Nat.le_self_pow (by omega) 23)
          omega
        exact Nat.mul_le_mul (Nat.mul_le_mul hw5_ge (Nat.le_self_pow (by omega) 29)) (Nat.le_self_pow (by omega) 31)
      omega
    exact close_E30_of_29_dvd hab_n h29dvd hn_gt29 hE30
  · -- E % 12 = 6, so E ∉ BAD17_FIX
    have hcop_3 : Nat.Coprime 3 (5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5' * 29 ^ e6 * 31 ^ e7') :=
      ((((Nat.Coprime.mul_right (by decide : Nat.Coprime 3 (5 ^ 1)) ((by decide : Nat.Coprime 3 17).pow_right e3)).mul_right
        ((by decide : Nat.Coprime 3 19).pow_right e4)).mul_right
        ((by decide : Nat.Coprime 3 23).pow_right e5')).mul_right
        ((by decide : Nat.Coprime 3 29).pow_right e6)).mul_right
        ((by decide : Nat.Coprime 3 31).pow_right e7')
    have hcop_5 : Nat.Coprime 5 (3 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5' * 29 ^ e6 * 31 ^ e7') :=
      ((((Nat.Coprime.mul_right (by decide : Nat.Coprime 5 3) ((by decide : Nat.Coprime 5 17).pow_right e3)).mul_right
        ((by decide : Nat.Coprime 5 19).pow_right e4)).mul_right
        ((by decide : Nat.Coprime 5 23).pow_right e5')).mul_right
        ((by decide : Nat.Coprime 5 29).pow_right e6)).mul_right
        ((by decide : Nat.Coprime 5 31).pow_right e7')
    have h4sn : 4 ∣ sigma 1 n := by
      have hn3 : n = 3 * (5 ^ 1 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5' * 29 ^ e6 * 31 ^ e7') := by rw [hn_eq]; ring
      rw [hn3, sigma_mul_coprime hcop_3, show sigma 1 3 = 4 by
        rw [show (3 : ℕ) = 3 ^ 1 by decide, ← powSum_eq_sigma Nat.prime_three]; decide]
      exact dvd_mul_right 4 _
    have h3sn : 3 ∣ sigma 1 n := by
      have hn5 : n = 5 * (3 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5' * 29 ^ e6 * 31 ^ e7') := by rw [hn_eq]; ring
      rw [hn5, sigma_mul_coprime hcop_5, show sigma 1 5 = 6 by
        rw [show (5 : ℕ) = 5 ^ 1 by decide, ← powSum_eq_sigma Nat.prime_five]; decide]
      exact dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _
    have h3n : 3 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _) _) _) _
    have hodd_n : Odd n := by
      rw [hn_eq]
      exact (((((Odd.mul (by decide) (Odd.pow (by decide))).mul (Odd.pow (by decide))).mul
        (Odd.pow (by decide))).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
    have hab1 : 2 * n < sigma 1 n := by
      have h := Nat.abundant_iff_sum_divisors.mp hab_n; rwa [sigma_one_apply]
    have hE_mod4 : E % 4 = 2 := (mod4_sub_of_dvd4_odd h4sn hodd_n).1 hab1
    have hE_mod3 : E % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h3sn (dvd_mul_of_dvd_right h3n 2))
    have hE_not : E ∉ BAD17_FIX := by
      simp only [BAD17_FIX, List.mem_cons, List.not_mem_nil, or_false]
      omega
    obtain ⟨T, hT, hTs⟩ := hcov_n E ⟨by omega, hE_not⟩
    exact pseudoperfect_of_excess_subset hab_n hT hTs

lemma bound_h3_pairs {e5 p3 e3 p4 e4 p5 e5' p6 e6 p7 e7' : ℕ}
    (he5 : 1 ≤ e5) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp3_cases : p3 = 11 ∨ p3 = 13 ∨ p3 = 17 ∨ p3 = 19)
    (he5_1_cases : e5 = 1 → p3 = 11 ∨ p3 = 13)
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hab_raw : 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') <
      4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7') :
    (e5 = 1 ∧ (p3, p4) ∈ PAIRS_E1) ∨ (2 ≤ e5 ∧ (p3, p4) ∈ PAIRS_E2) := by
  have hp3_11 : 11 ≤ p3 := by rcases hp3_cases with rfl | rfl | rfl | rfl <;> omega
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hp4_13 : 13 ≤ p4 := by omega
  by_cases he5_1 : e5 = 1
  · left; refine ⟨he5_1, ?_⟩
    have hps5 : powSum 5 e5 = 6 := by rw [he5_1]; decide
    have h5e : 5 ^ e5 = 5 := by rw [he5_1]; decide
    have hab_e1 : 2 * (15 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') <
        24 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7' := by
      have h1 : 3 * 5 ^ e5 = 15 := by rw [h5e]
      have h2 : 4 * powSum 5 e5 = 24 := by rw [hps5]
      simpa [h1, h2] using hab_raw
    have hle_next : ∀ {a b c d : ℕ}, a ≤ p4 → b ≤ p5 → c ≤ p6 → d ≤ p7 → 1 < a → 1 < b → 1 < c → 1 < d →
        2 * 15 * (p3 - 1) * (a - 1) * (b - 1) * (c - 1) * (d - 1) < 24 * p3 * a * b * c * d := by
      intro a b c d ha hb hc hd ha1 hb1 hc1 hd1
      have h4 := ab_tail4 hp4.one_lt hp5.one_lt hp6.one_lt hp7.one_lt ha1 hb1 hc1 hd1 ha hb hc hd hab_e1
      have hr3 := powSum_ratio_le (e := e3) hp3.one_lt hp3.one_lt le_rfl
      have hm1 := Nat.mul_lt_mul_of_pos_right h4 (show 0 < p3 - 1 by omega)
      have hm2 := Nat.mul_lt_mul_of_pos_left hr3 (show 0 < 24 * a * b * c * d by positivity)
      have hmul : (2 * 15 * (p3 - 1) * (a - 1) * (b - 1) * (c - 1) * (d - 1)) * p3 ^ e3 <
          (24 * p3 * a * b * c * d) * p3 ^ e3 := by
        have e1 : 2 * (15 * p3 ^ e3) * (a - 1) * (b - 1) * (c - 1) * (d - 1) * (p3 - 1) =
            (2 * 15 * (p3 - 1) * (a - 1) * (b - 1) * (c - 1) * (d - 1)) * p3 ^ e3 := by ring
        have e2 : 24 * powSum p3 e3 * a * b * c * d * (p3 - 1) =
            (24 * a * b * c * d) * (powSum p3 e3 * (p3 - 1)) := by ring
        have e3' : (24 * a * b * c * d) * (p3 ^ e3 * p3) = (24 * p3 * a * b * c * d) * p3 ^ e3 := by ring
        linarith only [hm1, hm2, e1, e2, e3']
      exact Nat.lt_of_mul_lt_mul_right hmul
    rcases he5_1_cases he5_1 with rfl | rfl
    · have hp4_le : p4 ≤ 23 := by
        by_contra hgt; push Not at hgt
        have h29 : 29 ≤ p4 := by
          by_contra hlt; push Not at hlt; interval_cases p4 <;> norm_num at hp4
        have h31 : 31 ≤ p5 := by omega
        have h37 : 37 ≤ p6 := by
          by_contra hlt; push Not at hlt; have : 33 ≤ p6 := by omega
          interval_cases p6 <;> norm_num at hp6
        have h41 : 41 ≤ p7 := by
          by_contra hlt; push Not at hlt; have : 39 ≤ p7 := by omega
          interval_cases p7 <;> norm_num at hp7
        have := hle_next h29 h31 h37 h41 (by decide) (by decide) (by decide) (by decide)
        omega
      interval_cases p4 <;> first | (simp [PAIRS_E1]; done) | (exfalso; norm_num at hp4)
    · have hp4_le : p4 ≤ 19 := by
        by_contra hgt; push Not at hgt
        have h23 : 23 ≤ p4 := by
          by_contra hlt; push Not at hlt; have : 20 ≤ p4 := by omega
          interval_cases p4 <;> norm_num at hp4
        have h29 : 29 ≤ p5 := by
          by_contra hlt; push Not at hlt; have : 25 ≤ p5 := by omega
          interval_cases p5 <;> norm_num at hp5
        have h31 : 31 ≤ p6 := by omega
        have h37 : 37 ≤ p7 := by
          by_contra hlt; push Not at hlt; have : 33 ≤ p7 := by omega
          interval_cases p7 <;> norm_num at hp7
        have := hle_next h23 h29 h31 h37 (by decide) (by decide) (by decide) (by decide)
        omega
      have hp4_ge17 : 17 ≤ p4 := by
        by_contra hlt
        have h15 : p4 = 15 := by omega
        subst h15; exact absurd hp4 (by decide)
      interval_cases p4 <;> first | (simp [PAIRS_E1]; done) | (exfalso; norm_num at hp4)
  · right; refine ⟨by omega, ?_⟩
    have hle_next : ∀ {a b c d : ℕ}, a ≤ p4 → b ≤ p5 → c ≤ p6 → d ≤ p7 → 1 < a → 1 < b → 1 < c → 1 < d →
        2 * 3 * 4 * (p3 - 1) * (a - 1) * (b - 1) * (c - 1) * (d - 1) < 4 * 5 * p3 * a * b * c * d := by
      intro a b c d ha hb hc hd ha1 hb1 hc1 hd1
      have h4 := ab_tail4 hp4.one_lt hp5.one_lt hp6.one_lt hp7.one_lt ha1 hb1 hc1 hd1 ha hb hc hd hab_raw
      have hr3 := powSum_ratio_le (e := e3) hp3.one_lt hp3.one_lt le_rfl
      have hr5 := powSum_ratio_le (e := e5) (by decide : 1 < 5) (by decide : 1 < 5) le_rfl
      have hm1 := Nat.mul_lt_mul_of_pos_right h4 (show 0 < (p3 - 1) * 4 by omega)
      have hm2 : (4 * powSum 5 e5 * powSum p3 e3 * a * b * c * d) * ((p3 - 1) * 4) <
          (4 * 5 * p3 * a * b * c * d) * (5 ^ e5 * p3 ^ e3) := by
        have ha_pos : 0 < 4 * a * b * c * d := by positivity
        have step1 : (powSum 5 e5 * 4) * (powSum p3 e3 * (p3 - 1)) < (5 ^ e5 * 5) * (p3 ^ e3 * p3) :=
          Nat.mul_lt_mul_of_lt_of_lt hr5 hr3
        have step2 := Nat.mul_lt_mul_of_pos_left step1 ha_pos
        have e1 : (4 * powSum 5 e5 * powSum p3 e3 * a * b * c * d) * ((p3 - 1) * 4) =
            (4 * a * b * c * d) * ((powSum 5 e5 * 4) * (powSum p3 e3 * (p3 - 1))) := by ring
        have e2 : (4 * a * b * c * d) * ((5 ^ e5 * 5) * (p3 ^ e3 * p3)) =
            (4 * 5 * p3 * a * b * c * d) * (5 ^ e5 * p3 ^ e3) := by ring
        linarith only [step2, e1, e2]
      have e0 : 2 * (3 * 5 ^ e5 * p3 ^ e3) * (a - 1) * (b - 1) * (c - 1) * (d - 1) * ((p3 - 1) * 4) =
          (2 * 3 * 4 * (p3 - 1) * (a - 1) * (b - 1) * (c - 1) * (d - 1)) * (5 ^ e5 * p3 ^ e3) := by ring
      have hmul : (2 * 3 * 4 * (p3 - 1) * (a - 1) * (b - 1) * (c - 1) * (d - 1)) * (5 ^ e5 * p3 ^ e3) <
          (4 * 5 * p3 * a * b * c * d) * (5 ^ e5 * p3 ^ e3) := by linarith only [hm1, hm2, e0]
      exact Nat.lt_of_mul_lt_mul_right hmul
    rcases hp3_cases with rfl | rfl | rfl | rfl
    · have hp4_le : p4 ≤ 41 := by
        by_contra hgt; push Not at hgt
        have h43 : 43 ≤ p4 := by omega
        have h47 : 47 ≤ p5 := by
          by_contra hlt; push Not at hlt; have : 45 ≤ p5 := by omega
          interval_cases p5 <;> norm_num at hp5
        have h53 : 53 ≤ p6 := by
          by_contra hlt; push Not at hlt; have : 49 ≤ p6 := by omega
          interval_cases p6 <;> norm_num at hp6
        have h59 : 59 ≤ p7 := by
          by_contra hlt; push Not at hlt; have : 55 ≤ p7 := by omega
          interval_cases p7 <;> norm_num at hp7
        have := hle_next h43 h47 h53 h59 (by decide) (by decide) (by decide) (by decide)
        omega
      interval_cases p4 <;> first | (simp [PAIRS_E2]; done) | (exfalso; norm_num at hp4)
    · have hp4_le : p4 ≤ 31 := by
        by_contra hgt; push Not at hgt
        have h37 : 37 ≤ p4 := by
          by_contra hlt; push Not at hlt; have : 33 ≤ p4 := by omega
          interval_cases p4 <;> norm_num at hp4
        have h41 : 41 ≤ p5 := by
          by_contra hlt; push Not at hlt; have : 39 ≤ p5 := by omega
          interval_cases p5 <;> norm_num at hp5
        have h43 : 43 ≤ p6 := by omega
        have h47 : 47 ≤ p7 := by
          by_contra hlt; push Not at hlt; have : 45 ≤ p7 := by omega
          interval_cases p7 <;> norm_num at hp7
        have := hle_next h37 h41 h43 h47 (by decide) (by decide) (by decide) (by decide)
        omega
      have hp4_ge17 : 17 ≤ p4 := by
        by_contra hlt
        have h15 : p4 = 15 := by omega
        subst h15; exact absurd hp4 (by decide)
      interval_cases p4 <;> first | (simp [PAIRS_E2]; done) | (exfalso; norm_num at hp4)
    · have hp4_le : p4 ≤ 23 := by
        by_contra hgt; push Not at hgt
        have h29 : 29 ≤ p4 := by
          by_contra hlt; push Not at hlt; have : 25 ≤ p4 := by omega
          interval_cases p4 <;> norm_num at hp4
        have h31 : 31 ≤ p5 := by omega
        have h37 : 37 ≤ p6 := by
          by_contra hlt; push Not at hlt; have : 33 ≤ p6 := by omega
          interval_cases p6 <;> norm_num at hp6
        have h41 : 41 ≤ p7 := by
          by_contra hlt; push Not at hlt; have : 39 ≤ p7 := by omega
          interval_cases p7 <;> norm_num at hp7
        have := hle_next h29 h31 h37 h41 (by decide) (by decide) (by decide) (by decide)
        omega
      have hp4_ge19 : 19 ≤ p4 := by omega
      interval_cases p4 <;> first | (simp [PAIRS_E2]; done) | (exfalso; norm_num at hp4)
    · have hp4_le : p4 ≤ 23 := by
        by_contra hgt; push Not at hgt
        have h29 : 29 ≤ p4 := by
          by_contra hlt; push Not at hlt; have : 25 ≤ p4 := by omega
          interval_cases p4 <;> norm_num at hp4
        have h31 : 31 ≤ p5 := by omega
        have h37 : 37 ≤ p6 := by
          by_contra hlt; push Not at hlt; have : 33 ≤ p6 := by omega
          interval_cases p6 <;> norm_num at hp6
        have h41 : 41 ≤ p7 := by
          by_contra hlt; push Not at hlt; have : 39 ≤ p7 := by omega
          interval_cases p7 <;> norm_num at hp7
        have := hle_next h29 h31 h37 h41 (by decide) (by decide) (by decide) (by decide)
        omega
      have hp4_ge23 : 23 ≤ p4 := by
        by_contra hlt
        have h21 : p4 = 21 := by omega
        subst h21; exact absurd hp4 (by decide)
      have : p4 = 23 := by omega
      subst this; simp [PAIRS_E2]

lemma close_13_19_e1 {n e3 e4 p5 e5' p6 e6 p7 e7' : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp45 : 19 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hn_eq : n = 3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7')
    (hsig_w6 : sigma 1 (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6) =
      4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum p5 e5' * powSum p6 e6)
    (hsig_n : sigma 1 n =
      4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hcop_w5_p6p : Nat.Coprime (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5') p6)
    (hcop_w6_p7 : Nat.Coprime (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6) (p7 ^ e7'))
    (hcop_w6_p7p : Nat.Coprime (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6) p7)
    (hdef_w4 : 4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 < 2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4))
    (hdef_w5 : 4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum p5 e5' <
      2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5'))
    (hdef_w6 : 4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum p5 e5' * powSum p6 e6 <
      2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6))
    (hD6_mod4 : (2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6) -
      4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum p5 e5' * powSum p6 e6) % 4 = 2)
    (hdef_prev7 : ∀ j, j < e7' →
      4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 j <
      2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ j))
    (hab_raw : 2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') <
      4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2) (hE_mod3 : (sigma 1 n - 2 * n) % 3 = 0)
    (hp6_bound : 6 * p6 + 55 < 81 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5') / 100)
    (hw6_ge : 692835 ≤ 3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * p5 ^ e5' * p6 ^ e6) :
    n.Pseudoperfect := by
  set w4 := 3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4
  set w5 := w4 * p5 ^ e5'
  set w6 := w5 * p6 ^ e6
  set s4 := 4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4
  set s5 := s4 * powSum p5 e5'
  set s6 := s5 * powSum p6 e6
  set E := sigma 1 n - 2 * n
  have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e3))
    (pow_pos (by decide) e4)) (pow_pos hp5.pos e5')
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hp5_cases : p5 = 23 ∨ p5 = 29 := by
    have hp5_le : p5 ≤ 29 := by
      by_contra hgt; push Not at hgt
      have h31 : 31 ≤ p5 := by omega
      have h37 : 37 ≤ p6 := by
        by_contra hlt; push Not at hlt; have : 33 ≤ p6 := by omega
        interval_cases p6 <;> norm_num at hp6
      have h41 : 41 ≤ p7 := by
        by_contra hlt; push Not at hlt; have : 39 ≤ p7 := by omega
        interval_cases p7 <;> norm_num at hp7
      have h3 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt (by decide : 1 < 31) (by decide : 1 < 37)
        (by decide : 1 < 41) h31 h37 h41 hab_raw
      have hr3 := powSum_ratio_le (e := e3) (by decide : 1 < 13) (by decide : 1 < 13) le_rfl
      have hr4 := powSum_ratio_le (e := e4) (by decide : 1 < 19) (by decide : 1 < 19) le_rfl
      have hps5 : powSum 5 1 = 6 := by decide
      have hmul : (2 * 15 * 12 * 18 * 30 * 36 * 40) * (13 ^ e3 * 19 ^ e4) <
          (24 * 13 * 19 * 31 * 37 * 41) * (13 ^ e3 * 19 ^ e4) := by
        have hm1 := Nat.mul_lt_mul_of_pos_right h3 (by decide : 0 < 12 * 18)
        have hm2 := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr3 hr4)
          (by decide : 0 < 24 * 31 * 37 * 41)
        have e1 : 2 * w4 * (31 - 1) * (37 - 1) * (41 - 1) * (12 * 18) =
            (2 * 15 * 12 * 18 * 30 * 36 * 40) * (13 ^ e3 * 19 ^ e4) := by dsimp [w4]; ring
        have e2 : s4 * 31 * 37 * 41 * (12 * 18) =
            (24 * 31 * 37 * 41) * ((powSum 13 e3 * 12) * (powSum 19 e4 * 18)) := by dsimp [s4]; rw [hps5]; ring
        have e3' : (24 * 31 * 37 * 41) * ((13 ^ e3 * 13) * (19 ^ e4 * 19)) =
            (24 * 13 * 19 * 31 * 37 * 41) * (13 ^ e3 * 19 ^ e4) := by ring
        linarith only [hm1, hm2, e1, e2, e3']
      have := Nat.lt_of_mul_lt_mul_right hmul
      omega
    have hp5_ge23 : 23 ≤ p5 := by
      by_contra hlt
      have h21 : p5 = 21 := by omega
      subst h21; exact absurd hp5 (by decide)
    interval_cases p5 <;> first | (simp; done) | (exfalso; norm_num at hp5)
  have hsw6 : w6 < LIM6 → 18 ≤ 2 * w6 - s6 := fun hlt =>
    h3_small_w6_d6_ge18 (by decide) he3 he4 he5' he6 (by decide) (by decide) hp5 hp6 (by decide) (by decide) hp45 hp56
      (Or.inl ⟨rfl, by simp [PAIRS_SW6_E1]⟩) hlt hdef_w4 hdef_w5 hdef_w6
  have hn_gt29 : 29 < n := by
    have hp7_ge : 1 ≤ p7 ^ e7' := pow_pos hp7.pos e7'
    have hle : w6 ≤ w6 * p7 ^ e7' := Nat.le_mul_of_pos_right w6 hp7_ge
    rw [hn_eq]; omega
  have hclose5 : ∀ {U5 : ℕ}, E ∉ BAD13_E1 → CovBad BAD13_E1 w5 U5 → 81 * w5 ≤ 100 * U5 → n.Pseudoperfect := by
    intro U5 hEnb hcov5 hrat5
    have hstep6 : (3 + 1) * p6 + 49 ≤ U5 := by omega
    have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop_w5_p6p hcov5 bad_le_bad13_e1 bad_run_bad13_e1 hstep6 e6
    set U6 := p6 ^ e6 * U5
    have hrat6 : 81 * w6 ≤ 100 * U6 := by
      have := Nat.mul_le_mul_left (p6 ^ e6) hrat5
      change 81 * (w5 * p6 ^ e6) ≤ 100 * (p6 ^ e6 * U5)
      linarith only [this, show p6 ^ e6 * (81 * w5) = 81 * (w5 * p6 ^ e6) by ring,
        show p6 ^ e6 * (100 * U5) = 100 * (p6 ^ e6 * U5) by ring]
    exact close_w6_p7 hab_n hsize hp7 (by omega) he7' hw6_pos hw6_ge hcop_w6_p7 hcop_w6_p7p
      hn_eq hsig_w6 hsig_n hdef_w6 hD6_mod4 hdef_prev7 hab_raw (by decide) (by decide)
      bad_le_bad13_e1 bad_run_bad13_e1 (by decide) (Or.inr hsw6) hEnb hcov6 hrat6
  rcases hp5_cases with rfl | rfl
  · by_cases hE30 : E = 30
    · by_cases hp6_29 : p6 = 29
      · subst hp6_29
        have h29dvd : 29 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) w5) _
        exact close_E30_of_29_dvd hab_n h29dvd hn_gt29 hE30
      · have hp6_31 : 31 ≤ p6 := by
          by_contra hlt; push Not at hlt; have : 25 ≤ p6 := by omega
          interval_cases p6 <;> first | omega | (exfalso; exact absurd hp6 (by decide))
        have hp6_le43 : p6 ≤ 43 := by
          by_contra hgt; push Not at hgt
          have h47 : 47 ≤ p6 := by
            by_contra hlt; push Not at hlt; have : 45 ≤ p6 := by omega
            interval_cases p6 <;> norm_num at hp6
          have h53 : 53 ≤ p7 := by
            by_contra hlt; push Not at hlt; have : 49 ≤ p7 := by omega
            interval_cases p7 <;> norm_num at hp7
          have h2 := ab_tail2 hp6.one_lt hp7.one_lt (by decide : 1 < 47) (by decide : 1 < 53) h47 h53 hab_raw
          have hr3 := powSum_ratio_le (e := e3) (by decide : 1 < 13) (by decide : 1 < 13) le_rfl
          have hr4 := powSum_ratio_le (e := e4) (by decide : 1 < 19) (by decide : 1 < 19) le_rfl
          have hr5 := powSum_ratio_le (e := e5') (by decide : 1 < 23) (by decide : 1 < 23) le_rfl
          have hps5 : powSum 5 1 = 6 := by decide
          have hmul : (2 * 15 * 12 * 18 * 22 * 46 * 52) * (13 ^ e3 * 19 ^ e4 * 23 ^ e5') <
              (24 * 13 * 19 * 23 * 47 * 53) * (13 ^ e3 * 19 ^ e4 * 23 ^ e5') := by
            have hm1 := Nat.mul_lt_mul_of_pos_right h2 (by decide : 0 < 12 * 18 * 22)
            have hm2 := Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hr3 hr4) hr5)
              (by decide : 0 < 24 * 47 * 53)
            have e1 : 2 * w5 * (47 - 1) * (53 - 1) * (12 * 18 * 22) =
                (2 * 15 * 12 * 18 * 22 * 46 * 52) * (13 ^ e3 * 19 ^ e4 * 23 ^ e5') := by dsimp [w5, w4]; ring
            have e2 : s5 * 47 * 53 * (12 * 18 * 22) =
                (24 * 47 * 53) * ((powSum 13 e3 * 12) * (powSum 19 e4 * 18) * (powSum 23 e5' * 22)) := by
              dsimp [s5, s4]; rw [hps5]; ring
            have e3' : (24 * 47 * 53) * ((13 ^ e3 * 13) * (19 ^ e4 * 19) * (23 ^ e5' * 23)) =
                (24 * 13 * 19 * 23 * 47 * 53) * (13 ^ e3 * 19 ^ e4 * 23 ^ e5') := by ring
            linarith only [hm1, hm2, e1, e2, e3']
          have := Nat.lt_of_mul_lt_mul_right hmul
          omega
        have hp6_mem : p6 ∈ ([31, 37, 41, 43] : List ℕ) := by
          interval_cases p6 <;> first | (simp; done) | (exfalso; norm_num at hp6)
        have hne30 := h3_e30_ne30 he3 he4 he5' he6 he7' hp6 hp7 hp67 hp6_mem
          (by rwa [← hn_eq]) hdef_w5 hdef_w6 hab_raw hdef_prev7
        have hE_eq : E = 4 * powSum 5 1 * powSum 13 e3 * powSum 19 e4 * powSum 23 e5' * powSum p6 e6 * powSum p7 e7' -
            2 * (3 * 5 ^ 1 * 13 ^ e3 * 19 ^ e4 * 23 ^ e5' * p6 ^ e6 * p7 ^ e7') := by
          dsimp only [E]; rw [hsig_n, hn_eq]
        exact absurd (hE_eq ▸ hE30) hne30
    · obtain ⟨U5, hcov5, hrat5, _⟩ := covBad_base_e1_13_19_23 he3 he4 he5'
      exact hclose5 (by simp [BAD13_E1]; omega) hcov5 hrat5
  · by_cases hE30 : E = 30
    · have h29dvd : 29 ∣ n := by
        rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) w4) _) _
      exact close_E30_of_29_dvd hab_n h29dvd hn_gt29 hE30
    · obtain ⟨U5, hcov5, hrat5, _⟩ := covBad_base_e1_13_19_29 he3 he4 he5'
      exact hclose5 (by simp [BAD13_E1]; omega) hcov5 hrat5

lemma not_mem_bad11_of_notSmall {E : ℕ} (h4 : E % 4 = 2) (hns : NotSmallE E) : E ∉ BAD11 := by
  unfold NotSmallE at hns; simp [BAD11]; omega

lemma not_mem_bad13_e2_of_notSmall {E : ℕ} (h4 : E % 4 = 2) (hns : NotSmallE E) : E ∉ BAD13_E2 := by
  unfold NotSmallE at hns; simp [BAD13_E2]; omega

lemma not_mem_bad17_e2_of_notSmall {E : ℕ} (h4 : E % 4 = 2) (hns : NotSmallE E) : E ∉ BAD17_E2 := by
  unfold NotSmallE at hns; simp [BAD17_E2]; omega

lemma pairs_e2_split {p3 p4 : ℕ} (hmem2 : (p3, p4) ∈ PAIRS_E2) :
    (p3 = 11 ∧ p4 ∈ P4_11) ∨ (p3 = 13 ∧ p4 ∈ P4_13) ∨ (p3 = 17 ∧ p4 ∈ P4_17) ∨ (p3 = 19 ∧ p4 ∈ P4_19) := by
  simp only [PAIRS_E2, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hmem2
  rcases hmem2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P4_11, P4_13, P4_17, P4_19]

lemma close_e2_all {n e5 p3 e3 p4 e4 p5 e5' p6 e6 p7 e7' : ℕ}
    (he5_2 : 2 ≤ e5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hsize : n < LIMIT)
    (hn_eq : n = 3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7')
    (hsig_n : sigma 1 n = 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hdef_w4 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 < 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4))
    (hdef_w5 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' <
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5'))
    (hdef_w6 : 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 <
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6))
    (hab_raw : 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') <
      4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hdef_prev7 : ∀ j, j < e7' →
      4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 j <
      2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ j))
    (h3n : 3 ∣ n) (hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2)
    (hmem2 : (p3, p4) ∈ PAIRS_E2)
    (hclose_from_w4 : ∀ {bad : List ℕ} {H step U4 : ℕ},
      H ≤ 55 → step ≤ 5 →
      (∀ b ∈ bad, b ≤ H) → (∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad) →
      (∀ a ∈ ([0, 1, 3, 4, 5, 6, 8, 9] : List ℕ), a ∉ bad) →
      (step = 1 ∨ (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIM6 →
        18 ≤ 2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) -
          4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6)) →
      (sigma 1 n - 2 * n) ∉ bad → CovBad bad (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) U4 →
      81 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4) ≤ 100 * U4 → n.Pseudoperfect) :
    n.Pseudoperfect := by
  have hp3_mem := pairs_e2_split hmem2
  set E := sigma 1 n - 2 * n
  have hnot_small : NotSmallE E := by
    by_cases h3sn : 3 ∣ sigma 1 n
    · have hE3 : E % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h3sn (dvd_mul_of_dvd_right h3n 2))
      unfold NotSmallE; omega
    · have hdef_prev' : ∀ j, j < e7' →
          4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 j <
          2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * powSum 1 0 * p5 ^ e5' * p6 ^ e6 * p7 ^ j) := by
        intro j hj; simpa [powSum] using hdef_prev7 j hj
      have hres := h3_esmall_all he5_2 he3 he4 he5' he6 he7' hp3 hp4 hp5 hp6 hp7 hp3_mem
        hp34 hp45 hp56 hp67 (by rwa [← hn_eq]) hdef_w4 hdef_w5 hdef_w6 hab_raw hdef_prev' (by rwa [← hsig_n])
      have hE_eq : E = 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7' -
          2 * (3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') := by
        dsimp only [E]; rw [hsig_n, hn_eq]
      rwa [hE_eq]
  rcases hp3_mem with ⟨rfl, hp4m⟩ | ⟨rfl, hp4m⟩ | ⟨rfl, hp4m⟩ | ⟨rfl, hp4m⟩
  · have hp4_or : p4 = 13 ∨ p4 = 17 ∨ p4 = 19 ∨ p4 = 23 ∨ p4 = 29 ∨ p4 = 31 ∨ p4 = 37 ∨ p4 = 41 := by
      simpa [P4_11] using hp4m
    obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e2_p11 he5_2 he3 he4 hp4_or
    exact hclose_from_w4 (by decide) (by decide) bad_le_bad11 bad_run_bad11 (by decide) (Or.inl rfl)
      (not_mem_bad11_of_notSmall hE_mod4 hnot_small) hcov4 hrat4
  · have hp4_or : p4 = 17 ∨ p4 = 19 ∨ p4 = 23 ∨ p4 = 29 ∨ p4 = 31 := by simpa [P4_13] using hp4m
    obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e2_p13 he5_2 he3 he4 hp4_or
    have hp4_17 : 17 ≤ p4 := by rcases hp4_or with rfl|rfl|rfl|rfl|rfl <;> omega
    have hp34_sw : (13, p4) ∈ PAIRS_SW6_E2 := by rcases hp4_or with rfl|rfl|rfl|rfl|rfl <;> decide
    have hsw6 : 3 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIM6 →
        18 ≤ 2 * (3 * 5 ^ e5 * 13 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) -
          4 * powSum 5 e5 * powSum 13 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 := fun hlt =>
      h3_small_w6_d6_ge18 (by omega) he3 he4 he5' he6 hp3 hp4 hp5 hp6 (by decide) hp4_17
        hp45 hp56 (Or.inr ⟨he5_2, hp34_sw⟩) hlt hdef_w4 hdef_w5 hdef_w6
    exact hclose_from_w4 (by decide) (by decide) bad_le_bad13_e2 bad_run_bad13_e2 (by decide) (Or.inr hsw6)
      (not_mem_bad13_e2_of_notSmall hE_mod4 hnot_small) hcov4 hrat4
  · have hp34_or : (17 = 17 ∧ p4 = 19) ∨ (17 = 17 ∧ p4 = 23) ∨ (17 = 19 ∧ p4 = 23) := by
      simp only [P4_17, List.mem_cons, List.not_mem_nil, or_false] at hp4m
      rcases hp4m with rfl | rfl <;> simp
    obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e2_p1719 he5_2 he3 he4 hp34_or
    have hp34_sw : (17, p4) ∈ PAIRS_SW6_E2 := by
      rcases hp34_or with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · decide
      · decide
      · omega
    have hsw6 : 3 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIM6 →
        18 ≤ 2 * (3 * 5 ^ e5 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) -
          4 * powSum 5 e5 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 := fun hlt =>
      h3_small_w6_d6_ge18 (by omega) he3 he4 he5' he6 hp3 hp4 hp5 hp6 (by decide) (by omega) hp45 hp56
        (Or.inr ⟨he5_2, hp34_sw⟩) hlt hdef_w4 hdef_w5 hdef_w6
    exact hclose_from_w4 (by decide) (by decide) bad_le_bad17_e2 bad_run_bad17_e2 (by decide) (Or.inr hsw6)
      (not_mem_bad17_e2_of_notSmall hE_mod4 hnot_small) hcov4 hrat4
  · have hp4_eq : p4 = 23 := by simpa [P4_19] using hp4m
    subst hp4_eq
    obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e2_p1719 he5_2 he3 he4 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hsw6 : 3 * 5 ^ e5 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5' * p6 ^ e6 < LIM6 →
        18 ≤ 2 * (3 * 5 ^ e5 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5' * p6 ^ e6) -
          4 * powSum 5 e5 * powSum 19 e3 * powSum 23 e4 * powSum p5 e5' * powSum p6 e6 := fun hlt =>
      h3_small_w6_d6_ge18 (by omega) he3 he4 he5' he6 hp3 hp4 hp5 hp6 (by decide) (by decide) hp45 hp56
        (Or.inr ⟨he5_2, by decide⟩) hlt hdef_w4 hdef_w5 hdef_w6
    exact hclose_from_w4 (by decide) (by decide) bad_le_bad17_e2 bad_run_bad17_e2 (by decide) (Or.inr hsw6)
      (not_mem_bad17_e2_of_notSmall hE_mod4 hnot_small) hcov4 hrat4

lemma main_factored {n e5 p3 e3 p4 e4 p5 e5' p6 e6 p7 e7' : ℕ}
    (hsize : n < LIMIT) (hodd : Odd n) (hab_n : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he5 : 1 ≤ e5) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp3_cases : p3 = 11 ∨ p3 = 13 ∨ p3 = 17 ∨ p3 = 19)
    (he5_1_cases : e5 = 1 → p3 = 11 ∨ p3 = 13)
    (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hn_eq : n = 3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') :
    n.Pseudoperfect := by
  have hp3_11 : 11 ≤ p3 := by rcases hp3_cases with rfl | rfl | rfl | rfl <;> omega
  have hp3_odd : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hp4_13 : 13 ≤ p4 := by omega
  have hp5_17 : 17 ≤ p5 := by
    by_contra hlt
    have h15 : p5 = 15 := by omega
    subst h15; exact absurd hp5 (by decide)
  have hp6_19 : 19 ≤ p6 := by omega
  have hp7_23 : 23 ≤ p7 := by
    by_contra hlt
    have h21 : p7 = 21 := by omega
    subst h21; exact absurd hp7 (by decide)
  have hcop_35 : Nat.Coprime 3 (5 ^ e5) := (by decide : Nat.Coprime 3 5).pow_right e5
  have hcop_w2_p3 : Nat.Coprime (3 * 5 ^ e5) (p3 ^ e3) :=
    Nat.Coprime.mul_left (by simpa using coprime_pow_of_lt Nat.prime_three hp3 (by omega) (a := 1) (b := e3))
      (coprime_pow_of_lt Nat.prime_five hp3 (by omega))
  set w3 := 3 * 5 ^ e5 * p3 ^ e3
  have hcop_w3_p4 : Nat.Coprime w3 (p4 ^ e4) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (by simpa using coprime_pow_of_lt Nat.prime_three hp4 (by omega) (a := 1) (b := e4))
        (coprime_pow_of_lt Nat.prime_five hp4 (by omega)))
      (coprime_pow_of_lt hp3 hp4 hp34)
  set w4 := w3 * p4 ^ e4
  have hcop_w4_p5 : Nat.Coprime w4 (p5 ^ e5') :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (by simpa using coprime_pow_of_lt Nat.prime_three hp5 (by omega) (a := 1) (b := e5'))
        (coprime_pow_of_lt Nat.prime_five hp5 (by omega)))
      (coprime_pow_of_lt hp3 hp5 (lt_trans hp34 hp45))) (coprime_pow_of_lt hp4 hp5 hp45)
  have hcop_w4_p5p : Nat.Coprime w4 p5 := Nat.Coprime.coprime_dvd_right (dvd_pow_self p5 (by omega)) hcop_w4_p5
  set w5 := w4 * p5 ^ e5'
  have hcop_w5_p6 : Nat.Coprime w5 (p6 ^ e6) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (by simpa using coprime_pow_of_lt Nat.prime_three hp6 (by omega) (a := 1) (b := e6))
        (coprime_pow_of_lt Nat.prime_five hp6 (by omega)))
      (coprime_pow_of_lt hp3 hp6 (lt_trans hp34 (lt_trans hp45 hp56))))
      (coprime_pow_of_lt hp4 hp6 (lt_trans hp45 hp56))) (coprime_pow_of_lt hp5 hp6 hp56)
  have hcop_w5_p6p : Nat.Coprime w5 p6 := Nat.Coprime.coprime_dvd_right (dvd_pow_self p6 (by omega)) hcop_w5_p6
  set w6 := w5 * p6 ^ e6
  have hcop_w6_p7 : Nat.Coprime w6 (p7 ^ e7') :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (by simpa using coprime_pow_of_lt Nat.prime_three hp7 (by omega) (a := 1) (b := e7'))
        (coprime_pow_of_lt Nat.prime_five hp7 (by omega)))
      (coprime_pow_of_lt hp3 hp7 (lt_trans hp34 (lt_trans hp45 (lt_trans hp56 hp67)))))
      (coprime_pow_of_lt hp4 hp7 (lt_trans hp45 (lt_trans hp56 hp67))))
      (coprime_pow_of_lt hp5 hp7 (lt_trans hp56 hp67))) (coprime_pow_of_lt hp6 hp7 hp67)
  have hcop_w6_p7p : Nat.Coprime w6 p7 := Nat.Coprime.coprime_dvd_right (dvd_pow_self p7 (by omega)) hcop_w6_p7
  set s4 := 4 * powSum 5 e5 * powSum p3 e3 * powSum p4 e4
  set s5 := s4 * powSum p5 e5'
  set s6 := s5 * powSum p6 e6
  have hsig3 : sigma 1 3 = 4 := by
    rw [show (3 : ℕ) = 3 ^ 1 by decide, ← powSum_eq_sigma Nat.prime_three]; decide
  have hsig_w4 : sigma 1 w4 = s4 := by
    dsimp [w4, w3, s4]
    rw [sigma_mul_coprime hcop_w3_p4, sigma_mul_coprime hcop_w2_p3, sigma_mul_coprime hcop_35,
      hsig3, ← powSum_eq_sigma Nat.prime_five, ← powSum_eq_sigma hp3, ← powSum_eq_sigma hp4]
  have hsig_w5 : sigma 1 w5 = s5 := by
    dsimp [w5, s5]; rw [sigma_mul_coprime hcop_w4_p5, hsig_w4, ← powSum_eq_sigma hp5]
  have hsig_w6 : sigma 1 w6 = s6 := by
    dsimp [w6, s6]; rw [sigma_mul_coprime hcop_w5_p6, hsig_w5, ← powSum_eq_sigma hp6]
  have hsig_n : sigma 1 n = s6 * powSum p7 e7' := by
    rw [hn_eq, sigma_mul_coprime hcop_w6_p7, hsig_w6, ← powSum_eq_sigma hp7]
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e5))
    (pow_pos hp3.pos e3)) (pow_pos hp4.pos e4)
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos hp5.pos e5')
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hdef_w4 : s4 < 2 * w4 := by
    have hdvd : w4 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right w4 _) _) _
    have hlt : w4 < n := by
      have h1 : 1 < p5 ^ e5' * p6 ^ e6 * p7 ^ e7' := by
        have : 17 * 19 * 23 ≤ p5 ^ e5' * p6 ^ e6 * p7 ^ e7' :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp5_17 (Nat.le_self_pow (by omega) p5))
            (le_trans hp6_19 (Nat.le_self_pow (by omega) p6))) (le_trans hp7_23 (Nat.le_self_pow (by omega) p7))
        omega
      have heq : n = w4 * (p5 ^ e5' * p6 ^ e6 * p7 ^ e7') := by rw [hn_eq]; dsimp [w6, w5]; ring
      rw [heq]; exact lt_mul_of_one_lt_right hw4_pos h1
    have := deficient_sigma_lt (hprim w4 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    rwa [hsig_w4] at this
  have hdef_w5 : s5 < 2 * w5 := by
    have hdvd : w5 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right w5 _) _
    have hlt : w5 < n := by
      have h1 : 1 < p6 ^ e6 * p7 ^ e7' := by
        have : 19 * 23 ≤ p6 ^ e6 * p7 ^ e7' :=
          Nat.mul_le_mul (le_trans hp6_19 (Nat.le_self_pow (by omega) p6)) (le_trans hp7_23 (Nat.le_self_pow (by omega) p7))
        omega
      have heq : n = w5 * (p6 ^ e6 * p7 ^ e7') := by rw [hn_eq]; dsimp [w6]; ring
      rw [heq]; exact lt_mul_of_one_lt_right hw5_pos h1
    have := deficient_sigma_lt (hprim w5 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    rwa [hsig_w5] at this
  have hdef_w6 : s6 < 2 * w6 := by
    have hdvd : w6 ∣ n := by rw [hn_eq]; exact dvd_mul_right w6 _
    have hlt : w6 < n := by
      rw [hn_eq]; exact lt_mul_of_one_lt_right hw6_pos (lt_of_lt_of_le (by omega : 1 < p7) (Nat.le_self_pow (by omega) p7))
    have := deficient_sigma_lt (hprim w6 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    rwa [hsig_w6] at this
  have hdef_prev7 : ∀ j, j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j) := by
    intro j hj
    have hdvd : w6 * p7 ^ j ∣ n := by rw [hn_eq]; exact Nat.mul_dvd_mul_left w6 (Nat.pow_dvd_pow p7 (le_of_lt hj))
    have hlt : w6 * p7 ^ j < n := by
      rw [hn_eq]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp7.one_lt hj) hw6_pos
    have hcop_j : Nat.Coprime w6 (p7 ^ j) := hcop_w6_p7p.pow_right j
    have hsig_j : sigma 1 (w6 * p7 ^ j) = s6 * powSum p7 j := by
      rw [sigma_mul_coprime hcop_j, hsig_w6, ← powSum_eq_sigma hp7]
    have := deficient_sigma_lt (hprim (w6 * p7 ^ j) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    rwa [hsig_j] at this
  have hab1 : 2 * n < sigma 1 n := by
    have h := Nat.abundant_iff_sum_divisors.mp hab_n; rwa [sigma_one_apply]
  have hab_raw : 2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7' := by rwa [← hn_eq, ← hsig_n]
  have hodd_w6 : Odd w6 := by
    rw [hn_eq] at hodd; exact (Nat.odd_mul.mp hodd).1
  have h4_s6 : 4 ∣ s6 := by
    dsimp [s6, s5, s4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 4 _) _) _) _) _
  have h4_sn : 4 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h4_s6 _
  have hD6_mod4 : (2 * w6 - s6) % 4 = 2 := (mod4_sub_of_dvd4_odd h4_s6 hodd_w6).2 hdef_w6
  set E := sigma 1 n - 2 * n
  have hE_mod4 : E % 4 = 2 := (mod4_sub_of_dvd4_odd h4_sn hodd).1 hab1
  have hw4_ge : 2145 ≤ w4 := by
    have : 3 * 5 * 11 * 13 ≤ w4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow (by omega) 5))
        (le_trans hp3_11 (Nat.le_self_pow (by omega) p3))) (le_trans hp4_13 (Nat.le_self_pow (by omega) p4))
    omega
  have hw5_ge : 36465 ≤ w5 := by
    have : 2145 * 17 ≤ w4 * p5 ^ e5' := Nat.mul_le_mul hw4_ge (le_trans hp5_17 (Nat.le_self_pow (by omega) p5))
    omega
  have hw6_ge : 692835 ≤ w6 := by
    have : 36465 * 19 ≤ w5 * p6 ^ e6 := Nat.mul_le_mul hw5_ge (le_trans hp6_19 (Nat.le_self_pow (by omega) p6))
    omega
  have hlim4 : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT := by
    have : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4
        (le_trans (by omega) (Nat.le_self_pow (by omega) p5)))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p7))
    omega
  have hlim5 : w5 * (p5 + 2) * (p5 + 4) < LIMIT := by
    have : w5 * (p5 + 2) * (p5 + 4) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left w5 (le_trans (by omega) (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p7))
    omega
  have hpair_mem := bound_h3_pairs he5 hp3 hp4 hp5 hp6 hp7 hp3_cases he5_1_cases hp34 hp45 hp56 hp67 hab_raw
  obtain ⟨hD4_ge258, hD5_all⟩ := h3_d4_d5_bounds he5 hp3 hp4 he3 he4 hp3_11 hp4_13 hpair_mem hlim4 hdef_w4
  have hD4_tail3 : (2 * w4 - s4) * (p5 - 1) < 3 * s4 := by
    have hab3 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt (by omega : 1 < p5) (by omega : 1 < p5 + 2)
      (by omega : 1 < p5 + 4) le_rfl (by omega) (by omega) (by simpa [w6, w5, s6, s5] using hab_raw)
    have h1 : p5 + 2 - 1 = p5 + 1 := by omega
    have h2 : p5 + 4 - 1 = p5 + 3 := by omega
    rw [h1, h2] at hab3
    exact d_bound_tail3 hdef_w4 (by omega) hab3
  have hD5_ge86 : 86 ≤ 2 * w5 - s5 :=
    hD5_all p5 e5' hp5 hp45 (by omega) he5' hlim5 hdef_w5 hD4_tail3
  have hD5_tail2 : (2 * w5 - s5) * (p6 - 1) < 2 * s5 := by
    have hab2 := ab_tail2 hp6.one_lt hp7.one_lt (by omega : 1 < p6) (by omega : 1 < p6 + 2)
      le_rfl (by omega) (by simpa [w6, s6] using hab_raw)
    have h1 : p6 + 2 - 1 = p6 + 1 := by omega
    rw [h1] at hab2
    exact d_bound_tail2 hdef_w5 (by omega) hab2
  have hp5_bound : 6 * p5 + 55 < 81 * w4 / 100 := by
    have h1 : 258 * (p5 - 1) ≤ (2 * w4 - s4) * (p5 - 1) := Nat.mul_le_mul_right _ hD4_ge258
    omega
  have hp6_bound : 6 * p6 + 55 < 81 * w5 / 100 := by
    have h1 : 86 * (p6 - 1) ≤ (2 * w5 - s5) * (p6 - 1) := Nat.mul_le_mul_right _ hD5_ge86
    omega
  have hclose_from_w4 : ∀ {bad : List ℕ} {H step U4 : ℕ},
      H ≤ 55 → step ≤ 5 →
      (∀ b ∈ bad, b ≤ H) → (∀ a, step ≤ a → ∃ d ≤ step, (a - d) ∉ bad) →
      (∀ a ∈ ([0, 1, 3, 4, 5, 6, 8, 9] : List ℕ), a ∉ bad) →
      (step = 1 ∨ (w6 < LIM6 → 18 ≤ 2 * w6 - s6)) →
      E ∉ bad → CovBad bad w4 U4 → 81 * w4 ≤ 100 * U4 → n.Pseudoperfect := by
    intro bad H step U4 hH55 hst5 hH hrun hsg hsd6 hEnb hcov4 hrat4
    have hstep5 : (step + 1) * p5 + H ≤ U4 := by
      have : (step + 1) * p5 ≤ 6 * p5 := Nat.mul_le_mul_right p5 (by omega)
      omega
    have hcov5 := covBad_lift_new_prime_pow hp5 hw4_pos hcop_w4_p5p hcov4 hH hrun hstep5 e5'
    set U5 := p5 ^ e5' * U4
    have hrat5 : 81 * w5 ≤ 100 * U5 := by
      have := Nat.mul_le_mul_left (p5 ^ e5') hrat4
      change 81 * (w4 * p5 ^ e5') ≤ 100 * (p5 ^ e5' * U4)
      linarith only [this, show p5 ^ e5' * (81 * w4) = 81 * (w4 * p5 ^ e5') by ring,
        show p5 ^ e5' * (100 * U4) = 100 * (p5 ^ e5' * U4) by ring]
    have hstep6 : (step + 1) * p6 + H ≤ U5 := by
      have : (step + 1) * p6 ≤ 6 * p6 := Nat.mul_le_mul_right p6 (by omega)
      omega
    have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop_w5_p6p hcov5 hH hrun hstep6 e6
    set U6 := p6 ^ e6 * U5
    have hrat6 : 81 * w6 ≤ 100 * U6 := by
      have := Nat.mul_le_mul_left (p6 ^ e6) hrat5
      change 81 * (w5 * p6 ^ e6) ≤ 100 * (p6 ^ e6 * U5)
      linarith only [this, show p6 ^ e6 * (81 * w5) = 81 * (w5 * p6 ^ e6) by ring,
        show p6 ^ e6 * (100 * U5) = 100 * (p6 ^ e6 * U5) by ring]
    exact close_w6_p7 hab_n hsize hp7 (by omega) he7' hw6_pos hw6_ge hcop_w6_p7 hcop_w6_p7p
      hn_eq hsig_w6 hsig_n hdef_w6 hD6_mod4 hdef_prev7 hab_raw hH55 hst5 hH hrun hsg hsd6 hEnb hcov6 hrat6
  have h3n : 3 ∣ n := ⟨5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7', by rw [hn_eq]; dsimp [w6, w5, w4, w3]; ring⟩
  rcases hpair_mem with ⟨rfl, hmem1⟩ | ⟨he5_2, hmem2⟩
  · have h3sn : 3 ∣ sigma 1 n := by
      rw [hsig_n]; dsimp [s6, s5, s4]
      have hps5 : powSum 5 1 = 6 := by decide
      rw [hps5]
      exact ⟨4 * 2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7', by ring⟩
    have hE_mod3 : E % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h3sn (dvd_mul_of_dvd_right h3n 2))
    simp only [PAIRS_E1, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hmem1
    rcases hmem1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e1_p11 he3 he4 (Or.inl rfl)
      exact hclose_from_w4 (by decide) (by decide) bad_le_bad11 bad_run_bad11 (by decide) (Or.inl rfl)
        (by simp [BAD11]; omega) hcov4 hrat4
    · obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e1_p11 he3 he4 (Or.inr (Or.inl rfl))
      exact hclose_from_w4 (by decide) (by decide) bad_le_bad11 bad_run_bad11 (by decide) (Or.inl rfl)
        (by simp [BAD11]; omega) hcov4 hrat4
    · obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e1_p11 he3 he4 (Or.inr (Or.inr (Or.inl rfl)))
      exact hclose_from_w4 (by decide) (by decide) bad_le_bad11 bad_run_bad11 (by decide) (Or.inl rfl)
        (by simp [BAD11]; omega) hcov4 hrat4
    · obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e1_p11 he3 he4 (Or.inr (Or.inr (Or.inr rfl)))
      exact hclose_from_w4 (by decide) (by decide) bad_le_bad11 bad_run_bad11 (by decide) (Or.inl rfl)
        (by simp [BAD11]; omega) hcov4 hrat4
    · obtain ⟨U4, hcov4, hrat4⟩ := covBad_base_e1_13_17 he3 he4
      have hsw6 : w6 < LIM6 → 18 ≤ 2 * w6 - s6 := fun hlt =>
        h3_small_w6_d6_ge18 he5 he3 he4 he5' he6 hp3 hp4 hp5 hp6 (by decide) (by decide) hp45 hp56
          (Or.inl ⟨rfl, by simp [PAIRS_SW6_E1]⟩) hlt hdef_w4 hdef_w5 hdef_w6
      exact hclose_from_w4 (by decide) (by decide) bad_le_bad13_e1_no30 bad_run_bad13_e1_no30 (by decide) (Or.inr hsw6)
        (by simp [BAD13_E1_NO30]; omega) hcov4 hrat4
    · exact close_13_19_e1 hsize hab_n he3 he4 he5' he6 he7' hp5 hp6 hp7 hp45 hp56 hp67
        hn_eq hsig_w6 hsig_n hcop_w5_p6p hcop_w6_p7 hcop_w6_p7p hdef_w4 hdef_w5 hdef_w6
        hD6_mod4 hdef_prev7 hab_raw hE_mod4 hE_mod3 hp6_bound hw6_ge
  · exact close_e2_all he5_2 he3 he4 he5' he6 he7' hp3 hp4 hp5 hp6 hp7 hp34 hp45 hp56 hp67
      hsize hn_eq hsig_n hdef_w4 hdef_w5 hdef_w6 hab_raw hdef_prev7 h3n hE_mod4 hmem2 hclose_from_w4

lemma eq_17_19_23_29_31 {p3 p4 p5 p6 p7 : ℕ}
    (hp3_11 : 11 ≤ p3) (hp34 : p3 < p4) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hmem : ∀ x ∈ ([p3, p4, p5, p6, p7] : List ℕ), x ∈ ({3, 5, 17, 19, 23, 29, 31} : Finset ℕ)) :
    p3 = 17 ∧ p4 = 19 ∧ p5 = 23 ∧ p6 = 29 ∧ p7 = 31 := by
  have h1 : ∀ x ∈ ([p3, p4, p5, p6, p7] : List ℕ), 11 ≤ x →
      x = 17 ∨ x = 19 ∨ x = 23 ∨ x = 29 ∨ x = 31 := by
    intro x hx hx11
    have hxm := hmem x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
    rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have a3 := h1 p3 (by simp) (by omega)
  have a4 := h1 p4 (by simp) (by omega)
  have a5 := h1 p5 (by simp) (by omega)
  have a6 := h1 p6 (by simp) (by omega)
  have a7 := h1 p7 (by simp) (by omega)
  omega

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1.H3 := by
  intro n hsize hodd hab_n hprim hcard hf3 h5dvd h7ndvd hsmall h5eq1 _hcof
  clear _hcof
  have hn_pos : 0 < n := hab_n.pos
  have hn_ne0 : n ≠ 0 := hn_pos.ne'
  set e5 := n.factorization 5
  have he5 : 1 ≤ e5 := Nat.prime_five.factorization_pos_of_dvd hn_ne0 h5dvd
  have h3dvd : 3 ∣ n := (Nat.prime_three.dvd_iff_one_le_factorization hn_ne0).mpr (by omega)
  have hlen : n.primeFactors.sort.length = 7 := by rw [Finset.length_sort, hcard]
  rcases hsort : n.primeFactors.sort with _ | ⟨q1, _ | ⟨q2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · have hpw : ([q1, q2, p3, p4, p5, p6, p7] : List ℕ).Pairwise (· < ·) := by
      rw [← hsort]; exact n.primeFactors.sortedLT_sort.pairwise
    have hmem_pf : ∀ x ∈ ([q1, q2, p3, p4, p5, p6, p7] : List ℕ), x ∈ n.primeFactors := by
      intro x hx; rw [← hsort] at hx; exact (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hmem_of_pf : ∀ x ∈ n.primeFactors, x ∈ ([q1, q2, p3, p4, p5, p6, p7] : List ℕ) := by
      intro x hx; rw [← hsort]; exact (Finset.mem_sort (r := (· ≤ ·))).mpr hx
    have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn_ne0⟩
    have h5_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5dvd, hn_ne0⟩
    have hpw1 := (List.pairwise_cons.mp hpw).2
    have hpw2 := (List.pairwise_cons.mp hpw1).2
    have hpw3 := (List.pairwise_cons.mp hpw2).2
    have hpw4 := (List.pairwise_cons.mp hpw3).2
    have hpw5 := (List.pairwise_cons.mp hpw4).2
    have hq12 : q1 < q2 := (List.pairwise_cons.mp hpw).1 q2 (by simp)
    have hq23 : q2 < p3 := (List.pairwise_cons.mp hpw1).1 p3 (by simp)
    have hp34 : p3 < p4 := (List.pairwise_cons.mp hpw2).1 p4 (by simp)
    have hp45 : p4 < p5 := (List.pairwise_cons.mp hpw3).1 p5 (by simp)
    have hp56 : p5 < p6 := (List.pairwise_cons.mp hpw4).1 p6 (by simp)
    have hp67 : p6 < p7 := (List.pairwise_cons.mp hpw5).1 p7 (by simp)
    have hq1_ge3 : 3 ≤ q1 := by
      have hq1p : q1.Prime := Nat.prime_of_mem_primeFactors (hmem_pf q1 (by simp))
      have hq1_ne2 : q1 ≠ 2 := fun h2 => by
        subst h2; exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors (hmem_pf 2 (by simp))))
      have := hq1p.two_le; omega
    have hq1_eq : q1 = 3 := by
      have h3i := hmem_of_pf 3 h3_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3i
      rcases h3i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hq2_eq : q2 = 5 := by
      have h5i := hmem_of_pf 5 h5_mem
      have hq2p : q2.Prime := Nat.prime_of_mem_primeFactors (hmem_pf q2 (by simp))
      have hq2_ne4 : q2 ≠ 4 := fun h => by subst h; norm_num at hq2p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h5i
      rcases h5i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hq1_eq; subst hq2_eq
    have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p3 (by simp))
    have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p4 (by simp))
    have hp5 : p5.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p5 (by simp))
    have hp6 : p6.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p6 (by simp))
    have hp7 : p7.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p7 (by simp))
    have hp3_ne7 : p3 ≠ 7 := fun h => by
      subst h; exact h7ndvd (Nat.dvd_of_mem_primeFactors (hmem_pf 7 (by simp)))
    have hp3_11 : 11 ≤ p3 := by
      have : 6 ≤ p3 := by omega
      by_contra hlt; push Not at hlt
      interval_cases p3 <;> first | omega | (norm_num at hp3)
    have hpf_eq : n.primeFactors = ({3, 5, p3, p4, p5, p6, p7} : Finset ℕ) := by
      have h1 : n.primeFactors = n.primeFactors.sort.toFinset := by ext x; simp
      rw [h1, hsort]; ext x; simp
    have h_dvd_ge : ∀ q : ℕ, q.Prime → 11 ≤ q → q ∣ n → p3 ≤ q := by
      intro q hq hq11 hqn
      have hqi := hmem_of_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn_ne0⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqi
      rcases hqi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hp3_cases : p3 = 11 ∨ p3 = 13 ∨ p3 = 17 ∨ p3 = 19 := by
      have hp3_le19 : p3 ≤ 19 := by
        rcases hsmall with h11 | h13 | h17 | h19
        · exact le_trans (h_dvd_ge 11 (by decide) (by decide) h11) (by decide)
        · exact le_trans (h_dvd_ge 13 (by decide) (by decide) h13) (by decide)
        · exact le_trans (h_dvd_ge 17 (by decide) (by decide) h17) (by decide)
        · exact h_dvd_ge 19 (by decide) (by decide) h19
      interval_cases p3 <;> first | (simp; done) | (exfalso; norm_num at hp3)
    set e3 := n.factorization p3
    set e4 := n.factorization p4
    set e5' := n.factorization p5
    set e6 := n.factorization p6
    set e7' := n.factorization p7
    have he3 : 1 ≤ e3 := hp3.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p3 (by simp)))
    have he4 : 1 ≤ e4 := hp4.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p4 (by simp)))
    have he5' : 1 ≤ e5' := hp5.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p5 (by simp)))
    have he6 : 1 ≤ e6 := hp6.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p6 (by simp)))
    have he7' : 1 ≤ e7' := hp7.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p7 (by simp)))
    have hn_eq : n = 3 * 5 ^ e5 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' := by
      have hf := Nat.prod_factorization_pow_eq_self hn_ne0
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hf
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton, hf3, pow_one] at hf
      dsimp [e5, e3, e4, e5', e6, e7']
      linarith only [hf, show 3 * (5 ^ n.factorization 5 * (p3 ^ n.factorization p3 *
        (p4 ^ n.factorization p4 * (p5 ^ n.factorization p5 *
          (p6 ^ n.factorization p6 * p7 ^ n.factorization p7))))) =
        3 * 5 ^ n.factorization 5 * p3 ^ n.factorization p3 * p4 ^ n.factorization p4 *
          p5 ^ n.factorization p5 * p6 ^ n.factorization p6 * p7 ^ n.factorization p7 by ring]
    by_cases hfix : e5 = 1 ∧ n.primeFactors = ({3, 5, 17, 19, 23, 29, 31} : Finset ℕ)
    · have hmem_fix : ∀ x ∈ ([p3, p4, p5, p6, p7] : List ℕ), x ∈ ({3, 5, 17, 19, 23, 29, 31} : Finset ℕ) := by
        intro x hx
        have hx7 : x ∈ ([3, 5, p3, p4, p5, p6, p7] : List ℕ) := List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 hx)
        have hxp := hmem_pf x hx7
        rwa [hfix.2] at hxp
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq_17_19_23_29_31 hp3_11 hp34 hp45 hp56 hp67 hmem_fix
      rw [hfix.1] at hn_eq
      exact close_fixed_e1 hab_n hprim he3 he4 he5' he6 he7' hn_eq
    · have he5_1_cases : e5 = 1 → p3 = 11 ∨ p3 = 13 := by
        intro he1
        rcases h5eq1 he1 with h11 | h13 | hpf
        · left; have := h_dvd_ge 11 (by decide) (by decide) h11; omega
        · have := h_dvd_ge 13 (by decide) (by decide) h13
          rcases hp3_cases with h | h | h | h <;> omega
        · exact absurd ⟨he1, hpf⟩ hfix
      exact main_factored hsize hodd hab_n hprim he5 he3 he4 he5' he6 he7' hp3 hp4 hp5 hp6 hp7
        hp3_cases he5_1_cases hp34 hp45 hp56 hp67 hn_eq
  · simp [hsort] at hlen

end OMA.OddWeirdH3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1.H3 :=
  OMA.OddWeirdH3.main
