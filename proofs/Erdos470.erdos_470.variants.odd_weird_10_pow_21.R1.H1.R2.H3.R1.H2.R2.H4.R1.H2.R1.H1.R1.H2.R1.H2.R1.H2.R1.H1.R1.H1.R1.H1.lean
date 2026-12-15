import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H4.R1.H2`

Proves `closes [(3, 3, true), (7, 1, true), (13, 2, true), (19, 1, true), (29, 1, true)] 999 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Single `CovBad` base `2457 = 3^3 * 7 * 13`:** `BAD2457 = [2, 5, 6, 15, 18]` (`H = 18`, `step = 2`,
   `U = 2004`, `81 * 2457 ≤ 100 * 2004`), lifted by `13` (`checkModCover`), then new primes `19`, `29`,
   and `p6, p7, p8` purely algebraically from `999 ≤ p6 < p7 < p8` and `n < 10^21`.
2. **Algebraic elimination of `2, 5, 6, 15`:** `9 ∣ s5` and `9 ∣ n` force `9 ∣ E`, leaving only
   `E = 18` and `27 ∤ sigma 1 n`, which forces `3 ∤ powSum p6 e6`, `3 ∤ powSum p7 e7`, `3 ∤ powSum p8 e8`.
3. **Kernel verification of `E ≠ 18`:** `999 ≤ p6 ≤ 1674` splits into 4 `210`-residue blocks
   (`840, 1050, 1260, 1470`) with `16,333` total `w7` leaves checked via `decide +kernel`.
-/

namespace OMA.OddWeirdBox_w16_3cb_11p4_19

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

/- ## Section 2: Single `CovBad` base `675 = 3^3 * 5^2` and core helpers -/

def LIM5 : ℕ := 51 * 10 ^ 9

lemma powSum_ge_one (p e : ℕ) : 1 ≤ powSum p e := powSum_pos p e

lemma powSum_mono_right {p a b : ℕ} (hp : 1 ≤ p) (h : a ≤ b) : powSum p a ≤ powSum p b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear h
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, powSum]
    exact le_trans ih (le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_succ _))

lemma powSum_odd_mod2 {p : ℕ} (hp : p % 2 = 1) : ∀ e, powSum p e % 2 = (e + 1) % 2
  | 0 => by simp [powSum]
  | k + 1 => by
    have ih := powSum_odd_mod2 hp k
    rw [powSum, Nat.add_mod, Nat.mul_mod, ih, hp]
    omega

lemma powSum_step2 (p e : ℕ) : powSum p (e + 2) = powSum p e * (p * p) + p + 1 := by
  rw [powSum, powSum]; ring

lemma div_add_one_eq_of_bounds {s d p : ℕ} (hd : 0 < d) (hlo : s < d * p) (hhi : d * p < s + d) :
    p = s / d + 1 := by
  have hdiv := Nat.div_add_mod s d
  have hmod := Nat.mod_lt s hd
  have h1 : s / d < p := by
    by_contra hle
    have := Nat.mul_le_mul_left d (show p ≤ s / d by omega)
    omega
  have h2 : p < s / d + 2 := by
    by_contra hge
    have := Nat.mul_le_mul_left d (show s / d + 2 ≤ p by omega)
    have hex : d * (s / d + 2) = d * (s / d) + 2 * d := by ring
    omega
  omega

lemma div_add_one_le_of_lt {s d p : ℕ} (hd : 0 < d) (hlo : s < d * p) : s / d + 1 ≤ p := by
  have hdiv := Nat.div_add_mod s d
  have hmod := Nat.mod_lt s hd
  by_contra hlt
  have := Nat.mul_le_mul_left d (show p ≤ s / d by omega)
  omega

lemma le_div_add_one_of_mul_lt {M d p : ℕ} (hd : 0 < d) (hlt : d * (p - 1) < M) : p ≤ M / d + 1 := by
  have hdiv := Nat.div_add_mod M d
  have hmod := Nat.mod_lt M hd
  by_contra hgt
  have := Nat.mul_le_mul_left d (show M / d + 1 ≤ p - 1 by omega)
  have hex : d * (M / d + 1) = d * (M / d) + d := by ring
  omega

lemma unique_q_eq {w d q : ℕ} (hd : 0 < d) (h1 : d * q < 2 * w) (h2 : 2 * w < d * (q + 1)) :
    (2 * w) % d ≠ 0 ∧ q = 2 * w / d := by
  have hdiv := Nat.div_add_mod (2 * w) d
  have hmod := Nat.mod_lt (2 * w) hd
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, add_zero] at hdiv
    have ha : q < 2 * w / d := by
      by_contra hle; have := Nat.mul_le_mul_left d (show 2 * w / d ≤ q by omega); omega
    have hb : 2 * w / d < q + 1 := by
      by_contra hge; have := Nat.mul_le_mul_left d (show q + 1 ≤ 2 * w / d by omega); omega
    omega
  · have ha : q ≤ 2 * w / d := by
      by_contra hlt
      have := Nat.mul_le_mul_left d (show 2 * w / d + 1 ≤ q by omega)
      have hex : d * (2 * w / d + 1) = d * (2 * w / d) + d := by ring
      omega
    have hb : 2 * w / d < q + 1 := by
      by_contra hge; have := Nat.mul_le_mul_left d (show q + 1 ≤ 2 * w / d by omega); omega
    omega

lemma next_def_ge_of_d_mul_ge {w sw p e M : ℕ} (hp : 1 < p) (hdef_w : sw < 2 * w)
    (hdef : sw * powSum p e < 2 * (w * p ^ e))
    (hge : 2 * w ≤ (2 * w - sw) * p) (hM : M * (p - 1) < sw) :
    M ≤ 2 * (w * p ^ e) - sw * powSum p e := by
  set d := 2 * w - sw
  have hw : 2 * w = sw + d := by omega
  have hps := powSum_mul_sub_one hp e
  have hpow : p ^ (e + 1) = p ^ e * p := pow_succ p e
  have hex : (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) +
      sw * (powSum p e * (p - 1)) = 2 * w * p ^ e * (p - 1) := by
    rw [Nat.sub_mul]
    have hle : sw * powSum p e * (p - 1) ≤ 2 * (w * p ^ e) * (p - 1) :=
      Nat.mul_le_mul_right _ (le_of_lt hdef)
    have h1 : sw * (powSum p e * (p - 1)) = sw * powSum p e * (p - 1) := by ring
    have h2 : 2 * (w * p ^ e) * (p - 1) = 2 * w * p ^ e * (p - 1) := by ring
    rw [h1, ← h2, Nat.sub_add_cancel hle]
  have h3 : 2 * w * p ^ e * (p - 1) + 2 * w * p ^ e = 2 * w * p ^ e * p := by
    have hp1 : (p - 1) + 1 = p := by omega
    calc 2 * w * p ^ e * (p - 1) + 2 * w * p ^ e
        = 2 * w * p ^ e * ((p - 1) + 1) := by ring
      _ = 2 * w * p ^ e * p := by rw [hp1]
  have h4 : sw * (powSum p e * (p - 1)) + sw = sw * (p ^ e * p) := by
    calc sw * (powSum p e * (p - 1)) + sw
        = sw * (powSum p e * (p - 1) + 1) := by ring
      _ = sw * p ^ (e + 1) := by rw [hps]
      _ = sw * (p ^ e * p) := by rw [hpow]
  have h5 : 2 * w * p ^ e * p = sw * (p ^ e * p) + (d * p) * p ^ e := by
    have : 2 * w * p ^ e * p = (sw + d) * p ^ e * p := by rw [← hw]
    rw [this]; ring
  have h6 : 2 * w * p ^ e ≤ (d * p) * p ^ e := Nat.mul_le_mul_right _ hge
  have h7 : sw ≤ (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) := by omega
  by_contra hlt
  have h8 : (2 * (w * p ^ e) - sw * powSum p e) * (p - 1) ≤ M * (p - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma prime_not_dvd_small {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp (Nat.dvd_of_mod_eq_zero h); omega


def MOD210_COP_1 : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

def MOD210_COP_2 : List ℕ :=
  [107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191,
   193, 197, 199, 209]

def MOD210_COP : List ℕ := MOD210_COP_1 ++ MOD210_COP_2

lemma mod210_cop_mem {r : ℕ} (hr : r < 210)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    r ∈ MOD210_COP := by
  have hchk : (List.range 210).all (fun k =>
      if k % 2 != 0 && k % 3 != 0 && k % 5 != 0 && k % 7 != 0 then k ∈ MOD210_COP else true) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  have h2' : r % 2 = 1 := by omega
  have hc : (r % 2 != 0 && r % 3 != 0 && r % 5 != 0 && r % 7 != 0) = true := by
    simp [h2', h3, h5, h7]
  rw [hc] at h
  simpa using h

lemma mod210_cop_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : p % 210 ∈ MOD210_COP := by
  have hns := prime_not_dvd_small hp h7
  exact mod210_cop_mem (Nat.mod_lt p (by decide))
    (by have := hns.1; omega) (by have := hns.2.1; omega)
    (by have := hns.2.2.1; omega) (by have := hns.2.2.2; omega)

/- ## Section 3: Base `CovBad` for `2767149` (`U3 = 2307954`, `RAT = 83%`, `BAD = [2, 5, 6, 26]`) -/

def BADBASE : List ℕ := [2, 5, 6, 26]
def SMBASE : List ℕ := [1, 3, 7, 9, 11, 21, 27, 33, 63]
def LGBASE : List ℕ := [77, 99, 189, 231, 297, 693]

lemma ok_bad_props : checkBadProps BADBASE 26 2 = true := by decide +kernel
lemma bad_le : ∀ b ∈ BADBASE, b ≤ 26 := (checkBadProps_sound ok_bad_props).1
lemma bad_run : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BADBASE := (checkBadProps_sound ok_bad_props).2

lemma ok_cov_base : checkCovBad BADBASE 26 2079 148 SMBASE LGBASE = true := by decide +kernel

lemma cov_base : CovBad BADBASE 2079 1734 := by
  have h := covBad_of_check ok_cov_base
  have hsum : 148 + LGBASE.sum = 1734 := by decide
  rwa [hsum] at h

lemma ok_mc11 : checkModCover 2079 11 20 [1, 3, 7, 9] = true := by decide +kernel

lemma cov_w3 : CovBad BADBASE 2767149 2307954 := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 11) (by decide : 0 < 2079)
    cov_base bad_le ok_mc11 (by decide : 11 * (26 + 1) + 20 ≤ 1734 + 1) 3
  have hw : 2079 * 11 ^ 3 = 2767149 := by norm_num
  have hu : 11 ^ 3 * 1734 = 2307954 := by norm_num
  rwa [hw, hu] at h1

lemma sigma_w3 : sigma 1 2767149 = 5153600 := by
  have hc1 : Nat.Coprime (3 ^ 3) (7 ^ 1) :=
    (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)).pow_right 1
  have hc2 : Nat.Coprime (3 ^ 3 * 7 ^ 1) (11 ^ 4) :=
    (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right 4
  have hw : (2767149 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 4 := by norm_num
  rw [hw, sigma_mul_coprime hc2, sigma_mul_coprime hc1,
    ← powSum_eq_sigma (by decide : Nat.Prime 3),
    ← powSum_eq_sigma (by decide : Nat.Prime 7),
    ← powSum_eq_sigma (by decide : Nat.Prime 11)]
  decide

lemma coprime_w3_gt11 {q : ℕ} (hq : q.Prime) (hq_gt : 11 < q) :
    Nat.Coprime 2767149 q := by
  have hw : (2767149 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 4 := by norm_num
  rw [hw]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_pow_prime_of_lt (by decide) hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq_gt)

/- ## Section 4: Ultra-fast kernel checker (`hsf17`, 2-level `p6` chunking) -/

def hasKillBase (p4 s : ℕ) : Bool :=
  Nat.beq (s % 7) 0 || Nat.beq (s % 11) 0 || Nat.beq (s % p4) 0

def hasSmallFactor (p : ℕ) : Bool :=
  Nat.beq (p % 2) 0 || Nat.beq (p % 3) 0 || Nat.beq (p % 5) 0 || Nat.beq (p % 7) 0 || Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0

lemma hasSmallFactor_false_of_prime {p : ℕ} (hp : p.Prime) (hp_gt : 17 < p) :
    hasSmallFactor p = false := by
  have nd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := by
    intro q hq hlt h0
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · exact hq.ne_one h1
    · omega
  have hd : ∀ q : ℕ, q.Prime → q < p → Nat.beq (p % q) 0 = false := by
    intro q hq hlt
    cases h : Nat.beq (p % q) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) (nd q hq hlt)
  simp [hasSmallFactor, hd 2 (by decide) (by omega), hd 3 (by decide) (by omega), hd 5 (by decide) (by omega), hd 7 (by decide) (by omega), hd 11 (by decide) (by omega), hd 13 (by decide) (by omega), hd 17 (by decide) (by omega)]

lemma hasKillBase_false {p4 s : ℕ} (h7 : ¬ 7 ∣ s) (hq2 : ¬ 11 ∣ s) (hp4 : ¬ p4 ∣ s) :
    hasKillBase p4 s = false := by
  have mk : ∀ q : ℕ, ¬ q ∣ s → Nat.beq (s % q) 0 = false := by
    intro q hq
    cases hb : Nat.beq (s % q) 0
    · rfl
    · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)) hq
  simp [hasKillBase, mk 7 h7, mk 11 hq2, mk p4 hp4]

def checkE7One (p4 w6 s6 p6 d6 E : ℕ) : Bool :=
  if Nat.ble s6 E then true
  else if Nat.beq ((s6 - E) % d6) 0 then
    let p7 := (s6 - E) / d6
    if Nat.blt p7 (p6 + 2) then true
    else if Nat.ble LIMIT (w6 * p7) then true
    else if hasSmallFactor p7 then true
    else hasKillBase p4 (p7 + 1)
  else true

def checkE7Pow (p4 w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if Nat.ble LIMIT (w6 * pe) then true
    else
      (if Nat.blt (2 * w6 * pe) (s6 * sp) then
        if Nat.beq (s6 * sp - 2 * w6 * pe) 2 || Nat.beq (s6 * sp - 2 * w6 * pe) 6 || Nat.beq (s6 * sp - 2 * w6 * pe) 26 then hasKillBase p4 sp else true
      else true) &&
      checkE7Pow p4 w6 s6 p7 fuel (pe * p7) (sp * p7 + 1)

def checkW6 (p4 p6 w6 s6 : ℕ) : Bool :=
  let d6 := 2 * w6 - s6
  Nat.ble 8 d6 &&
  checkE7One p4 w6 s6 p6 d6 2 &&
      checkE7One p4 w6 s6 p6 d6 6 &&
      checkE7One p4 w6 s6 p6 d6 26 &&
  (let p7 := (2 * w6 - 1) / d6
   if Nat.blt p7 (p6 + 2) then true
   else if Nat.ble LIMIT (w6 * p7 * p7) then true
   else if hasSmallFactor p7 then true
   else checkE7Pow p4 w6 s6 p7 12 (p7 * p7) (p7 * p7 + p7 + 1))

def checkE6Loop (p4 w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let w6 := w5 * pe
    if Nat.ble LIMIT (w6 * (p6 + 2)) then true
    else
      let s6 := s5 * sp
      if Nat.ble (2 * w6) s6 then true
      else
        (if hasKillBase p4 sp then true else checkW6 p4 p6 w6 s6) &&
        checkE6Loop p4 w5 s5 p6 fuel (pe * p6) (sp * p6 + 1)

def checkP6Inner (p4 w5 s5 ub6 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p6 =>
    if Nat.blt ub6 p6 then true
    else if Nat.ble LIMIT (w5 * p6 * (p6 + 2)) then true
    else
      (if hasSmallFactor p6 then true else checkE6Loop p4 w5 s5 p6 9 p6 (p6 + 1)) &&
      checkP6Inner p4 w5 s5 ub6 fuel (p6 + 2)

def checkP6Outer (p4 w5 s5 ub6 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p6 =>
    if Nat.blt ub6 p6 then true
    else if Nat.ble LIMIT (w5 * p6 * (p6 + 2)) then true
    else
      checkP6Inner p4 w5 s5 ub6 128 p6 &&
      checkP6Outer p4 w5 s5 ub6 fuel (p6 + 256)

def checkE5Loop (p4 w4 s4 p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let w5 := w4 * pe
    if Nat.ble LIMIT (w5 * (p5 + 2) * (p5 + 4)) then true
    else
      let s5 := s4 * sp
      if Nat.ble (2 * w5) s5 then true
      else
        let ub6 := (2 * s5) / (2 * w5 - s5) + 1
        (if hasKillBase p4 sp then true else checkP6Outer p4 w5 s5 ub6 35 (p5 + 2)) &&
        checkE5Loop p4 w4 s4 p5 fuel (pe * p5) (sp * p5 + 1)

def checkP5Loop (p4 w4 s4 ub5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p5 =>
    if Nat.blt ub5 p5 then true
    else if Nat.ble LIMIT (w4 * p5 * (p5 + 2) * (p5 + 4)) then true
    else
      (if hasSmallFactor p5 then true else checkE5Loop p4 w4 s4 p5 9 p5 (p5 + 1)) &&
      checkP5Loop p4 w4 s4 ub5 fuel (p5 + 2)

lemma checkE7One_sound {p4 w6 s6 p6 p7 E : ℕ}
    (hp7 : p7.Prime) (hp7_gt17 : 17 < p7) (hp67 : p6 + 2 ≤ p7)
    (hs6_hi : E < s6) (hdef6 : s6 < 2 * w6)
    (hlim : w6 * p7 < LIMIT) (hab : 2 * (w6 * p7) < s6 * (p7 + 1))
    (hkill7 : hasKillBase p4 (p7 + 1) = false)
    (hchk : checkE7One p4 w6 s6 p6 (2 * w6 - s6) E = true)
    (hE : s6 * (p7 + 1) - 2 * (w6 * p7) = E) : False := by
  unfold checkE7One at hchk
  set d6 := 2 * w6 - s6
  have hd_pos : 0 < d6 := by omega
  have hsub : d6 * p7 = s6 - E := by
    have hsum : d6 * p7 + s6 * p7 = 2 * w6 * p7 := by
      have : d6 + s6 = 2 * w6 := by omega
      calc d6 * p7 + s6 * p7 = (d6 + s6) * p7 := by ring
        _ = 2 * w6 * p7 := by rw [this]
    have hmul : s6 * (p7 + 1) = s6 * p7 + s6 := by ring
    have h2w : 2 * (w6 * p7) = 2 * w6 * p7 := by ring
    omega
  have hmod : (s6 - E) % d6 = 0 := by rw [← hsub, Nat.mul_mod_right]
  have hdiv : (s6 - E) / d6 = p7 := by rw [← hsub, Nat.mul_div_cancel_left p7 hd_pos]
  rw [ble_false hs6_hi, if_neg Bool.false_ne_true, hmod, Nat.beq_refl, if_pos rfl] at hchk
  dsimp only at hchk
  rw [hdiv, blt_false hp67, if_neg Bool.false_ne_true, ble_false hlim, if_neg Bool.false_ne_true,
    hasSmallFactor_false_of_prime hp7 hp7_gt17, if_neg Bool.false_ne_true, hkill7] at hchk
  exact Bool.false_ne_true hchk

lemma checkE7Pow_sound {p4 w6 s6 p7 : ℕ} :
    ∀ fuel e0 (hchk : checkE7Pow p4 w6 s6 p7 fuel (p7 ^ e0) (powSum p7 e0) = true)
      e7 (he7 : e0 ≤ e7) (hp7_pos : 0 < p7) (hlim : w6 * p7 ^ e7 < LIMIT)
      (hab : 2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7)
      (hkill : hasKillBase p4 (powSum p7 e7) = false)
      (hE : s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) = 2 ∨ s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) = 6 ∨ s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) = 26), False
  | 0, _, hchk, _, _, _, _, _, _, _ => by simp [checkE7Pow] at hchk
  | fuel + 1, e0, hchk, e7, he7, hp7_pos, hlim, hab, hkill, hE => by
    unfold checkE7Pow at hchk
    have hlim0 : w6 * p7 ^ e0 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7_pos he7)) hlim
    rw [ble_false hlim0, if_neg Bool.false_ne_true, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le he7 with rfl | hgt
    · have hab' : 2 * w6 * p7 ^ e0 < s6 * powSum p7 e0 := by linarith only [hab, show 2 * (w6 * p7 ^ e0) = 2 * w6 * p7 ^ e0 by ring]
      have hblt : Nat.blt (2 * w6 * p7 ^ e0) (s6 * powSum p7 e0) = true := Nat.blt_eq.mpr hab'
      rw [hblt, if_pos rfl] at hchk
      have hhit : (Nat.beq (s6 * powSum p7 e0 - 2 * w6 * p7 ^ e0) 2 ||
          Nat.beq (s6 * powSum p7 e0 - 2 * w6 * p7 ^ e0) 6 ||
          Nat.beq (s6 * powSum p7 e0 - 2 * w6 * p7 ^ e0) 26) = true := by
        have heq_w : 2 * w6 * p7 ^ e0 = 2 * (w6 * p7 ^ e0) := by ring
        rw [heq_w]
        rcases hE with h | h | h <;> simp [h]
      rw [hhit, if_pos rfl, hkill] at hchk
      exact Bool.false_ne_true hchk.1
    · have hnext : checkE7Pow p4 w6 s6 p7 fuel (p7 ^ (e0 + 1)) (powSum p7 (e0 + 1)) = true := by
        simpa [pow_succ, powSum] using hchk.2
      exact checkE7Pow_sound fuel (e0 + 1) hnext e7 hgt hp7_pos hlim hab hkill hE

lemma checkW6_d6_ge {p4 p6 w6 s6 : ℕ} (hchk : checkW6 p4 p6 w6 s6 = true) :
    8 ≤ 2 * w6 - s6 := by
  unfold checkW6 at hchk
  simp only [Bool.and_eq_true] at hchk
  exact Nat.le_of_ble_eq_true hchk.1.1.1.1

lemma checkW6_elim_sound {p4 p6 w6 s6 p7 e7 : ℕ}
    (hp7 : p7.Prime) (hp7_gt17 : 17 < p7) (hp67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hs6_hi : 26 < s6) (hdef6 : s6 < 2 * w6)
    (hlim : w6 * p7 ^ e7 < LIMIT) (hab : 2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7)
    (hdef_prev : ∀ j, j < e7 → s6 * powSum p7 j < 2 * (w6 * p7 ^ j))
    (hkill7 : hasKillBase p4 (powSum p7 e7) = false)
    (hchk : checkW6 p4 p6 w6 s6 = true)
    (hE : s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) = 2 ∨ s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) = 6 ∨ s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) = 26) : False := by
  unfold checkW6 at hchk
  simp only [Bool.and_eq_true] at hchk
  have h1 : Nat.ble 8 (2 * w6 - s6) = true := hchk.1.1.1.1
  have h2 : checkE7One p4 w6 s6 p6 (2 * w6 - s6) 2 = true := hchk.1.1.1.2
  have h3 : checkE7One p4 w6 s6 p6 (2 * w6 - s6) 6 = true := hchk.1.1.2
  have h4 : checkE7One p4 w6 s6 p6 (2 * w6 - s6) 26 = true := hchk.1.2
  have h5 := hchk.2
  rcases eq_or_lt_of_le he7 with rfl | hgt1
  · simp only [pow_one, powSum, one_mul] at hlim hab hkill7 hE
    rcases hE with h2e | h6e | h26e
    · exact checkE7One_sound hp7 hp7_gt17 hp67 (by omega : 2 < s6) hdef6 hlim hab hkill7 (by simpa using h2) h2e
    · exact checkE7One_sound hp7 hp7_gt17 hp67 (by omega : 6 < s6) hdef6 hlim hab hkill7 (by simpa using h3) h6e
    · exact checkE7One_sound hp7 hp7_gt17 hp67 (by omega : 26 < s6) hdef6 hlim hab hkill7 (by simpa using h4) h26e
  · have he7_2 : 2 ≤ e7 := hgt1
    have huniq := unique_q_bounds hp7 he7_2 hdef6 hab (hdef_prev (e7 - 1) (by omega))
    have hd_pos : 0 < 2 * w6 - s6 := by omega
    have hp7_eq : (2 * w6 - 1) / (2 * w6 - s6) = p7 := by
      have hlo : (2 * w6 - s6) * p7 ≤ 2 * w6 - 1 := by omega
      have hhi : 2 * w6 - 1 < (2 * w6 - s6) * (p7 + 1) := by omega
      exact le_antisymm
        (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hhi))
        (Nat.le_div_iff_mul_le hd_pos |>.mpr (by rw [mul_comm]; exact hlo))
    have hlim2 : w6 * p7 * p7 < LIMIT := by
      have h2 : p7 * p7 ≤ p7 ^ e7 := by
        rw [← sq]; exact Nat.pow_le_pow_right hp7.pos he7_2
      exact lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left w6 h2) hlim
    have hpow_chk := h5
    rw [hp7_eq, blt_false hp67, if_neg Bool.false_ne_true, ble_false hlim2, if_neg Bool.false_ne_true,
      hasSmallFactor_false_of_prime hp7 hp7_gt17, if_neg Bool.false_ne_true] at hpow_chk
    have hpow2 : checkE7Pow p4 w6 s6 p7 12 (p7 ^ 2) (powSum p7 2) = true := by
      have hp2 : p7 ^ 2 = p7 * p7 := by ring
      have hs2 : powSum p7 2 = p7 * p7 + p7 + 1 := by simp [powSum]; ring
      rw [hp2, hs2]; exact hpow_chk
    exact checkE7Pow_sound 12 2 hpow2 e7 he7_2 hp7.pos hlim hab hkill7 hE

lemma checkE6Loop_sound {p4 w5 s5 p6 : ℕ} :
    ∀ fuel e0 (hchk : checkE6Loop p4 w5 s5 p6 fuel (p6 ^ e0) (powSum p6 e0) = true)
      e6 (he6 : e0 ≤ e6) (hp6_pos : 0 < p6) (hlim : w5 * p6 ^ e6 * (p6 + 2) < LIMIT)
      (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
      (hkill6 : hasKillBase p4 (powSum p6 e6) = false),
      checkW6 p4 p6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) = true
  | 0, _, hchk, _, _, _, _, _, _ => by simp [checkE6Loop] at hchk
  | fuel + 1, e0, hchk, e6, he6, hp6_pos, hlim, hdef6, hkill6 => by
    unfold checkE6Loop at hchk
    dsimp only at hchk
    have h1 : Nat.ble LIMIT (w5 * p6 ^ e0 * (p6 + 2)) = false :=
      ble_false (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6_pos he6))) hlim)
    rw [h1, if_neg Bool.false_ne_true] at hchk
    have h2 : Nat.ble (2 * (w5 * p6 ^ e0)) (s5 * powSum p6 e0) = false := by
      by_cases hle : 2 * (w5 * p6 ^ e0) ≤ s5 * powSum p6 e0
      · exfalso
        have hmono : ∀ d, 2 * (w5 * p6 ^ (e0 + d)) ≤ s5 * powSum p6 (e0 + d) := by
          intro d; induction d with
          | zero => simpa using hle
          | succ d ih =>
            have hp1 : p6 ^ (e0 + (d + 1)) = p6 ^ (e0 + d) * p6 := by
              rw [show e0 + (d + 1) = (e0 + d) + 1 by omega, pow_succ]
            have hs1 : powSum p6 (e0 + (d + 1)) = powSum p6 (e0 + d) * p6 + 1 := by
              rw [show e0 + (d + 1) = (e0 + d) + 1 by omega, powSum]
            rw [hp1, hs1, mul_add, mul_one,
              show 2 * (w5 * (p6 ^ (e0 + d) * p6)) = 2 * (w5 * p6 ^ (e0 + d)) * p6 by ring,
              show s5 * (powSum p6 (e0 + d) * p6) = s5 * powSum p6 (e0 + d) * p6 by ring]
            exact le_trans (Nat.mul_le_mul_right p6 ih) (Nat.le_add_right _ _)
        have hbad := hmono (e6 - e0)
        rw [Nat.add_sub_cancel' he6] at hbad; omega
      · exact ble_false (Nat.lt_of_not_le hle)
    rw [h2, if_neg Bool.false_ne_true, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le he6 with rfl | hgt
    · rw [hkill6, if_neg Bool.false_ne_true] at hchk; exact hchk.1
    · have hnext : checkE6Loop p4 w5 s5 p6 fuel (p6 ^ (e0 + 1)) (powSum p6 (e0 + 1)) = true := by
        simpa [pow_succ, powSum] using hchk.2
      exact checkE6Loop_sound fuel (e0 + 1) hnext e6 hgt hp6_pos hlim hdef6 hkill6

lemma checkP6Inner_sound {p4 w5 s5 ub6 : ℕ} :
    ∀ fuel p0 (hchk : checkP6Inner p4 w5 s5 ub6 fuel p0 = true)
      p6 e6 (hp6 : p6.Prime) (hp6_lo : p0 ≤ p6) (hp6_hi : p6 < p0 + 2 * fuel)
      (hp6_par : p0 % 2 = p6 % 2) (hp6_ub : p6 ≤ ub6) (he6 : 1 ≤ e6)
      (hlim : w5 * p6 ^ e6 * (p6 + 2) < LIMIT)
      (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
      (hkill6 : hasKillBase p4 (powSum p6 e6) = false) (hp6_gt17 : 17 < p6),
      checkW6 p4 p6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) = true
  | 0, _, _, _, _, _, hp6_lo, hp6_hi, _, _, _, _, _, _, _ => by omega
  | fuel + 1, p0, hchk, p6, e6, hp6, hp6_lo, hp6_hi, hp6_par, hp6_ub, he6, hlim, hdef6, hkill6, hp6_gt17 => by
    unfold checkP6Inner at hchk
    have h1 : Nat.blt ub6 p0 = false := blt_false (le_trans hp6_lo hp6_ub)
    have h2 : Nat.ble LIMIT (w5 * p0 * (p0 + 2)) = false := by
      have hle : w5 * p0 * (p0 + 2) ≤ w5 * p6 ^ e6 * (p6 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left w5 (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))) (by omega)
      exact ble_false (lt_of_le_of_lt hle hlim)
    rw [h1, if_neg Bool.false_ne_true, h2, if_neg Bool.false_ne_true, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hp6_lo with rfl | hgt
    · rw [hasSmallFactor_false_of_prime hp6 hp6_gt17, if_neg Bool.false_ne_true] at hchk
      have he6_chk : checkE6Loop p4 w5 s5 p0 9 (p0 ^ 1) (powSum p0 1) = true := by
        simpa [pow_one, powSum] using hchk.1
      exact checkE6Loop_sound 9 1 he6_chk e6 he6 hp6.pos hlim hdef6 hkill6
    · exact checkP6Inner_sound fuel (p0 + 2) hchk.2 p6 e6 hp6 (by omega) (by omega) (by omega) hp6_ub he6 hlim hdef6 hkill6 hp6_gt17

lemma checkP6Outer_sound {p4 w5 s5 ub6 : ℕ} :
    ∀ fuel p0 (hchk : checkP6Outer p4 w5 s5 ub6 fuel p0 = true)
      p6 e6 (hp6 : p6.Prime) (hp6_lo : p0 ≤ p6) (hp6_par : p0 % 2 = p6 % 2)
      (hp6_ub : p6 ≤ ub6) (he6 : 1 ≤ e6)
      (hlim : w5 * p6 ^ e6 * (p6 + 2) < LIMIT)
      (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
      (hkill6 : hasKillBase p4 (powSum p6 e6) = false) (hp6_gt17 : 17 < p6),
      checkW6 p4 p6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) = true
  | 0, _, hchk, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkP6Outer] at hchk
  | fuel + 1, p0, hchk, p6, e6, hp6, hp6_lo, hp6_par, hp6_ub, he6, hlim, hdef6, hkill6, hp6_gt17 => by
    unfold checkP6Outer at hchk
    have h1 : Nat.blt ub6 p0 = false := blt_false (le_trans hp6_lo hp6_ub)
    have h2 : Nat.ble LIMIT (w5 * p0 * (p0 + 2)) = false := by
      have hle : w5 * p0 * (p0 + 2) ≤ w5 * p6 ^ e6 * (p6 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left w5 (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))) (by omega)
      exact ble_false (lt_of_le_of_lt hle hlim)
    rw [h1, if_neg Bool.false_ne_true, h2, if_neg Bool.false_ne_true, Bool.and_eq_true] at hchk
    by_cases hlt : p6 < p0 + 256
    · exact checkP6Inner_sound 128 p0 hchk.1 p6 e6 hp6 hp6_lo hlt hp6_par hp6_ub he6 hlim hdef6 hkill6 hp6_gt17
    · exact checkP6Outer_sound fuel (p0 + 256) hchk.2 p6 e6 hp6 (by omega) (by omega) hp6_ub he6 hlim hdef6 hkill6 hp6_gt17

lemma checkE5Loop_sound {p4 w4 s4 p5 : ℕ} :
    ∀ fuel e0 (hchk : checkE5Loop p4 w4 s4 p5 fuel (p5 ^ e0) (powSum p5 e0) = true)
      e5 p6 e6 (he5 : e0 ≤ e5) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
      (hp56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
      (hlim : w4 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT)
      (hdef5 : s4 * powSum p5 e5 < 2 * (w4 * p5 ^ e5))
      (hdef6 : s4 * powSum p5 e5 * powSum p6 e6 < 2 * (w4 * p5 ^ e5 * p6 ^ e6))
      (hab : 2 * (w4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) < s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7)
      (hp67 : p6 + 2 ≤ p7)
      (hkill5 : hasKillBase p4 (powSum p5 e5) = false)
      (hkill6 : hasKillBase p4 (powSum p6 e6) = false) (hp5_gt17 : 17 < p5),
      checkW6 p4 p6 (w4 * p5 ^ e5 * p6 ^ e6) (s4 * powSum p5 e5 * powSum p6 e6) = true
  | 0, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkE5Loop] at hchk
  | fuel + 1, e0, hchk, e5, p6, e6, he5, hp5, hp6, hp7, hp56, he6, hlim, hdef5, hdef6, hab, hp67, hkill5, hkill6, hp5_gt17 => by
    unfold checkE5Loop at hchk
    dsimp only at hchk
    have h1 : Nat.ble LIMIT (w4 * p5 ^ e0 * (p5 + 2) * (p5 + 4)) = false := by
      have h5 : p5 ^ e0 ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he5
      have h6 : p5 + 2 ≤ p6 ^ e6 := le_trans hp56 (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have hle : w4 * p5 ^ e0 * (p5 + 2) * (p5 + 4) ≤ w4 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4 h5) h6) (by omega)
      exact ble_false (lt_of_le_of_lt hle hlim)
    rw [h1, if_neg Bool.false_ne_true] at hchk
    have h2 : Nat.ble (2 * (w4 * p5 ^ e0)) (s4 * powSum p5 e0) = false := by
      by_cases hle : 2 * (w4 * p5 ^ e0) ≤ s4 * powSum p5 e0
      · exfalso
        have hmono : ∀ d, 2 * (w4 * p5 ^ (e0 + d)) ≤ s4 * powSum p5 (e0 + d) := by
          intro d; induction d with
          | zero => simpa using hle
          | succ d ih =>
            have hp1 : p5 ^ (e0 + (d + 1)) = p5 ^ (e0 + d) * p5 := by
              rw [show e0 + (d + 1) = (e0 + d) + 1 by omega, pow_succ]
            have hs1 : powSum p5 (e0 + (d + 1)) = powSum p5 (e0 + d) * p5 + 1 := by
              rw [show e0 + (d + 1) = (e0 + d) + 1 by omega, powSum]
            rw [hp1, hs1, mul_add, mul_one,
              show 2 * (w4 * (p5 ^ (e0 + d) * p5)) = 2 * (w4 * p5 ^ (e0 + d)) * p5 by ring,
              show s4 * (powSum p5 (e0 + d) * p5) = s4 * powSum p5 (e0 + d) * p5 by ring]
            exact le_trans (Nat.mul_le_mul_right p5 ih) (Nat.le_add_right _ _)
        have hbad := hmono (e5 - e0)
        rw [Nat.add_sub_cancel' he5] at hbad; omega
      · exact ble_false (Nat.lt_of_not_le hle)
    rw [h2, if_neg Bool.false_ne_true, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le he5 with rfl | hgt
    · rw [hkill5, if_neg Bool.false_ne_true] at hchk
      have hab2 : 2 * (w4 * p5 ^ e0) * (p6 - 1) * (p6 + 1) < (s4 * powSum p5 e0) * p6 * (p6 + 2) := by
        have h0 := ab_tail2 hp6.one_lt hp7.one_lt hp6.one_lt (by omega : 1 < p6 + 2) le_rfl hp67 hab
        have ha : (p6 + 2) - 1 = p6 + 1 := by omega
        simpa [ha] using h0
      have hub6 : p6 ≤ (2 * (s4 * powSum p5 e0)) / (2 * (w4 * p5 ^ e0) - s4 * powSum p5 e0) + 1 :=
        le_div_add_one_of_mul_lt (by omega) (d_bound_tail2 hdef5 (by omega) hab2)
      have hodd5 : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
      have hodd6 : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
      exact checkP6Outer_sound 35 (p5 + 2) hchk.1 p6 e6 hp6 hp56 (by omega) hub6 he6 hlim hdef6 hkill6 (by omega)
    · have hnext : checkE5Loop p4 w4 s4 p5 fuel (p5 ^ (e0 + 1)) (powSum p5 (e0 + 1)) = true := by
        simpa [pow_succ, powSum] using hchk.2
      exact checkE5Loop_sound fuel (e0 + 1) hnext e5 p6 e6 hgt hp5 hp6 hp7 hp56 he6 hlim hdef5 hdef6 hab hp67 hkill5 hkill6 hp5_gt17

lemma checkP5Loop_sound {p4 w4 s4 ub5 p7 e7 : ℕ} :
    ∀ fuel p0 (hchk : checkP5Loop p4 w4 s4 ub5 fuel p0 = true)
      p5 e5 p6 e6 (hp5 : p5.Prime) (hp6 : p6.Prime)
      (hp5_lo : p0 ≤ p5) (hp5_par : p0 % 2 = p5 % 2) (hp5_ub : p5 ≤ ub5)
      (hp56 : p5 + 2 ≤ p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
      (hlim : w4 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT)
      (hdef5 : s4 * powSum p5 e5 < 2 * (w4 * p5 ^ e5))
      (hdef6 : s4 * powSum p5 e5 * powSum p6 e6 < 2 * (w4 * p5 ^ e5 * p6 ^ e6))
      (hab : 2 * (w4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) < s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7)
      (hp7 : p7.Prime)
      (hkill5 : hasKillBase p4 (powSum p5 e5) = false)
      (hkill6 : hasKillBase p4 (powSum p6 e6) = false)
      (hp67 : p6 + 2 ≤ p7) (hp5_gt17 : 17 < p5),
      checkW6 p4 p6 (w4 * p5 ^ e5 * p6 ^ e6) (s4 * powSum p5 e5 * powSum p6 e6) = true
  | 0, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkP5Loop] at hchk
  | fuel + 1, p0, hchk, p5, e5, p6, e6, hp5, hp6, hp5_lo, hp5_par, hp5_ub, hp56, he5, he6, hlim, hdef5, hdef6, hab, hp7, hkill5, hkill6, hp67, hp5_gt17 => by
    unfold checkP5Loop at hchk
    have h1 : Nat.blt ub5 p0 = false := blt_false (le_trans hp5_lo hp5_ub)
    have h2 : Nat.ble LIMIT (w4 * p0 * (p0 + 2) * (p0 + 4)) = false := by
      have h5 : p0 ≤ p5 ^ e5 := le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)
      have h6 : p0 + 2 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have hle : w4 * p0 * (p0 + 2) * (p0 + 4) ≤ w4 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4 h5) h6) (by omega)
      exact ble_false (lt_of_le_of_lt hle hlim)
    rw [h1, if_neg Bool.false_ne_true, h2, if_neg Bool.false_ne_true, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hp5_lo with rfl | hgt
    · rw [hasSmallFactor_false_of_prime hp5 hp5_gt17, if_neg Bool.false_ne_true] at hchk
      have he5_chk : checkE5Loop p4 w4 s4 p0 9 (p0 ^ 1) (powSum p0 1) = true := by
        simpa [pow_one, powSum] using hchk.1
      exact checkE5Loop_sound 9 1 he5_chk e5 p6 e6 he5 hp5 hp6 hp7 hp56 he6 hlim hdef5 hdef6 hab hp67 hkill5 hkill6 hp5_gt17
    · exact checkP5Loop_sound fuel (p0 + 2) hchk.2 p5 e5 p6 e6 hp5 hp6 (by omega) (by omega) hp5_ub hp56 he5 he6 hlim hdef5 hdef6 hab hp7 hkill5 hkill6 hp67 hp5_gt17

/- ### Kernel certificates for `p4 = 19`, `nxt5 = 21` (`surv_e4 = [1, 2, 3, 4, 6, 7, 8]`, `kill = {5: 7}`, `ab = []`) -/
theorem ok_p4_19_e4_1 : checkP5Loop 19 52575831 103072000 149 85 21 = true := by decide +kernel
theorem ok_p4_19_e4_2 : checkP5Loop 19 998940789 1963521600 172 85 21 = true := by decide +kernel
theorem ok_p4_19_e4_3 : checkP5Loop 19 18979874991 37312064000 173 85 21 = true := by decide +kernel
theorem ok_p4_19_e4_4 : checkP5Loop 19 360617624829 708934369600 173 85 21 = true := by decide +kernel
theorem ok_p4_19_e4_6 : checkP5Loop 19 130182962563269 255925410497600 173 85 21 = true := by decide +kernel
theorem ok_p4_19_e4_7 : checkP5Loop 19 2473476288702111 4862582804608000 173 85 21 = true := by decide +kernel
theorem ok_p4_19_e4_8 : checkP5Loop 19 46996049485340109 92389073292705600 173 85 21 = true := by decide +kernel

lemma split_p4_19_e4 {e4 : ℕ} (hlo : 1 ≤ e4) (hhi : ¬ 9 ≤ e4) (h5 : e4 ≠ 5) :
    e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 7 ∨ e4 = 8 := by
  have hlt : e4 < 9 := Nat.lt_of_not_le hhi
  interval_cases e4 <;> first | exact absurd rfl h5 | decide


lemma check_p4_19 {e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (he4 : 1 ≤ e4) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_lo : 21 ≤ p5) (hp56 : p5 + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hsize : 2767149 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < LIMIT)
    (hdef4 : 5153600 * powSum 19 e4 < 2 * (2767149 * 19 ^ e4))
    (hdef5 : 5153600 * powSum 19 e4 * powSum p5 e5 < 2 * (2767149 * 19 ^ e4 * p5 ^ e5))
    (hdef6 : 5153600 * powSum 19 e4 * powSum p5 e5 * powSum p6 e6 < 2 * (2767149 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6))
    (hab : 2 * (2767149 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) < 5153600 * powSum 19 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7)
    (hnot7 : ¬ 7 ∣ 5153600 * powSum 19 e4 * powSum p5 e5 * powSum p6 e6)
    (hnotq2 : ¬ 11 ∣ 5153600 * powSum 19 e4 * powSum p5 e5 * powSum p6 e6)
    (hnotp4 : ¬ 19 ∣ 5153600 * powSum 19 e4 * powSum p5 e5 * powSum p6 e6) :
    checkW6 19 p6 (2767149 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6) (5153600 * powSum 19 e4 * powSum p5 e5 * powSum p6 e6) = true := by
  have he4_lt : ¬ 9 ≤ e4 := by
    intro hge
    have h4 : 19 ^ 9 ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide) hge
    have h5 : 21 ≤ p5 ^ e5 := le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)
    have h6 : 23 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 25 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have hbig : 2767149 * 19 ^ 9 * 21 * 23 * 25 ≤ 2767149 * 19 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) h5) h6) h7
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have he4_ne5 : e4 ≠ 5 := by
    intro h; subst h
    have hq : 7 ∣ powSum 19 5 := ⟨373380, by decide⟩
    exact hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have hkill5 : hasKillBase 19 (powSum p5 e5) = false := hasKillBase_false
    (fun h => hnot7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    (fun h => hnotq2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    (fun h => hnotp4 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have hkill6 : hasKillBase 19 (powSum p6 e6) = false := hasKillBase_false
    (fun h => hnot7 (dvd_mul_of_dvd_right h _))
    (fun h => hnotq2 (dvd_mul_of_dvd_right h _))
    (fun h => hnotp4 (dvd_mul_of_dvd_right h _))
  have hodd5 : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have he4_cases := split_p4_19_e4 he4 he4_lt he4_ne5
  rcases he4_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw4 : 2767149 * 19 ^ 1 = 52575831 := by norm_num
    have hs4 : 5153600 * powSum 19 1 = 103072000 := by decide
    have hlim6 : 52575831 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT := by
      rw [← hw4]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7))) hsize
    have hub5 : p5 ≤ 149 := by
      have hab3 : 2 * 52575831 * (p5 - 1) * (p5 + 1) * (p5 + 3) < 103072000 * p5 * (p5 + 2) * (p5 + 4) := by
        have h0 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt hp5.one_lt (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
          le_rfl hp56 (by omega) (hw4 ▸ hs4 ▸ hab)
        have ha1 : (p5 + 2) - 1 = p5 + 1 := by omega
        have ha2 : (p5 + 4) - 1 = p5 + 3 := by omega
        simpa [ha1, ha2] using h0
      have hd := d_bound_tail3 (hw4 ▸ hs4 ▸ hdef4) (by omega) hab3
      exact le_div_add_one_of_mul_lt (by decide) hd
    rw [hw4, hs4]
    exact checkP5Loop_sound 85 21 ok_p4_19_e4_1 p5 e5 p6 e6 hp5 hp6 hp5_lo (by omega) hub5 hp56 he5 he6
      hlim6 (hw4 ▸ hs4 ▸ hdef5) (hw4 ▸ hs4 ▸ hdef6) (hw4 ▸ hs4 ▸ hab) hp7 hkill5 hkill6 (by omega) (by omega)
  · have hw4 : 2767149 * 19 ^ 2 = 998940789 := by norm_num
    have hs4 : 5153600 * powSum 19 2 = 1963521600 := by decide
    have hlim6 : 998940789 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT := by
      rw [← hw4]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7))) hsize
    have hub5 : p5 ≤ 172 := by
      have hab3 : 2 * 998940789 * (p5 - 1) * (p5 + 1) * (p5 + 3) < 1963521600 * p5 * (p5 + 2) * (p5 + 4) := by
        have h0 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt hp5.one_lt (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
          le_rfl hp56 (by omega) (hw4 ▸ hs4 ▸ hab)
        have ha1 : (p5 + 2) - 1 = p5 + 1 := by omega
        have ha2 : (p5 + 4) - 1 = p5 + 3 := by omega
        simpa [ha1, ha2] using h0
      have hd := d_bound_tail3 (hw4 ▸ hs4 ▸ hdef4) (by omega) hab3
      exact le_div_add_one_of_mul_lt (by decide) hd
    rw [hw4, hs4]
    exact checkP5Loop_sound 85 21 ok_p4_19_e4_2 p5 e5 p6 e6 hp5 hp6 hp5_lo (by omega) hub5 hp56 he5 he6
      hlim6 (hw4 ▸ hs4 ▸ hdef5) (hw4 ▸ hs4 ▸ hdef6) (hw4 ▸ hs4 ▸ hab) hp7 hkill5 hkill6 (by omega) (by omega)
  · have hw4 : 2767149 * 19 ^ 3 = 18979874991 := by norm_num
    have hs4 : 5153600 * powSum 19 3 = 37312064000 := by decide
    have hlim6 : 18979874991 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT := by
      rw [← hw4]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7))) hsize
    have hub5 : p5 ≤ 173 := by
      have hab3 : 2 * 18979874991 * (p5 - 1) * (p5 + 1) * (p5 + 3) < 37312064000 * p5 * (p5 + 2) * (p5 + 4) := by
        have h0 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt hp5.one_lt (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
          le_rfl hp56 (by omega) (hw4 ▸ hs4 ▸ hab)
        have ha1 : (p5 + 2) - 1 = p5 + 1 := by omega
        have ha2 : (p5 + 4) - 1 = p5 + 3 := by omega
        simpa [ha1, ha2] using h0
      have hd := d_bound_tail3 (hw4 ▸ hs4 ▸ hdef4) (by omega) hab3
      exact le_div_add_one_of_mul_lt (by decide) hd
    rw [hw4, hs4]
    exact checkP5Loop_sound 85 21 ok_p4_19_e4_3 p5 e5 p6 e6 hp5 hp6 hp5_lo (by omega) hub5 hp56 he5 he6
      hlim6 (hw4 ▸ hs4 ▸ hdef5) (hw4 ▸ hs4 ▸ hdef6) (hw4 ▸ hs4 ▸ hab) hp7 hkill5 hkill6 (by omega) (by omega)
  · have hw4 : 2767149 * 19 ^ 4 = 360617624829 := by norm_num
    have hs4 : 5153600 * powSum 19 4 = 708934369600 := by decide
    have hlim6 : 360617624829 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT := by
      rw [← hw4]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7))) hsize
    have hub5 : p5 ≤ 173 := by
      have hab3 : 2 * 360617624829 * (p5 - 1) * (p5 + 1) * (p5 + 3) < 708934369600 * p5 * (p5 + 2) * (p5 + 4) := by
        have h0 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt hp5.one_lt (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
          le_rfl hp56 (by omega) (hw4 ▸ hs4 ▸ hab)
        have ha1 : (p5 + 2) - 1 = p5 + 1 := by omega
        have ha2 : (p5 + 4) - 1 = p5 + 3 := by omega
        simpa [ha1, ha2] using h0
      have hd := d_bound_tail3 (hw4 ▸ hs4 ▸ hdef4) (by omega) hab3
      exact le_div_add_one_of_mul_lt (by decide) hd
    rw [hw4, hs4]
    exact checkP5Loop_sound 85 21 ok_p4_19_e4_4 p5 e5 p6 e6 hp5 hp6 hp5_lo (by omega) hub5 hp56 he5 he6
      hlim6 (hw4 ▸ hs4 ▸ hdef5) (hw4 ▸ hs4 ▸ hdef6) (hw4 ▸ hs4 ▸ hab) hp7 hkill5 hkill6 (by omega) (by omega)
  · have hw4 : 2767149 * 19 ^ 6 = 130182962563269 := by norm_num
    have hs4 : 5153600 * powSum 19 6 = 255925410497600 := by decide
    have hlim6 : 130182962563269 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT := by
      rw [← hw4]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7))) hsize
    have hub5 : p5 ≤ 173 := by
      have hab3 : 2 * 130182962563269 * (p5 - 1) * (p5 + 1) * (p5 + 3) < 255925410497600 * p5 * (p5 + 2) * (p5 + 4) := by
        have h0 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt hp5.one_lt (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
          le_rfl hp56 (by omega) (hw4 ▸ hs4 ▸ hab)
        have ha1 : (p5 + 2) - 1 = p5 + 1 := by omega
        have ha2 : (p5 + 4) - 1 = p5 + 3 := by omega
        simpa [ha1, ha2] using h0
      have hd := d_bound_tail3 (hw4 ▸ hs4 ▸ hdef4) (by omega) hab3
      exact le_div_add_one_of_mul_lt (by decide) hd
    rw [hw4, hs4]
    exact checkP5Loop_sound 85 21 ok_p4_19_e4_6 p5 e5 p6 e6 hp5 hp6 hp5_lo (by omega) hub5 hp56 he5 he6
      hlim6 (hw4 ▸ hs4 ▸ hdef5) (hw4 ▸ hs4 ▸ hdef6) (hw4 ▸ hs4 ▸ hab) hp7 hkill5 hkill6 (by omega) (by omega)
  · have hw4 : 2767149 * 19 ^ 7 = 2473476288702111 := by norm_num
    have hs4 : 5153600 * powSum 19 7 = 4862582804608000 := by decide
    have hlim6 : 2473476288702111 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT := by
      rw [← hw4]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7))) hsize
    have hub5 : p5 ≤ 173 := by
      have hab3 : 2 * 2473476288702111 * (p5 - 1) * (p5 + 1) * (p5 + 3) < 4862582804608000 * p5 * (p5 + 2) * (p5 + 4) := by
        have h0 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt hp5.one_lt (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
          le_rfl hp56 (by omega) (hw4 ▸ hs4 ▸ hab)
        have ha1 : (p5 + 2) - 1 = p5 + 1 := by omega
        have ha2 : (p5 + 4) - 1 = p5 + 3 := by omega
        simpa [ha1, ha2] using h0
      have hd := d_bound_tail3 (hw4 ▸ hs4 ▸ hdef4) (by omega) hab3
      exact le_div_add_one_of_mul_lt (by decide) hd
    rw [hw4, hs4]
    exact checkP5Loop_sound 85 21 ok_p4_19_e4_7 p5 e5 p6 e6 hp5 hp6 hp5_lo (by omega) hub5 hp56 he5 he6
      hlim6 (hw4 ▸ hs4 ▸ hdef5) (hw4 ▸ hs4 ▸ hdef6) (hw4 ▸ hs4 ▸ hab) hp7 hkill5 hkill6 (by omega) (by omega)
  · have hw4 : 2767149 * 19 ^ 8 = 46996049485340109 := by norm_num
    have hs4 : 5153600 * powSum 19 8 = 92389073292705600 := by decide
    have hlim6 : 46996049485340109 * p5 ^ e5 * p6 ^ e6 * (p6 + 2) < LIMIT := by
      rw [← hw4]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hp67 (Nat.le_self_pow (Nat.ne_of_gt he7) p7))) hsize
    have hub5 : p5 ≤ 173 := by
      have hab3 : 2 * 46996049485340109 * (p5 - 1) * (p5 + 1) * (p5 + 3) < 92389073292705600 * p5 * (p5 + 2) * (p5 + 4) := by
        have h0 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt hp5.one_lt (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
          le_rfl hp56 (by omega) (hw4 ▸ hs4 ▸ hab)
        have ha1 : (p5 + 2) - 1 = p5 + 1 := by omega
        have ha2 : (p5 + 4) - 1 = p5 + 3 := by omega
        simpa [ha1, ha2] using h0
      have hd := d_bound_tail3 (hw4 ▸ hs4 ▸ hdef4) (by omega) hab3
      exact le_div_add_one_of_mul_lt (by decide) hd
    rw [hw4, hs4]
    exact checkP5Loop_sound 85 21 ok_p4_19_e4_8 p5 e5 p6 e6 hp5 hp6 hp5_lo (by omega) hub5 hp56 he5 he6
      hlim6 (hw4 ▸ hs4 ▸ hdef5) (hw4 ▸ hs4 ▸ hdef6) (hw4 ▸ hs4 ▸ hab) hp7 hkill5 hkill6 (by omega) (by omega)


/- ## Section 5: Arithmetic helpers & shared `main_factored` -/

lemma d6_mul_p7_lt {w6 s6 p7 e7 : ℕ} (hp7 : 1 < p7) (hdef : s6 < 2 * w6)
    (hab : 2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7) :
    (2 * w6 - s6) * p7 < 2 * w6 := by
  have h1 : 2 * w6 * (p7 - 1) < s6 * p7 := ab_tail1 hp7 hp7 le_rfl hab
  have h6 : 2 * w6 * (p7 - 1) + 2 * w6 = 2 * w6 * p7 := by
    have : (p7 - 1) + 1 = p7 := by omega
    calc 2 * w6 * (p7 - 1) + 2 * w6 = 2 * w6 * ((p7 - 1) + 1) := by ring
      _ = 2 * w6 * p7 := by rw [this]
  have h7 : (2 * w6 - s6) * p7 + s6 * p7 = 2 * w6 * p7 := by
    have : (2 * w6 - s6) + s6 = 2 * w6 := by omega
    calc (2 * w6 - s6) * p7 + s6 * p7 = ((2 * w6 - s6) + s6) * p7 := by ring
      _ = 2 * w6 * p7 := by rw [this]
  omega

lemma not_dvd_of_d6_lt8 {q w s : ℕ} (hq : 7 ≤ q) (hdef : s < 2 * w) (heven : 2 ∣ s)
    (hlt : ¬ 8 ≤ 2 * w - s) (hqw : q ∣ w) : ¬ q ∣ s := by
  intro hqs
  have hqd : q ∣ 2 * w - s := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
  have hle : q ≤ 2 * w - s := Nat.le_of_dvd (Nat.sub_pos_of_lt hdef) hqd
  obtain ⟨k, hk⟩ := heven
  omega

lemma not_dvd_of_E_bad {q n sn : ℕ} (hq : q = 7 ∨ q = 11 ∨ (q.Prime ∧ 17 ≤ q)) (hqn : q ∣ n)
    (hE : sn - 2 * n = 2 ∨ sn - 2 * n = 6 ∨ sn - 2 * n = 26) : ¬ q ∣ sn := by
  intro hqs
  have hqE : q ∣ sn - 2 * n := Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
  rcases hE with h | h | h
  · rw [h] at hqE
    rcases hq with rfl | rfl | ⟨_, h17⟩
    · exact absurd hqE (by decide)
    · exact absurd hqE (by decide)
    · have := Nat.le_of_dvd (by decide) hqE; omega
  · rw [h] at hqE
    rcases hq with rfl | rfl | ⟨_, h17⟩
    · exact absurd hqE (by decide)
    · exact absurd hqE (by decide)
    · have := Nat.le_of_dvd (by decide) hqE; omega
  · rw [h] at hqE
    rcases hq with rfl | rfl | ⟨hqp, h17⟩
    · exact absurd hqE (by decide)
    · exact absurd hqE (by decide)
    · have h26 : (26 : ℕ) = 2 * 13 := by decide
      rw [h26] at hqE
      rcases hqp.dvd_mul.mp hqE with h2 | h13
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) h13; omega

lemma main_factored {n p4 e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (hp4 : p4.Prime) (hp4_odd : Odd p4) (hp4_lo : 19 ≤ p4) (hp4_le : p4 ≤ 19) (he4_min : 1 ≤ e4) 
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he4 : 1 ≤ e4) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_odd : Odd p5) (hp6_odd : Odd p6) (hp7_odd : Odd p7)
    (hp45 : p4 + 2 ≤ p5) (hp5_lo : 21 ≤ p5) (hp56 : p5 + 2 ≤ p6) (hp67 : p6 + 2 ≤ p7)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hn_eq : n = 2767149 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hcheck :
      let w4 := 2767149 * p4 ^ e4
      let s4 := 5153600 * powSum p4 e4
      let w5 := w4 * p5 ^ e5
      let s5 := s4 * powSum p5 e5
      let w6 := w5 * p6 ^ e6
      let s6 := s5 * powSum p6 e6
      s4 < 2 * w4 → s5 < 2 * w5 → s6 < 2 * w6 →
      2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7 →
      ¬ 7 ∣ s6 → ¬ 11 ∣ s6 → ¬ p4 ∣ s6 →
      checkW6 p4 p6 w6 s6 = true) :
    n.Pseudoperfect := by
  set w4 := 2767149 * p4 ^ e4
  set s4 := 5153600 * powSum p4 e4
  set w5 := w4 * p5 ^ e5
  set s5 := s4 * powSum p5 e5
  set w6 := w5 * p6 ^ e6
  set s6 := s5 * powSum p6 e6
  have hw4_pos : 0 < w4 := Nat.mul_pos (by decide) (pow_pos hp4.pos e4)
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos hp5.pos e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop34p : Nat.Coprime 2767149 p4 := coprime_w3_gt11 hp4 (by omega)
  have hcop34 : Nat.Coprime 2767149 (p4 ^ e4) := hcop34p.pow_right e4
  have hcop45p : Nat.Coprime w4 p5 :=
    Nat.Coprime.mul_left (coprime_w3_gt11 hp5 (by omega)) (coprime_pow_prime_of_lt hp4 hp5 (by omega))
  have hcop45 : Nat.Coprime w4 (p5 ^ e5) := hcop45p.pow_right e5
  have hcop56p : Nat.Coprime w5 p6 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w3_gt11 hp6 (by omega))
      (coprime_pow_prime_of_lt hp4 hp6 (by omega))) (coprime_pow_prime_of_lt hp5 hp6 (by omega))
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w3_gt11 hp7 (by omega))
      (coprime_pow_prime_of_lt hp4 hp7 (by omega))) (coprime_pow_prime_of_lt hp5 hp7 (by omega)))
      (coprime_pow_prime_of_lt hp6 hp7 (by omega))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hsig4 : sigma 1 w4 = s4 := by dsimp only [w4, s4]; rw [sigma_mul_coprime hcop34, sigma_w3, powSum_eq_sigma hp4]
  have hsig5 : sigma 1 w5 = s5 := by dsimp only [w5, s5]; rw [sigma_mul_coprime hcop45, hsig4, powSum_eq_sigma hp5]
  have hsig6 : sigma 1 w6 = s6 := by dsimp only [w6, s6]; rw [sigma_mul_coprime hcop56, hsig5, powSum_eq_sigma hp6]
  have hsig_n : sigma 1 n = s6 * powSum p7 e7 := by rw [hn_eq, sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
  have hdef_of_fac : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha hb heq
    apply deficient_sigma_lt (hprim a (Nat.mem_properDivisors.mpr ⟨⟨b, heq⟩, ?_⟩))
    rw [heq]; exact lt_mul_of_one_lt_right ha hb
  have hgt1_pow : ∀ {p e : ℕ}, 1 < p → 1 ≤ e → 1 < p ^ e := fun {p _e} hp he =>
    lt_of_lt_of_le hp (Nat.le_self_pow (Nat.ne_of_gt he) p)
  have hgt1_mul : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun ha hb =>
    lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (lt_trans zero_lt_one hb))
  have hdef4 : s4 < 2 * w4 := by
    rw [← hsig4]
    exact hdef_of_fac hw4_pos (hgt1_mul (hgt1_mul (hgt1_pow hp5.one_lt he5) (hgt1_pow hp6.one_lt he6)) (hgt1_pow hp7.one_lt he7))
      (by rw [hn_eq]; dsimp only [w4]; ring)
  have hdef5 : s5 < 2 * w5 := by
    rw [← hsig5]
    exact hdef_of_fac hw5_pos (hgt1_mul (hgt1_pow hp6.one_lt he6) (hgt1_pow hp7.one_lt he7))
      (by rw [hn_eq]; dsimp only [w5, w4]; ring)
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]
    exact hdef_of_fac hw6_pos (hgt1_pow hp7.one_lt he7) hn_eq
  have hdef_prev7 : ∀ j, j < e7 → s6 * powSum p7 j < 2 * (w6 * p7 ^ j) := by
    intro j hjlt
    by_cases hj0 : j = 0
    · subst hj0; simpa [powSum] using hdef6
    · have hcopj : Nat.Coprime w6 (p7 ^ j) := hcop67p.pow_right j
      have hsigj : sigma 1 (w6 * p7 ^ j) = s6 * powSum p7 j := by
        rw [sigma_mul_coprime hcopj, hsig6, powSum_eq_sigma hp7]
      rw [← hsigj]
      have hpow_eq : n = (w6 * p7 ^ j) * p7 ^ (e7 - j) := by
        rw [mul_assoc w6, ← pow_add, Nat.add_sub_cancel' (le_of_lt hjlt)]
        exact hn_eq
      exact hdef_of_fac (Nat.mul_pos hw6_pos (pow_pos hp7.pos j)) (hgt1_pow hp7.one_lt (Nat.sub_pos_of_lt hjlt)) hpow_eq
  have hab_raw : 2 * (w6 * p7 ^ e7) < s6 * powSum p7 e7 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; linarith only [h]
    rwa [hsig_n, hn_eq] at h2n
  have hw4_ge : 52575831 ≤ w4 := by
    have h1 : 2767149 * 19 ^ 1 ≤ w4 := by
      dsimp only [w4]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hp4_lo 1) (Nat.pow_le_pow_right hp4.pos he4_min))
    have h0 : 52575831 = 2767149 * 19 ^ 1 := by norm_num
    rw [h0]; exact h1
  have hw5_ge : 1104092451 ≤ w5 := by
    have h1 : 52575831 * 21 ≤ w5 := by
      dsimp only [w5]
      exact Nat.mul_le_mul hw4_ge (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5))
    have h0 : 1104092451 = 52575831 * 21 := by norm_num
    rw [h0]; exact h1
  have hp5_le : p5 ≤ 27700 := by
    by_contra hgt
    have hge : 27701 ≤ p5 := Nat.lt_of_not_le hgt
    have h5 : 27701 ≤ p5 ^ e5 := le_trans hge (Nat.le_self_pow (Nat.ne_of_gt he5) p5)
    have h6 : 27701 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 27701 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have hbig : 52575831 * 27701 * 27701 * 27701 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw4_ge h5) h6) h7
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hp6_le : p6 ≤ 1058000 := by
    by_contra hgt
    have hge : 1058001 ≤ p6 := Nat.lt_of_not_le hgt
    have h6 : 1058001 ≤ p6 ^ e6 := le_trans hge (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 1058001 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have hbig : 1104092451 * 1058001 * 1058001 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h6) h7
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have h7_w6 : 7 ∣ w6 := by
    dsimp only [w6, w5, w4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 7 ∣ 2767149) _) _) _
  have hq2_w6 : 11 ∣ w6 := by
    dsimp only [w6, w5, w4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 11 ∣ 2767149) _) _) _
  have hp4_w6 : p4 ∣ w6 := by
    have hd : p4 ∣ p4 ^ e4 := dvd_pow_self p4 (Nat.ne_of_gt he4)
    dsimp only [w6, w5, w4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hs6_even : 2 ∣ s6 := by
    dsimp only [s6, s5, s4]
    refine ⟨2576800 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6, ?_⟩
    ring
  have hd6_ge : 8 ≤ 2 * w6 - s6 := by
    by_contra hlt
    have hchk := hcheck hdef4 hdef5 hdef6 hab_raw
      (not_dvd_of_d6_lt8 (by decide) hdef6 hs6_even hlt h7_w6)
      (not_dvd_of_d6_lt8 (by decide) hdef6 hs6_even hlt hq2_w6)
      (not_dvd_of_d6_lt8 (by omega) hdef6 hs6_even hlt hp4_w6)
    exact hlt (checkW6_d6_ge hchk)
  have hrat3 : 83 * 2767149 ≤ 100 * 2307954 := by norm_num
  have hcov4 := covBad_lift_new_prime_pow hp4 (by decide : 0 < 2767149) hcop34p cov_w3 bad_le bad_run
    (by linarith only [hp4_le] : (2 + 1) * p4 + 26 ≤ 2307954) e4
  set U4 := p4 ^ e4 * 2307954
  have hU4_ge : 43851126 ≤ U4 := by
    have h1 : 19 ^ 1 * 2307954 ≤ U4 :=
      Nat.mul_le_mul_right 2307954 (le_trans (Nat.pow_le_pow_left hp4_lo 1) (Nat.pow_le_pow_right hp4.pos he4_min))
    have h0 : 43851126 = 19 ^ 1 * 2307954 := by norm_num
    rw [h0]; exact h1
  have hrat4 : 83 * w4 ≤ 100 * U4 := by
    have h1 := Nat.mul_le_mul_left (p4 ^ e4) hrat3
    linarith only [h1, show p4 ^ e4 * (83 * 2767149) = 83 * w4 by dsimp [w4]; ring,
      show p4 ^ e4 * (100 * 2307954) = 100 * U4 by dsimp [U4]; ring]
  have hcov5 := covBad_lift_new_prime_pow hp5 hw4_pos hcop45p hcov4 bad_le bad_run
    (by linarith only [hp5_le, hU4_ge] : (2 + 1) * p5 + 26 ≤ U4) e5
  set U5 := p5 ^ e5 * U4
  have hU5_ge : 920873646 ≤ U5 := by
    have h1 : 21 * 43851126 ≤ U5 :=
      Nat.mul_le_mul (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)) hU4_ge
    have h0 : 920873646 = 21 * 43851126 := by norm_num
    rw [h0]; exact h1
  have hrat5 : 83 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (p5 ^ e5) hrat4
    linarith only [h1, show p5 ^ e5 * (83 * w4) = 83 * w5 by dsimp [w5]; ring,
      show p5 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le bad_run
    (by linarith only [hp6_le, hU5_ge] : (2 + 1) * p6 + 26 ≤ U5) e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 83 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (83 * w5) = 83 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hp7_mul : 8 * p7 < 2 * w6 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right p7 hd6_ge) (d6_mul_p7_lt hp7.one_lt hdef6 hab_raw)
  have hw6_ge : 25394126373 ≤ w6 := by
    have h1 : 2767149 * 19 ^ 1 * 21 * (21 + 2) ≤ w6 := by
      dsimp only [w6, w5, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (le_trans (Nat.pow_le_pow_left hp4_lo 1) (Nat.pow_le_pow_right hp4.pos he4_min)))
        (le_trans hp5_lo (Nat.le_self_pow (Nat.ne_of_gt he5) p5)))
        (le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
    have h0 : 25394126373 = 2767149 * 19 ^ 1 * 21 * (21 + 2) := by norm_num
    rw [h0]; exact h1
  have hstep7 : (2 + 1) * p7 + 26 ≤ U6 := by linarith only [hp7_mul, hw6_ge, hrat6]
  have hcov_n := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le bad_run hstep7 e7
  rw [← hn_eq] at hcov_n
  set Un := p7 ^ e7 * U6
  have hrat_n : 83 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    rw [hn_eq]
    linarith only [h1, show p7 ^ e7 * (83 * w6) = 83 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp7 (by omega) he7 (by rwa [hsig6]) hcop67
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BADBASE := by
    intro hmem
    have hE_eq : E = s6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have hE_mod4 : E % 4 = 2 := by
      have h4_sig : 4 ∣ sigma 1 n := by
        rw [hsig_n]; dsimp only [s6, s5, s4]
        refine ⟨1288400 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7, ?_⟩
        ring
      have hodd_n : Odd n := by
        rw [hn_eq]
        exact ((((by decide : Odd 2767149).mul hp4_odd.pow).mul hp5_odd.pow).mul hp6_odd.pow).mul hp7_odd.pow
      have h2n_lt : 2 * n < sigma 1 n := by
        have h := hab_n; unfold Nat.Abundant at h
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; linarith only [h]
      obtain ⟨k, hk⟩ := h4_sig; obtain ⟨j, hj⟩ := hodd_n
      have hE_def : E = sigma 1 n - 2 * n := rfl
      omega
    have hE_cases : E = 2 ∨ E = 6 ∨ E = 26 := by
      simp only [BADBASE, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h
      · exact Or.inl h
      · rw [h] at hE_mod4; omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hE_sn : s6 * powSum p7 e7 - 2 * n = 2 ∨ s6 * powSum p7 e7 - 2 * n = 6 ∨ s6 * powSum p7 e7 - 2 * n = 26 := by
      have h1 : E = s6 * powSum p7 e7 - 2 * n := by dsimp only [E]; rw [hsig_n]
      rwa [← h1]
    have hnot7_sn : ¬ 7 ∣ s6 * powSum p7 e7 := not_dvd_of_E_bad (Or.inl rfl) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h7_w6 _) hE_sn
    have hnotq2_sn : ¬ 11 ∣ s6 * powSum p7 e7 := not_dvd_of_E_bad (Or.inr (Or.inl rfl)) (by rw [hn_eq]; exact dvd_mul_of_dvd_left hq2_w6 _) hE_sn
    have hnotp4_sn : ¬ p4 ∣ s6 * powSum p7 e7 := not_dvd_of_E_bad (Or.inr (Or.inr ⟨hp4, by linarith only [hp4_lo]⟩)) (by rw [hn_eq]; exact dvd_mul_of_dvd_left hp4_w6 _) hE_sn
    have hchk := hcheck hdef4 hdef5 hdef6 hab_raw
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnotq2_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnotp4_sn (dvd_mul_of_dvd_left h _))
    have hs6_hi : 26 < s6 := by
      have hpos : 1 ≤ powSum p4 e4 * powSum p5 e5 * powSum p6 e6 :=
        Nat.mul_pos (Nat.mul_pos (powSum_pos p4 e4) (powSum_pos p5 e5)) (powSum_pos p6 e6)
      have hmul : s6 = 5153600 * (powSum p4 e4 * powSum p5 e5 * powSum p6 e6) := by dsimp only [s6, s5, s4]; ring
      nlinarith only [hpos, hmul]
    have hkill7 : hasKillBase p4 (powSum p7 e7) = false :=
      hasKillBase_false
        (fun h0 => hnot7_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnotq2_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnotp4_sn (dvd_mul_of_dvd_right h0 _))
    rw [hE_eq] at hE_cases
    exact checkW6_elim_sound hp7 (by omega) hp67 he7 hs6_hi hdef6 (hn_eq ▸ hsize) hab_raw hdef_prev7 hkill7 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1f⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, _, hx2f⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, _, hx3f⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, hx4_le, hx4f⟩, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  dsimp only at hx1p hx2p hx3p hx4p hx4_le
  have he1 : x1.2 = 3 := (hx1f rfl).symm
  have he2 : x2.2 = 1 := (hx2f rfl).symm
  have he3 : x3.2 = 4 := (hx3f rfl).symm
  have he4 : 1 ≤ x4.2 := hx4_le
  rcases ys with _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp5_lo, _, hp5, hp5_odd, he5, hp56, _, hp6, hp6_odd, he6, hp67, _, hp7, hp7_odd, he7, _⟩
    have hn_eq : n = 2767149 * 19 ^ x4.2 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, he1, he2, he3]
      ring
    exact hweird.2 (main_factored (p4 := 19) (by decide) (by decide) (by decide) (by decide) he4
      hsize hweird.1 hprim he4 hp5 hp6 hp7 hp5_odd hp6_odd hp7_odd (by omega) hp5_lo hp56 hp67 he5 he6 he7 hn_eq
      (fun hdef4 hdef5 hdef6 hab_raw h7 hq2 hp4 =>
        check_p4_19 he4 hp5 hp6 hp7 hp5_lo hp56 hp67 he5 he6 he7 (hn_eq ▸ hsize) hdef4 hdef5 hdef6 hab_raw h7 hq2 hp4))
  · simp at hys_len

end OMA.OddWeirdBox_w16_3cb_11p4_19

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.OddWeirdBox_w16_3cb_11p4_19.main
