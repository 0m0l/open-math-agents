import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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

namespace OMA.OddWeirdBox_35_9_7_17sq_19_23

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

/- ## Section 3: `CovBad` base `345933 = 3^2 * 7 * 17^2 * 19` (`U = 292611`, `step = 2`) -/

def BADBASE : List ℕ := [2, 5, 6, 14, 15]

lemma ok_props_bad : checkBadProps BADBASE 15 2 = true := by decide
lemma bad_le : ∀ b ∈ BADBASE, b ≤ 15 := (checkBadProps_sound ok_props_bad).1
lemma bad_run : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BADBASE := (checkBadProps_sound ok_props_bad).2

lemma ok_cov_base :
    checkCovBad BADBASE 15 345933 112 [1, 3, 7, 9, 17, 19, 21, 51] [57, 63, 119, 133, 153, 171, 289, 323, 357, 399, 867, 969, 1071, 1197, 2023, 2261, 2601, 2907, 5491, 6069, 6783, 16473, 18207, 20349, 38437, 49419, 115311] = true := by
  decide +kernel

lemma covBad_base : CovBad BADBASE 345933 292611 := by
  have h := covBad_of_check ok_cov_base
  have hu : 112 + ([57, 63, 119, 133, 153, 171, 289, 323, 357, 399, 867, 969, 1071, 1197, 2023, 2261, 2601, 2907, 5491, 6069, 6783, 16473, 18207, 20349, 38437, 49419, 115311] : List ℕ).sum = 292611 := by decide
  rwa [hu] at h

lemma ok_mod_7 : checkModCover 345933 7 13 [1, 3, 9] = true := by decide +kernel
lemma ok_mod_19 : checkModCover 345933 19 37 [1, 3, 7, 9, 17] = true := by decide +kernel

lemma covBad_lift_base (e2 e4 : ℕ) (he2 : 1 ≤ e2) (he4 : 1 ≤ e4) :
    CovBad BADBASE (3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4)
      (7 ^ (e2 - 1) * 19 ^ (e4 - 1) * 292611) := by
  have h1 := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 7) (by decide : 0 < 345933)
    covBad_base bad_le ok_mod_7 (by decide : 7 * (15 + 1) + 13 ≤ 292611 + 1) (e2 - 1)
  have hm1_pos : 0 < 345933 * 7 ^ (e2 - 1) := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 292611 ≤ 7 ^ (e2 - 1) * 292611 := Nat.le_mul_of_pos_left 292611 (pow_pos (by decide) _)
  have hp19 := checkModCover_sound ok_mod_19
  have h2 := covBad_lift_same_prime_pow (by decide : Nat.Prime 19) hm1_pos h1 bad_le
    (fun b hb => ⟨dvd_mul_of_dvd_left (hp19.1 b hb).1 _, (hp19.1 b hb).2⟩) hp19.2 (by omega) (e4 - 1)
  have hm : 345933 * 7 ^ (e2 - 1) * 19 ^ (e4 - 1) = 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 := by
    have h7p : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
    have h19p : 19 ^ 1 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [← pow_add, Nat.add_sub_cancel' he4]
    calc 345933 * 7 ^ (e2 - 1) * 19 ^ (e4 - 1)
        = 3 ^ 2 * (7 ^ 1 * 7 ^ (e2 - 1)) * 17 ^ 2 * (19 ^ 1 * 19 ^ (e4 - 1)) := by ring
      _ = 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 := by rw [h7p, h19p]
  have hU : 19 ^ (e4 - 1) * (7 ^ (e2 - 1) * 292611) = 7 ^ (e2 - 1) * 19 ^ (e4 - 1) * 292611 := by ring
  rwa [hm, hU] at h2

/- ## Section 4: Pure-`ℕ` kernel checker (`rem = 3`, all 5 BAD elements checked) -/

def hasSmallFactor (p : ℕ) : Bool :=
  Nat.beq (p % 2) 0 || Nat.beq (p % 3) 0 || Nat.beq (p % 5) 0 || Nat.beq (p % 7) 0 || Nat.beq (p % 11) 0 || Nat.beq (p % 13) 0 || Nat.beq (p % 17) 0 || Nat.beq (p % 19) 0 || Nat.beq (p % 23) 0

def hasKillBase (s : ℕ) : Bool :=
  Nat.beq (s % 17) 0 || Nat.beq (s % 19) 0 || Nat.beq (s % 23) 0

def checkE8Pow (w7 s7 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8) then true
    else if Nat.blt (2 * w7 * pe8) (s7 * s8p) then
      hasKillBase s8p ||
        (!Nat.beq (s7 * s8p - 2 * w7 * pe8) 2 && !Nat.beq (s7 * s8p - 2 * w7 * pe8) 5 &&
         !Nat.beq (s7 * s8p - 2 * w7 * pe8) 6 && !Nat.beq (s7 * s8p - 2 * w7 * pe8) 14 &&
         !Nat.beq (s7 * s8p - 2 * w7 * pe8) 15)
    else
      checkE8Pow w7 s7 q fuel (pe8 * q) (s8p * q + 1)

def checkE8One (w7 s7 p7 d7 E : ℕ) : Bool :=
  if Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0 then true
  else
    let q := (s7 - E) / d7
    Nat.ble q p7 || Nat.ble LIMIT (w7 * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      hasKillBase (q + 1)

def checkW7 (p7 w7 s7 : ℕ) : Bool :=
  if Nat.ble (2 * w7) s7 then true
  else
    let d7 := 2 * w7 - s7
    if Nat.ble d7 9 then false
    else
      let ok1 := checkE8One w7 s7 p7 d7 2 && checkE8One w7 s7 p7 d7 5 &&
        checkE8One w7 s7 p7 d7 6 && checkE8One w7 s7 p7 d7 14 && checkE8One w7 s7 p7 d7 15
      let ok2 :=
        if Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0 then true
        else
          let q := (2 * w7) / d7
          if Nat.ble q p7 || Nat.ble LIMIT (w7 * q * q) then true
          else checkE8Pow w7 s7 q 5 (q * q) (q * q + q + 1)
      ok1 && ok2

def checkP7Pow (w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7p =>
    if Nat.ble LIMIT (w6 * pe7 * (p7 + 2)) then true
    else
      let okCur :=
        if hasKillBase s7p then true
        else
          let w7 := w6 * pe7
          let s7 := s6 * s7p
          if Nat.ble (2 * w7) s7 then true else checkW7 p7 w7 s7
      okCur && checkP7Pow w6 s6 p7 fuel (pe7 * p7) (s7p * p7 + 1)

def checkP7 (w6 s6 lo7 ub7 p7 : ℕ) : Bool :=
  if Nat.blt p7 lo7 || Nat.blt ub7 p7 || Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor p7 then true
  else if Nat.ble (s6 * p7 * (p7 + 2)) (2 * w6 * (p7 - 1) * (p7 + 1)) then true
  else checkP7Pow w6 s6 p7 9 p7 (p7 + 1)

def checkB7Loop (w6 s6 lo7 ub7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b7 =>
    if Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2)) then true
    else
      MOD210_COP.all (fun r7 => checkP7 w6 s6 lo7 ub7 (b7 + r7)) &&
      checkB7Loop w6 s6 lo7 ub7 fuel (b7 + 210)

def checkW6 (p6 w6 s6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let b := s6 / d6 + 1
    let lo7 := if Nat.ble (p6 + 2) b then b else p6 + 2
    let ub7 := (2 * s6) / d6 + 1
    let b7_0 := (lo7 / 210) * 210
    checkB7Loop w6 s6 lo7 ub7 55 b7_0

def checkP6Pow (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2) * (p6 + 4)) then true
    else
      let okCur :=
        if hasKillBase s6p then true
        else
          let w6 := w5 * pe6
          let s6 := s5 * s6p
          if Nat.ble (2 * w6) s6 then true else checkW6 p6 w6 s6
      okCur && checkP6Pow w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkP6 (w5 s5 lo6 ub6 p6 : ℕ) : Bool :=
  if Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) || hasSmallFactor p6 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow w5 s5 p6 9 p6 (p6 + 1)

def checkB6Loop (w5 s5 lo6 ub6 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b6 =>
    if Nat.blt ub6 b6 || Nat.ble LIMIT (w5 * b6 * (b6 + 2) * (b6 + 4)) then true
    else
      MOD210_COP.all (fun r6 => checkP6 w5 s5 lo6 ub6 (b6 + r6)) &&
      checkB6Loop w5 s5 lo6 ub6 fuel (b6 + 210)

def checkW5 (w5 s5 : ℕ) : Bool :=
  if Nat.ble (2 * w5) s5 then true
  else
    let d5 := 2 * w5 - s5
    let b := s5 / d5 + 1
    let lo6 := if Nat.ble 29 b then b else 29
    let ub6 := (3 * s5) / d5 + 1
    let b6_0 := (lo6 / 210) * 210
    checkB6Loop w5 s5 lo6 ub6 4 b6_0

def checkE5Loop (w4 s4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * 29 * 31 * 33) then true
    else
      let okCur :=
        if hasKillBase s5p then true
        else checkW5 (w4 * pe5) (s4 * s5p)
      okCur && checkE5Loop w4 s4 fuel (pe5 * 23) (s5p * 23 + 1)

def checkE4Loop (w3 s3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * 23 * 29 * 31 * 33) then true
    else
      let okCur :=
        if hasKillBase s4p then true
        else checkE5Loop (w3 * pe4) (s3 * s4p) 10 23 24
      okCur && checkE4Loop w3 s3 fuel (pe4 * 19) (s4p * 19 + 1)

/- ### Soundness of the checker -/

lemma hasSmallFactor_false_of_prime {p : ℕ} (hp : p.Prime) (hp_gt : 23 < p) :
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
  simp [hasSmallFactor, hd 2 (by decide) (by omega), hd 3 (by decide) (by omega), hd 5 (by decide) (by omega), hd 7 (by decide) (by omega), hd 11 (by decide) (by omega), hd 13 (by decide) (by omega), hd 17 (by decide) (by omega), hd 19 (by decide) (by omega), hd 23 (by decide) (by omega)]

lemma hasKillBase_false {s : ℕ} (h17 : ¬ 17 ∣ s) (h19 : ¬ 19 ∣ s) (h23 : ¬ 23 ∣ s) :
    hasKillBase s = false := by
  have mk : ∀ q : ℕ, ¬ q ∣ s → Nat.beq (s % q) 0 = false := by
    intro q hq
    cases hb : Nat.beq (s % q) 0
    · rfl
    · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)) hq
  simp [hasKillBase, mk 17 h17, mk 19 h19, mk 23 h23]

lemma checkE8Pow_sound : ∀ (fuel : ℕ) {w7 s7 q k : ℕ},
    1 ≤ q → checkE8Pow w7 s7 q fuel (q ^ k) (powSum q k) = true →
    ∀ e8, k ≤ e8 → w7 * q ^ e8 < LIMIT →
    2 * (w7 * q ^ e8) < s7 * powSum q e8 →
    (∀ j, j < e8 → s7 * powSum q j < 2 * (w7 * q ^ j)) →
    hasKillBase (powSum q e8) = false →
    ¬ (s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 2 ∨ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 5 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 ∨ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 14 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 15)
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE8Pow] at h
  | fuel + 1, w7, s7, q, k, hq1, h, e8, hke, hlim, hab, hprev, hkill, hE => by
    simp only [checkE8Pow] at h
    have hlim_k : w7 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w7 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e8 = k
    · subst heq
      have hblt : Nat.blt (2 * w7 * q ^ e8) (s7 * powSum q e8) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte, hkill, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hmul : 2 * w7 * q ^ e8 = 2 * (w7 * q ^ e8) := by ring
      rw [hmul] at h
      rcases h with ⟨⟨⟨⟨h2, h5⟩, h6⟩, h14⟩, h15⟩
      rcases hE with hE | hE | hE | hE | hE
      · rw [hE] at h2; simp at h2
      · rw [hE] at h5; simp at h5
      · rw [hE] at h6; simp at h6
      · rw [hE] at h14; simp at h14
      · rw [hE] at h15; simp at h15
    · have hdef_k := hprev k (by omega)
      have hblt : Nat.blt (2 * w7 * q ^ k) (s7 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE8Pow w7 s7 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE8Pow_sound fuel hq1 hnext e8 (by omega) hlim hab hprev hkill hE

lemma checkE8One_sound {w7 s7 p7 p8 E : ℕ}
    (hp8 : p8.Prime) (hp8_gt7 : 7 < p8) (hp78 : p7 < p8)
    (hs7_hi : E < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 < LIMIT)
    (hab : 2 * (w7 * p8) < s7 * (p8 + 1))
    (hE_eq : s7 * (p8 + 1) - 2 * (w7 * p8) = E)
    (hkill8 : hasKillBase (p8 + 1) = false)
    (hchk : checkE8One w7 s7 p7 (2 * w7 - s7) E = true) : False := by
  set d7 := 2 * w7 - s7
  have hd7_pos : 0 < d7 := by omega
  have hmul : d7 * p8 = s7 - E := by
    have hsum : d7 * p8 + s7 * p8 = 2 * w7 * p8 := by
      have : d7 + s7 = 2 * w7 := by omega
      calc d7 * p8 + s7 * p8 = (d7 + s7) * p8 := by ring
        _ = 2 * w7 * p8 := by rw [this]
    have hmul2 : s7 * (p8 + 1) = s7 * p8 + s7 := by ring
    have h2w : 2 * (w7 * p8) = 2 * w7 * p8 := by ring
    omega
  have hmod : (s7 - E) % d7 = 0 := by rw [← hmul, Nat.mul_mod_right]
  have hdiv : (s7 - E) / d7 = p8 := by rw [← hmul, Nat.mul_div_cancel_left p8 hd7_pos]
  simp only [checkE8One] at hchk
  rw [ble_false hs7_hi, hmod] at hchk
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdiv] at hchk
  have h2 : Nat.beq (p8 % 2) 0 = false := by
    cases hb : Nat.beq (p8 % 2) 0; · rfl
    · have := (Nat.dvd_prime hp8).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h3 : Nat.beq (p8 % 3) 0 = false := by
    cases hb : Nat.beq (p8 % 3) 0; · rfl
    · have := (Nat.dvd_prime hp8).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h5 : Nat.beq (p8 % 5) 0 = false := by
    cases hb : Nat.beq (p8 % 5) 0; · rfl
    · have := (Nat.dvd_prime hp8).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  have h7 : Nat.beq (p8 % 7) 0 = false := by
    cases hb : Nat.beq (p8 % 7) 0; · rfl
    · have := (Nat.dvd_prime hp8).mp (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)); omega
  rw [ble_false hp78, ble_false hlim, h2, h3, h5, h7, hkill8] at hchk
  simp at hchk

lemma checkW7_d7_ge {p7 w7 s7 : ℕ} (hdef7 : s7 < 2 * w7) (hchk : checkW7 p7 w7 s7 = true) :
    10 ≤ 2 * w7 - s7 := by
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_contra hlt
  have hle : 2 * w7 - s7 ≤ 9 := by omega
  rw [Nat.ble_eq_true_of_le hle] at hchk; simp at hchk

lemma checkW7_elim_sound {p7 w7 s7 p8 e8 : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_gt7 : 7 < p8) (he8 : 1 ≤ e8)
    (hs7_hi : 15 < s7) (hdef7 : s7 < 2 * w7)
    (hlim : w7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hprev : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j))
    (hkill : hasKillBase (powSum p8 e8) = false)
    (hchk : checkW7 p7 w7 s7 = true)
    (hE : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 2 ∨ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 5 ∨
       s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 ∨ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 14 ∨
       s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 15) : False := by
  have hd_ge : 10 ≤ 2 * w7 - s7 := checkW7_d7_ge hdef7 hchk
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d7 := 2 * w7 - s7
  rw [ble_false (by omega : 9 < d7)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hd_pos : 0 < d7 := by omega
  by_cases he1 : e8 = 1
  · subst he1
    have hps1 : powSum p8 1 = p8 + 1 := by simp [powSum]
    rw [hps1] at hkill hE hab
    rw [pow_one] at hlim hE hab
    rcases hchk.1 with ⟨⟨⟨⟨h2, h5⟩, h6⟩, h14⟩, h15⟩
    rcases hE with hE | hE | hE | hE | hE
    · exact checkE8One_sound hp8 hp8_gt7 hp78 (by omega : 2 < s7) hdef7 hlim hab hE hkill h2
    · exact checkE8One_sound hp8 hp8_gt7 hp78 (by omega : 5 < s7) hdef7 hlim hab hE hkill h5
    · exact checkE8One_sound hp8 hp8_gt7 hp78 (by omega : 6 < s7) hdef7 hlim hab hE hkill h6
    · exact checkE8One_sound hp8 hp8_gt7 hp78 (by omega : 14 < s7) hdef7 hlim hab hE hkill h14
    · exact checkE8One_sound hp8 hp8_gt7 hp78 (by omega : 15 < s7) hdef7 hlim hab hE hkill h15
  · have he2 : 2 ≤ e8 := by omega
    have huq : d7 * p8 < 2 * w7 ∧ 2 * w7 < d7 * (p8 + 1) :=
      unique_q_bounds hp8 he2 hdef7 hab (hprev (e8 - 1) (by omega))
    obtain ⟨hmod_ne, hq_eq⟩ := unique_q_eq hd_pos huq.1 huq.2
    have hlim_q2 : w7 * p8 * p8 < LIMIT := by
      have h1 : p8 * p8 ≤ p8 ^ e8 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp8.pos he2
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have hlim_p7 : w7 * p7 * p7 < LIMIT := by
      have h1 : p7 * p7 ≤ p8 * p8 := Nat.mul_le_mul (le_of_lt hp78) (le_of_lt hp78)
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim_q2, show w7 * p7 * p7 = w7 * (p7 * p7) by ring, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have h2 := hchk.2
    have hc1 : (Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0) = false := by
      simp [ble_false hlim_p7, beq_false hmod_ne]
    rw [hc1] at h2; simp only [Bool.false_eq_true, ↓reduceIte, ← hq_eq] at h2
    have hc2 : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8 * p8)) = false := by
      simp [ble_false hp78, ble_false hlim_q2]
    rw [hc2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have hstart : checkE8Pow w7 s7 p8 5 (p8 ^ 2) (powSum p8 2) = true := by
      have ha : p8 ^ 2 = p8 * p8 := by ring
      have hb : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    exact checkE8Pow_sound 5 hp8.pos hstart e8 he2 hlim hab hprev hkill hE

lemma checkP7Pow_sound : ∀ (fuel : ℕ) {w6 s6 p7 k : ℕ},
    1 ≤ p7 → checkP7Pow w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7, k ≤ e7 → w6 * p7 ^ e7 * (p7 + 2) < LIMIT →
    s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) →
    hasKillBase (powSum p7 e7) = false →
    checkW7 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP7Pow] at h
  | fuel + 1, w6, s6, p7, k, hp7, h, e7, hke, hlim, hdef, hkill => by
    simp only [checkP7Pow] at h
    have hlim_k : w6 * p7 ^ k * (p7 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2) (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e7 = k
    · subst heq
      have h1 := h.1
      rw [hkill] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · have hnext : checkP7Pow w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP7Pow_sound fuel hp7 hnext e7 (by omega) hlim hdef hkill

lemma checkB7Loop_sound : ∀ (fuel : ℕ) {w6 s6 lo7 ub7 b7 : ℕ},
    b7 % 210 = 0 → checkB7Loop w6 s6 lo7 ub7 fuel b7 = true →
    ∀ {p7 : ℕ}, p7.Prime → 7 < p7 → lo7 ≤ p7 → p7 ≤ ub7 → b7 ≤ p7 →
    w6 * p7 * (p7 + 2) < LIMIT → checkP7 w6 s6 lo7 ub7 p7 = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB7Loop] at h
  | fuel + 1, w6, s6, lo7, ub7, b7, hmod, h, p7, hp7, hp7_gt7, hlo, hub, hb7, hlim => by
    simp only [checkB7Loop] at h
    have h1 : b7 ≤ ub7 := le_trans hb7 hub
    have h2 : w6 * b7 * (b7 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left w6 hb7) (by omega)) hlim
    rw [blt_false h1, ble_false h2] at h
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p7 < b7 + 210
    · have hr : p7 - b7 ∈ MOD210_COP := by
        have hrm : p7 - b7 = p7 % 210 := by omega
        rw [hrm]; exact mod210_cop_of_prime hp7 hp7_gt7
      have := List.all_eq_true.mp h.1 (p7 - b7) hr
      have hadd : b7 + (p7 - b7) = p7 := by omega
      rwa [hadd] at this
    · exact checkB7Loop_sound fuel (by omega) h.2 hp7 hp7_gt7 hlo hub (by omega) hlim

lemma checkW6_sound {p6 w6 s6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp7_gt : 23 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdef6 : s6 < 2 * w6) (hdef7 : s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7))
    (hlim : w6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hkill7 : hasKillBase (powSum p7 e7) = false)
    (hchk : checkW6 p6 w6 s6 = true) :
    checkW7 p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true := by
  set d6 := 2 * w6 - s6
  simp only [checkW6] at hchk
  rw [ble_false hdef6] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hd6_pos : 0 < d6 := by omega
  have hlo7_div : s6 / d6 + 1 ≤ p7 :=
    div_add_one_le_of_lt hd6_pos (deficient_lower_p hp7.pos he7 hdef6 hdef7)
  set lo7 := if Nat.ble (p6 + 2) (s6 / d6 + 1) then s6 / d6 + 1 else p6 + 2
  have hlo7 : lo7 ≤ p7 := by dsimp only [lo7]; split_ifs <;> omega
  have hab2 : 2 * w6 * (p7 - 1) * (p7 + 1) < s6 * p7 * (p7 + 2) := by
    have h0 := ab_tail2 hp7.one_lt hp8.one_lt hp7.one_lt (by omega : 1 < p7 + 2) le_rfl hp78 hab
    have ha : (p7 + 2) - 1 = p7 + 1 := by omega
    simpa [ha] using h0
  have hub7 : p7 ≤ (2 * s6) / d6 + 1 :=
    le_div_add_one_of_mul_lt hd6_pos (d_bound_tail2 hdef6 (by omega) hab2)
  have hb7_le : (lo7 / 210) * 210 ≤ p7 := by have := Nat.div_mul_le_self lo7 210; omega
  have hlim7e : w6 * p7 ^ e7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (w6 * p7 ^ e7)
      (le_trans hp78 (Nat.le_self_pow (n := e8) (by omega) p8))) hlim
  have hlim7 : w6 * p7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2)
      (Nat.mul_le_mul_left w6 (Nat.le_self_pow (n := e7) (by omega) p7))) hlim7e
  have hmod0 : ((lo7 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp7_chk := checkB7Loop_sound 55 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) || hasSmallFactor p7) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7, hasSmallFactor_false_of_prime hp7 hp7_gt]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  rw [ble_false hab2] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow w6 s6 p7 9 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 9 hp7.pos hstart e7 he7 hlim7e hdef7 hkill7

lemma checkP6Pow_sound : ∀ (fuel : ℕ) {w5 s5 p6 k : ℕ},
    1 ≤ p6 → checkP6Pow w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT →
    s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) →
    hasKillBase (powSum p6 e6) = false →
    checkW6 p6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP6Pow] at h
  | fuel + 1, w5, s5, p6, k, hp6, h, e6, hke, hlim, hdef, hkill => by
    simp only [checkP6Pow] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) * (p6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
        (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq
      have h1 := h.1
      rw [hkill] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · have hnext : checkP6Pow w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6Pow_sound fuel hp6 hnext e6 (by omega) hlim hdef hkill

lemma checkB6Loop_sound : ∀ (fuel : ℕ) {w5 s5 lo6 ub6 b6 : ℕ},
    b6 % 210 = 0 → checkB6Loop w5 s5 lo6 ub6 fuel b6 = true →
    ∀ {p6 : ℕ}, p6.Prime → 7 < p6 → lo6 ≤ p6 → p6 ≤ ub6 → b6 ≤ p6 →
    w5 * p6 * (p6 + 2) * (p6 + 4) < LIMIT → checkP6 w5 s5 lo6 ub6 p6 = true
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB6Loop] at h
  | fuel + 1, w5, s5, lo6, ub6, b6, hmod, h, p6, hp6, hp6_gt7, hlo, hub, hb6, hlim => by
    simp only [checkB6Loop] at h
    have h1 : b6 ≤ ub6 := le_trans hb6 hub
    have h2 : w5 * b6 * (b6 + 2) * (b6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w5 hb6) (by omega)) (by omega)) hlim
    rw [blt_false h1, ble_false h2] at h
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p6 < b6 + 210
    · have hr : p6 - b6 ∈ MOD210_COP := by
        have hrm : p6 - b6 = p6 % 210 := by omega
        rw [hrm]; exact mod210_cop_of_prime hp6 hp6_gt7
      have := List.all_eq_true.mp h.1 (p6 - b6) hr
      have hadd : b6 + (p6 - b6) = p6 := by omega
      rwa [hadd] at this
    · exact checkB6Loop_sound fuel (by omega) h.2 hp6 hp6_gt7 hlo hub (by omega) hlim

lemma checkW5_sound {w5 s5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_gt : 23 < p6) (hp6_lo : 29 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hdef5 : s5 < 2 * w5)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hkill6 : hasKillBase (powSum p6 e6) = false)
    (hkill7 : hasKillBase (powSum p7 e7) = false)
    (hchk : checkW5 w5 s5 = true) :
    checkW7 p7 (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  set d5 := 2 * w5 - s5
  simp only [checkW5] at hchk
  rw [ble_false hdef5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hd5_pos : 0 < d5 := by omega
  have hlo6_div : s5 / d5 + 1 ≤ p6 :=
    div_add_one_le_of_lt hd5_pos (deficient_lower_p hp6.pos he6 hdef5 hdef6)
  set lo6 := if Nat.ble 29 (s5 / d5 + 1) then s5 / d5 + 1 else 29
  have hlo6 : lo6 ≤ p6 := by dsimp only [lo6]; split_ifs <;> omega
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2) (by omega : 1 < p6 + 4)
      le_rfl hp67 (by omega : p6 + 4 ≤ p8) hab
    have ha1 : (p6 + 2) - 1 = p6 + 1 := by omega
    have ha2 : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha1, ha2] using h0
  have hub6 : p6 ≤ (3 * s5) / d5 + 1 :=
    le_div_add_one_of_mul_lt hd5_pos (d_bound_tail3 hdef5 (by omega) hab3)
  have hb6_le : (lo6 / 210) * 210 ≤ p6 := by have := Nat.div_mul_le_self lo6 210; omega
  have hlim6e : w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left (w5 * p6 ^ e6)
      (le_trans hp67 (Nat.le_self_pow (n := e7) (by omega) p7)))
      (le_trans (by omega : p6 + 4 ≤ p8) (Nat.le_self_pow (n := e8) (by omega) p8))) hlim
  have hlim6 : w5 * p6 * (p6 + 2) * (p6 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
      (Nat.mul_le_mul_left w5 (Nat.le_self_pow (n := e6) (by omega) p6)))) hlim6e
  have hmod0 : ((lo6 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp6_chk := checkB6Loop_sound 4 hmod0 hchk hp6 (by omega) hlo6 hub6 hb6_le hlim6
  simp only [checkP6] at hp6_chk
  have hf : (Nat.blt p6 lo6 || Nat.blt ((3 * s5) / d5 + 1) p6 ||
      Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) || hasSmallFactor p6) = false := by
    simp [blt_false hlo6, blt_false hub6, ble_false hlim6, hasSmallFactor_false_of_prime hp6 hp6_gt]
  rw [hf] at hp6_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp6_chk
  rw [ble_false hab3] at hp6_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp6_chk
  have hstart : checkP6Pow w5 s5 p6 9 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hp6_chk
  have hw6_chk := checkP6Pow_sound 9 hp6.pos hstart e6 he6 hlim6e hdef6 hkill6
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 hdef6 hdef7 hlim hab hkill7 hw6_chk

lemma checkE5Loop_sound : ∀ (fuel : ℕ) {w4 s4 k : ℕ},
    checkE5Loop w4 s4 fuel (23 ^ k) (powSum 23 k) = true →
    ∀ e5, k ≤ e5 →
    w4 * 23 ^ e5 * 29 * 31 * 33 < LIMIT →
    hasKillBase (powSum 23 e5) = false →
    checkW5 (w4 * 23 ^ e5) (s4 * powSum 23 e5) = true
  | 0, _, _, _, h, _, _, _, _ => by simp [checkE5Loop] at h
  | fuel + 1, w4, s4, k, h, e5, hke, hlim, hk5 => by
    simp only [checkE5Loop] at h
    have hlim_k : w4 * 23 ^ k * 29 * 31 * 33 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right 33 (Nat.mul_le_mul_right 31
        (Nat.mul_le_mul_right 29 (Nat.mul_le_mul_left w4 (Nat.pow_le_pow_right (by decide) hke))))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e5 = k
    · subst heq; have h1 := h.1; rw [hk5] at h1; simpa using h1
    · have hnext : checkE5Loop w4 s4 fuel (23 ^ (k + 1)) (powSum 23 (k + 1)) = true := by rw [pow_succ, powSum]; exact h.2
      exact checkE5Loop_sound fuel hnext e5 (by omega) hlim hk5

lemma checkE4Loop_sound : ∀ (fuel : ℕ) {w3 s3 k : ℕ},
    checkE4Loop w3 s3 fuel (19 ^ k) (powSum 19 k) = true →
    ∀ e4 e5, k ≤ e4 → 1 ≤ e5 →
    w3 * 19 ^ e4 * 23 ^ e5 * 29 * 31 * 33 < LIMIT →
    hasKillBase (powSum 19 e4) = false → hasKillBase (powSum 23 e5) = false →
    checkW5 (w3 * 19 ^ e4 * 23 ^ e5) (s3 * powSum 19 e4 * powSum 23 e5) = true
  | 0, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkE4Loop] at h
  | fuel + 1, w3, s3, k, h, e4, e5, hke, he5, hlim, hk4, hk5 => by
    simp only [checkE4Loop] at h
    have hlim_k : w3 * 19 ^ k * 23 * 29 * 31 * 33 < LIMIT := by
      have h4 : 19 ^ k ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide) hke
      have h5 : 23 ≤ 23 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 23
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 33 (Nat.mul_le_mul_right 31
        (Nat.mul_le_mul_right 29 (Nat.mul_le_mul (Nat.mul_le_mul_left w3 h4) h5)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e4 = k
    · subst heq; have h1 := h.1; rw [hk4] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hstart : checkE5Loop (w3 * 19 ^ e4) (s3 * powSum 19 e4) 10 (23 ^ 1) (powSum 23 1) = true := by simpa [pow_one, powSum] using h1
      exact checkE5Loop_sound 10 hstart e5 he5 hlim hk5
    · have hnext : checkE4Loop w3 s3 fuel (19 ^ (k + 1)) (powSum 19 (k + 1)) = true := by rw [pow_succ, powSum]; exact h.2
      exact checkE4Loop_sound fuel hnext e4 e5 (by omega) he5 hlim hk4 hk5

/- ### Kernel certificates for `35_9_7_17sq_19_23` -/

theorem ok_e2_1 : checkE4Loop 18207 31928 10 19 20 = true := by decide +kernel
theorem ok_e2_3 : checkE4Loop 892143 1596400 10 19 20 = true := by decide +kernel
theorem ok_e2_4 : checkE4Loop 6245001 11178791 10 19 20 = true := by decide +kernel
theorem ok_e2_6 : checkE4Loop 306005049 547792687 10 19 20 = true := by decide +kernel
theorem ok_e2_7 : checkE4Loop 2142035343 3834552800 10 19 20 = true := by decide +kernel
theorem ok_e2_9 : checkE4Loop 104959731807 187893119128 10 19 20 = true := by decide +kernel
theorem ok_e2_10 : checkE4Loop 734718122649 1315251837887 10 19 20 = true := by decide +kernel
theorem ok_e2_12 : checkE4Loop 36001188009801 64447340088391 10 19 20 = true := by decide +kernel

lemma split_e2 {e2 : ℕ} (hlo : 1 ≤ e2) (hhi : ¬ 13 ≤ e2) (h2 : e2 ≠ 2) (h5 : e2 ≠ 5) (h8 : e2 ≠ 8) (h11 : e2 ≠ 11) :
    e2 = 1 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 9 ∨ e2 = 10 ∨ e2 = 12 := by
  have hlt : e2 < 13 := Nat.lt_of_not_le hhi
  interval_cases e2 <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h8 | exact absurd rfl h11 | decide


lemma check_all_tuples {n w7 s7 e2 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he2 : 1 ≤ e2) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he2_big : ¬ 13 ≤ e2)
    (hp6_lo : 29 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = powSum 3 2 * powSum 7 e2 * powSum 17 2 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef5 : powSum 3 2 * powSum 7 e2 * powSum 17 2 * powSum 19 e4 * powSum 23 e5 <
      2 * (3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5))
    (hdef6 : powSum 3 2 * powSum 7 e2 * powSum 17 2 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 <
      2 * (3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot17_s7 : ¬ 17 ∣ s7) (hnot19_s7 : ¬ 19 ∣ s7) (hnot23_s7 : ¬ 23 ∣ s7) :
    checkW7 p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have hlim2 : 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * 29 * 31 * 33 < LIMIT := by
    have h6 : 29 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 31 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 33 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8) (hn_eq ▸ hsize)
  have hkill4 : hasKillBase (powSum 19 e4) = false :=
    hasKillBase_false
      (fun h0 => hnot17_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
      (fun h0 => hnot23_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _) _))
  have hkill5 : hasKillBase (powSum 23 e5) = false :=
    hasKillBase_false
      (fun h0 => hnot17_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
      (fun h0 => hnot23_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _) _))
  have hkill6 : hasKillBase (powSum p6 e6) = false :=
    hasKillBase_false
      (fun h0 => hnot17_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
      (fun h0 => hnot23_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0) _) _))
  have hkill7 : hasKillBase (powSum p7 e7) = false :=
    hasKillBase_false
      (fun h0 => hnot17_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot19_s7 (dvd_mul_of_dvd_right (h0) _))
      (fun h0 => hnot23_s7 (dvd_mul_of_dvd_right (h0) _))
  have he2_ne2 : e2 ≠ 2 := by
    rintro rfl; have hq : 19 ∣ powSum 7 2 := ⟨3, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne5 : e2 ≠ 5 := by
    rintro rfl; have hq : 19 ∣ powSum 7 5 := ⟨1032, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne8 : e2 ≠ 8 := by
    rintro rfl; have hq : 19 ∣ powSum 7 8 := ⟨353979, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_ne11 : e2 ≠ 11 := by
    rintro rfl; have hq : 19 ∣ powSum 7 11 := ⟨121414800, by decide⟩
    exact hnot19_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq) _) _) _) _) _) _)
  have he2_or : e2 = 1 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6 ∨ e2 = 7 ∨ e2 = 9 ∨ e2 = 10 ∨ e2 = 12 := split_e2 he2 he2_big he2_ne2 he2_ne5 he2_ne8 he2_ne11
  rcases he2_or with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw3 : 3 ^ 2 * 7 ^ 1 * 17 ^ 2 = 18207 := by norm_num
    have hs3 : powSum 3 2 * powSum 7 1 * powSum 17 2 = 31928 := by decide
    have hok : checkE4Loop (3 ^ 2 * 7 ^ 1 * 17 ^ 2) (powSum 3 2 * powSum 7 1 * powSum 17 2) 10 (19 ^ 1) (powSum 19 1) = true := by
      rw [hw3, hs3]; simpa [pow_one, powSum] using ok_e2_1
    have hw5_chk := checkE4Loop_sound 10 hok e4 e5 he4 he5 hlim2 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw3 : 3 ^ 2 * 7 ^ 3 * 17 ^ 2 = 892143 := by norm_num
    have hs3 : powSum 3 2 * powSum 7 3 * powSum 17 2 = 1596400 := by decide
    have hok : checkE4Loop (3 ^ 2 * 7 ^ 3 * 17 ^ 2) (powSum 3 2 * powSum 7 3 * powSum 17 2) 10 (19 ^ 1) (powSum 19 1) = true := by
      rw [hw3, hs3]; simpa [pow_one, powSum] using ok_e2_3
    have hw5_chk := checkE4Loop_sound 10 hok e4 e5 he4 he5 hlim2 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw3 : 3 ^ 2 * 7 ^ 4 * 17 ^ 2 = 6245001 := by norm_num
    have hs3 : powSum 3 2 * powSum 7 4 * powSum 17 2 = 11178791 := by decide
    have hok : checkE4Loop (3 ^ 2 * 7 ^ 4 * 17 ^ 2) (powSum 3 2 * powSum 7 4 * powSum 17 2) 10 (19 ^ 1) (powSum 19 1) = true := by
      rw [hw3, hs3]; simpa [pow_one, powSum] using ok_e2_4
    have hw5_chk := checkE4Loop_sound 10 hok e4 e5 he4 he5 hlim2 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw3 : 3 ^ 2 * 7 ^ 6 * 17 ^ 2 = 306005049 := by norm_num
    have hs3 : powSum 3 2 * powSum 7 6 * powSum 17 2 = 547792687 := by decide
    have hok : checkE4Loop (3 ^ 2 * 7 ^ 6 * 17 ^ 2) (powSum 3 2 * powSum 7 6 * powSum 17 2) 10 (19 ^ 1) (powSum 19 1) = true := by
      rw [hw3, hs3]; simpa [pow_one, powSum] using ok_e2_6
    have hw5_chk := checkE4Loop_sound 10 hok e4 e5 he4 he5 hlim2 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw3 : 3 ^ 2 * 7 ^ 7 * 17 ^ 2 = 2142035343 := by norm_num
    have hs3 : powSum 3 2 * powSum 7 7 * powSum 17 2 = 3834552800 := by decide
    have hok : checkE4Loop (3 ^ 2 * 7 ^ 7 * 17 ^ 2) (powSum 3 2 * powSum 7 7 * powSum 17 2) 10 (19 ^ 1) (powSum 19 1) = true := by
      rw [hw3, hs3]; simpa [pow_one, powSum] using ok_e2_7
    have hw5_chk := checkE4Loop_sound 10 hok e4 e5 he4 he5 hlim2 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw3 : 3 ^ 2 * 7 ^ 9 * 17 ^ 2 = 104959731807 := by norm_num
    have hs3 : powSum 3 2 * powSum 7 9 * powSum 17 2 = 187893119128 := by decide
    have hok : checkE4Loop (3 ^ 2 * 7 ^ 9 * 17 ^ 2) (powSum 3 2 * powSum 7 9 * powSum 17 2) 10 (19 ^ 1) (powSum 19 1) = true := by
      rw [hw3, hs3]; simpa [pow_one, powSum] using ok_e2_9
    have hw5_chk := checkE4Loop_sound 10 hok e4 e5 he4 he5 hlim2 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw3 : 3 ^ 2 * 7 ^ 10 * 17 ^ 2 = 734718122649 := by norm_num
    have hs3 : powSum 3 2 * powSum 7 10 * powSum 17 2 = 1315251837887 := by decide
    have hok : checkE4Loop (3 ^ 2 * 7 ^ 10 * 17 ^ 2) (powSum 3 2 * powSum 7 10 * powSum 17 2) 10 (19 ^ 1) (powSum 19 1) = true := by
      rw [hw3, hs3]; simpa [pow_one, powSum] using ok_e2_10
    have hw5_chk := checkE4Loop_sound 10 hok e4 e5 he4 he5 hlim2 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk
  · have hw3 : 3 ^ 2 * 7 ^ 12 * 17 ^ 2 = 36001188009801 := by norm_num
    have hs3 : powSum 3 2 * powSum 7 12 * powSum 17 2 = 64447340088391 := by decide
    have hok : checkE4Loop (3 ^ 2 * 7 ^ 12 * 17 ^ 2) (powSum 3 2 * powSum 7 12 * powSum 17 2) 10 (19 ^ 1) (powSum 19 1) = true := by
      rw [hw3, hs3]; simpa [pow_one, powSum] using ok_e2_12
    have hw5_chk := checkE4Loop_sound 10 hok e4 e5 he4 he5 hlim2 hkill4 hkill5
    exact checkW5_sound hp6 hp7 hp8 (by omega) hp6_lo hp67 hp78 he6 he7 he8 hdef5 hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hkill6 hkill7 hw5_chk

/- ## Section 5: `p8` bound and `CovBad` lifting to `w7` -/

lemma d7_mul_p8_lt {w7 s7 p8 e8 : ℕ} (hp8 : 1 < p8) (hdef : s7 < 2 * w7)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8) :
    (2 * w7 - s7) * p8 < 2 * w7 := by
  have h1 : 2 * w7 * (p8 - 1) < s7 * p8 := ab_tail1 hp8 hp8 le_rfl hab
  have h6 : 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * p8 := by
    have : (p8 - 1) + 1 = p8 := by omega
    calc 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * ((p8 - 1) + 1) := by ring
      _ = 2 * w7 * p8 := by rw [this]
  have h7 : (2 * w7 - s7) * p8 + s7 * p8 = 2 * w7 * p8 := by
    have : (2 * w7 - s7) + s7 = 2 * w7 := by omega
    calc (2 * w7 - s7) * p8 + s7 * p8 = ((2 * w7 - s7) + s7) * p8 := by ring
      _ = 2 * w7 * p8 := by rw [this]
  omega

lemma lt_div_of_mul_req {w d p : ℕ} (hd : 10 ≤ d) (hlt : d * p < 2 * w) : 5 * p < w := by
  have h1 : 10 * p ≤ d * p := Nat.mul_le_mul_right p hd; omega

lemma not_dvd_of_lt_bound {q w s : ℕ} (hq : 10 ≤ q) (hdef : s < 2 * w) (hlt : ¬ 10 ≤ 2 * w - s)
    (hqw : q ∣ w) : ¬ q ∣ s := by
  intro hqs
  have hqd : q ∣ 2 * w - s := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
  have hle : q ≤ 2 * w - s := Nat.le_of_dvd (by omega) hqd
  omega

lemma not_dvd_of_E_le15 {q n sn : ℕ} (hq : 17 ≤ q) (hqn : q ∣ n)
    (hE : sn - 2 * n = 2 ∨ sn - 2 * n = 5 ∨ sn - 2 * n = 6 ∨ sn - 2 * n = 14 ∨ sn - 2 * n = 15) : ¬ q ∣ sn := by
  intro hqs
  have hqE : q ∣ sn - 2 * n := Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
  have hpos : 0 < sn - 2 * n := by rcases hE with h | h | h | h | h <;> omega
  have hle : q ≤ sn - 2 * n := Nat.le_of_dvd hpos hqE
  rcases hE with h | h | h | h | h <;> omega

lemma coprime_base_gt19 {q : ℕ} (e2 e4 : ℕ) (hq : q.Prime) (hq19 : 19 < q) :
    Nat.Coprime (3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_pow_prime_of_lt (by decide) hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq19)

lemma coprime_w5_gt23 {q : ℕ} (e2 e4 e5 : ℕ) (hq : q.Prime) (hq23 : 23 < q) :
    Nat.Coprime (3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5) q :=
  Nat.Coprime.mul_left (coprime_base_gt19 e2 e4 hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq hq23)

lemma covBad_of_w7 {n e2 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (he2 : 1 ≤ e2) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (_hp8 : p8.Prime)
    (hp6_lo : 29 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BADBASE (3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7) U7 ∧
      84 * (3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  have hcov4 := covBad_lift_base e2 e4 he2 he4
  set w4 := 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4
  set U4 := 7 ^ (e2 - 1) * 19 ^ (e4 - 1) * 292611
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2))
    (by decide)) (pow_pos (by decide) e4)
  have hU4_ge : 292611 ≤ U4 :=
    Nat.le_mul_of_pos_left 292611 (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
  have hrat4 : 84 * w4 ≤ 100 * U4 := by
    have hbase : 84 * 345933 ≤ 100 * 292611 := by norm_num
    have h1 := Nat.mul_le_mul_left (7 ^ (e2 - 1) * 19 ^ (e4 - 1)) hbase
    have hm : 7 ^ (e2 - 1) * 19 ^ (e4 - 1) * 345933 = w4 := by
      have h7p : 7 ^ 1 * 7 ^ (e2 - 1) = 7 ^ e2 := by rw [← pow_add, Nat.add_sub_cancel' he2]
      have h19p : 19 ^ 1 * 19 ^ (e4 - 1) = 19 ^ e4 := by rw [← pow_add, Nat.add_sub_cancel' he4]
      calc 7 ^ (e2 - 1) * 19 ^ (e4 - 1) * 345933
          = 3 ^ 2 * (7 ^ 1 * 7 ^ (e2 - 1)) * 17 ^ 2 * (19 ^ 1 * 19 ^ (e4 - 1)) := by ring
        _ = w4 := by dsimp only [w4]; rw [h7p, h19p]
    linarith only [h1,
      show 7 ^ (e2 - 1) * 19 ^ (e4 - 1) * (84 * 345933) = 84 * w4 by rw [← hm]; ring,
      show 7 ^ (e2 - 1) * 19 ^ (e4 - 1) * (100 * 292611) = 100 * U4 by dsimp only [U4]; ring]
  have hcov5 := covBad_lift_new_prime_pow (by decide : Nat.Prime 23) hw4_pos
    (coprime_base_gt19 e2 e4 (by decide) (by decide)) hcov4 bad_le bad_run
    (by linarith only [hU4_ge] : (2 + 1) * 23 + 15 ≤ U4) e5
  set w5 := w4 * 23 ^ e5
  set U5 := 23 ^ e5 * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) e5)
  have hU5_ge : 6730053 ≤ U5 := by
    have h2 : 6730053 = 23 * 292611 := by norm_num
    rw [h2]; exact Nat.mul_le_mul (Nat.le_self_pow (Nat.ne_of_gt he5) 23) hU4_ge
  have hrat5 : 84 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (23 ^ e5) hrat4
    linarith only [h1, show 23 ^ e5 * (84 * w4) = 84 * w5 by dsimp [w5]; ring,
      show 23 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have hw5_ge : 7956459 ≤ w5 := by
    have h1 : 3 ^ 2 * 7 * 17 ^ 2 * 19 * 23 ≤ w5 := by
      dsimp only [w5, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        le_rfl
        (Nat.le_self_pow (Nat.ne_of_gt he2) 7))
        le_rfl)
        (Nat.le_self_pow (Nat.ne_of_gt he4) 19))
        (Nat.le_self_pow (Nat.ne_of_gt he5) 23)
    have h2 : 7956459 = 3 ^ 2 * 7 * 17 ^ 2 * 19 * 23 := by norm_num
    rw [h2]; exact h1
  have hp6_lt : p6 < 50093 := by
    by_contra hge
    have hge' : 50093 ≤ p6 := not_lt.mp hge
    have h1 : 50093 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 50093 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 50093 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 7956459 * 50093 * 50093 * 50093 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hstep6 : (2 + 1) * p6 + 15 ≤ U5 := by linarith only [hp6_lt, hU5_ge]
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos (coprime_w5_gt23 e2 e4 e5 hp6 (by linarith only [hp6_lo]))
    hcov5 bad_le bad_run hstep6 e6
  set w6 := w5 * p6 ^ e6
  set U6 := p6 ^ e6 * U5
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw6_ge : 230737311 ≤ w6 := by
    have h2 : 230737311 = 7956459 * 29 := by norm_num
    rw [h2]; exact Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
  have hrat6 : 84 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (84 * w5) = 84 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hp7_lt : p7 < 2081810 := by
    by_contra hge
    have hge' : 2081810 ≤ p7 := not_lt.mp hge
    have h1 : 2081810 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 2081810 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 230737311 * 2081810 * 2081810 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hstep7 : (2 + 1) * p7 + 15 ≤ U6 := by linarith only [hp7_lt, hw6_ge, hrat6]
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt23 e2 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le bad_run hstep7 e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 84 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (84 * w6) = 84 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  exact ⟨U7, hcov7, hrat7⟩

/- ## Section 6: Main assembly for `35_9_7_17sq_19_23` -/

lemma main_factored {n e2 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he2 : 1 ≤ e2) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 29 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he2_big : 13 ≤ e2
  · exfalso
    have h2 : 7 ^ 13 ≤ 7 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 7) he2_big
    have h4 : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5 : 23 ≤ 23 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 23
    have h6 : 29 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 31 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 33 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 2 * 7 ^ 13 * 17 ^ 2 * 19 * 23 * 29 * 31 * 33 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul le_rfl h2) le_rfl) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4 * 23 ^ e5
  set s5 := powSum 3 2 * powSum 7 e2 * powSum 17 2 * powSum 19 e4 * powSum 23 e5
  set w6 := w5 * p6 ^ e6
  set s6 := s5 * powSum p6 e6
  set w7 := w6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
    (pow_pos (by decide) e2)) (by decide)) (pow_pos (by decide) e4)) (pow_pos (by decide) e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt23 e2 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt23 e2 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (coprime_w5_gt23 e2 e4 e5 hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime (3 ^ 2) (7 ^ e2) := (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)).pow_right e2
    have hc2 : Nat.Coprime (3 ^ 2 * 7 ^ e2) (17 ^ 2) :=
      (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right 2
    have hc3 : Nat.Coprime (3 ^ 2 * 7 ^ e2 * 17 ^ 2) (19 ^ e4) :=
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide)))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e4
    have hc4 : Nat.Coprime (3 ^ 2 * 7 ^ e2 * 17 ^ 2 * 19 ^ e4) (23 ^ e5) :=
      (coprime_base_gt19 e2 e4 (by decide) (by decide)).pow_right e5
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    rw [← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma (by decide : Nat.Prime 7),
      ← powSum_eq_sigma (by decide : Nat.Prime 17), ← powSum_eq_sigma (by decide : Nat.Prime 19),
      ← powSum_eq_sigma (by decide : Nat.Prime 23)]
  have hsig6 : sigma 1 w6 = s6 := by dsimp only [w6, s6]; rw [sigma_mul_coprime hcop56, hsig5, powSum_eq_sigma hp6]
  have hsig7 : sigma 1 w7 = s7 := by dsimp only [w7, s7]; rw [sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
  have hsig_n : sigma 1 n = s7 * powSum p8 e8 := by rw [hn_eq, sigma_mul_coprime hcop78, hsig7, powSum_eq_sigma hp8]
  have hdef_of_fac : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha hb heq
    apply deficient_sigma_lt (hprim a (Nat.mem_properDivisors.mpr ⟨⟨b, heq⟩, ?_⟩))
    rw [heq]; exact lt_mul_of_one_lt_right ha hb
  have hgt1_pow : ∀ {p e : ℕ}, 1 < p → 1 ≤ e → 1 < p ^ e := fun {p _e} hp he =>
    lt_of_lt_of_le hp (Nat.le_self_pow (Nat.ne_of_gt he) p)
  have hgt1_mul : ∀ {a b : ℕ}, 1 < a → 1 < b → 1 < a * b := fun ha hb =>
    lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (lt_trans zero_lt_one hb))
  have hdef5 : s5 < 2 * w5 := by
    rw [← hsig5]
    exact hdef_of_fac hw5_pos (hgt1_mul (hgt1_mul (hgt1_pow hp6.one_lt he6) (hgt1_pow hp7.one_lt he7)) (hgt1_pow hp8.one_lt he8))
      (by rw [hn_eq]; dsimp only [w5]; ring)
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]
    exact hdef_of_fac hw6_pos (hgt1_mul (hgt1_pow hp7.one_lt he7) (hgt1_pow hp8.one_lt he8))
      (by rw [hn_eq]; dsimp only [w6, w5]; ring)
  have hdef7 : s7 < 2 * w7 := by
    rw [← hsig7]
    exact hdef_of_fac hw7_pos (hgt1_pow hp8.one_lt he8) hn_eq
  have hdef_prev8 : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j) := by
    intro j hjlt
    by_cases hj0 : j = 0
    · subst hj0; simpa [powSum] using hdef7
    · have hcopj : Nat.Coprime w7 (p8 ^ j) := hcop78p.pow_right j
      have hsigj : sigma 1 (w7 * p8 ^ j) = s7 * powSum p8 j := by
        rw [sigma_mul_coprime hcopj, hsig7, powSum_eq_sigma hp8]
      rw [← hsigj]
      have hpow_eq : n = (w7 * p8 ^ j) * p8 ^ (e8 - j) := by
        rw [mul_assoc w7, ← pow_add, Nat.add_sub_cancel' (le_of_lt hjlt)]
        exact hn_eq
      exact hdef_of_fac (Nat.mul_pos hw7_pos (pow_pos hp8.pos j)) (hgt1_pow hp8.one_lt (Nat.sub_pos_of_lt hjlt)) hpow_eq
  have hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; linarith only [h]
    rwa [hsig_n, hn_eq] at h2n
  have h17_w7 : 17 ∣ w7 := by
    have hd : 17 ∣ 17 ^ 2 := dvd_pow_self 17 (by decide)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h19_w7 : 19 ∣ w7 := by
    have hd : 19 ∣ 19 ^ e4 := dvd_pow_self 19 (Nat.ne_of_gt he4)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have h23_w7 : 23 ∣ w7 := by
    have hd : 23 ∣ 23 ^ e5 := dvd_pow_self 23 (Nat.ne_of_gt he5)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hd7_ge : 10 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he4 he5 he2_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (not_dvd_of_lt_bound (by decide) hdef7 hlt h17_w7)
      (not_dvd_of_lt_bound (by decide) hdef7 hlt h19_w7)
      (not_dvd_of_lt_bound (by decide) hdef7 hlt h23_w7)
    exact hlt (checkW7_d7_ge hdef7 hchk)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7 hsize he2 he4 he5 hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 5 * p8 < w7 := lt_div_of_mul_req hd7_ge (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 7152856641 ≤ w7 := by
    have h1 : 3 ^ 2 * 7 * 17 ^ 2 * 19 * 23 * 29 * 31 ≤ w7 := by
      dsimp only [w7, w6, w5]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        le_rfl
        (Nat.le_self_pow (Nat.ne_of_gt he2) 7))
        le_rfl)
        (Nat.le_self_pow (Nat.ne_of_gt he4) 19))
        (Nat.le_self_pow (Nat.ne_of_gt he5) 23))
        (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)))
        (le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7))
    have h2 : 7152856641 = 3 ^ 2 * 7 * 17 ^ 2 * 19 * 23 * 29 * 31 := by norm_num
    rw [h2]; exact h1
  have hrat7' : 84 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (2 + 1) * p8 + 15 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le bad_run hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 84 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (84 * w7) = 84 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp6_lo, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BADBASE := by
    intro hmem
    have hE_eq : E = s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have hE_cases : E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 14 ∨ E = 15 := by
      simp only [BADBASE, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact hmem
    have hE_sn : s7 * powSum p8 e8 - 2 * n = 2 ∨ s7 * powSum p8 e8 - 2 * n = 5 ∨
        s7 * powSum p8 e8 - 2 * n = 6 ∨ s7 * powSum p8 e8 - 2 * n = 14 ∨ s7 * powSum p8 e8 - 2 * n = 15 := by
      have h1 : E = s7 * powSum p8 e8 - 2 * n := by dsimp only [E]; rw [hsig_n]
      rwa [← h1]
    have hnot17_sn : ¬ 17 ∣ s7 * powSum p8 e8 := not_dvd_of_E_le15 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h17_w7 _) hE_sn
    have hnot19_sn : ¬ 19 ∣ s7 * powSum p8 e8 := not_dvd_of_E_le15 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h19_w7 _) hE_sn
    have hnot23_sn : ¬ 23 ∣ s7 * powSum p8 e8 := not_dvd_of_E_le15 (by decide) (by rw [hn_eq]; exact dvd_mul_of_dvd_left h23_w7 _) hE_sn
    have hchk := check_all_tuples hsize hp6 hp7 hp8 he2 he4 he5 he2_big
      hp6_lo hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef5 hdef6 hdef7 hab_raw
      (fun h => hnot17_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot19_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot23_sn (dvd_mul_of_dvd_left h _))
    have hs7_hi : 15 < s7 := by
      have h17_ge : 307 = powSum 17 2 := by decide
      have hpos : 1 ≤ powSum 3 2 * powSum 7 e2 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (powSum_pos 3 2) (powSum_pos 7 e2)) (powSum_pos 19 e4))
          (powSum_pos 23 e5)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = powSum 17 2 * (powSum 3 2 * powSum 7 e2 * powSum 19 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      nlinarith only [h17_ge, hpos, hmul]
    have hkill8 : hasKillBase (powSum p8 e8) = false :=
      hasKillBase_false
        (fun h0 => hnot17_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnot19_sn (dvd_mul_of_dvd_right h0 _))
        (fun h0 => hnot23_sn (dvd_mul_of_dvd_right h0 _))
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_hi hdef7
      (hn_eq ▸ hsize) hab_raw hdef_prev8 hkill8 hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨_, hx1p, _, hx1e⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨_, hx2p, hx2_le, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨_, hx3p, _, hx3e⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨_, hx4p, hx4_le, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨_, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  dsimp only at hx1p hx2p hx3p hx4p hx5p hx2_le hx4_le hx5_le
  have he1 : x1.2 = 2 := (hx1e rfl).symm
  have he3 : x3.2 = 2 := (hx3e rfl).symm
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, _, hp6, _, he6, hp67, _, hp7, _, he7, hp78, _, hp8, _, he8, _⟩
    have hn_eq : n = 3 ^ 2 * 7 ^ x2.2 * 17 ^ 2 * 19 ^ x4.2 * 23 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, he1, he3]
      ring
    exact hweird.2 (main_factored hsize hweird.1 hprim hx2_le hx4_le hx5_le hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_eq)
  · simp at hys_len

end OMA.OddWeirdBox_35_9_7_17sq_19_23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.OddWeirdBox_35_9_7_17sq_19_23.main
