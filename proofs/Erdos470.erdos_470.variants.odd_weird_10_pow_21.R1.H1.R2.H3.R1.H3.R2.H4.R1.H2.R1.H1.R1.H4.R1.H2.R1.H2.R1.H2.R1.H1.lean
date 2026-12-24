import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1`

Proves the connective implication:
`(closes [(3, 3, true), (7, 1, true), (11, 1, false), (19, 1, false), (61, 1, false)] 105 3 (10 ^ 21)) →`
`closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false), (61, 1, false)] 63 3 (10 ^ 21)`.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **`e3 = 3 ∧ 105 ≤ p6`:** Dispatched directly to the hypothesis `hH2`.
2. **`e3 = 3 ∧ 63 ≤ p6 ≤ 103`:** Tiny 1,196-leaf `CovBad BAD2079` kernel check across `28` triples (single `b6 = 0` block each).
3. **`7 ≤ e3`, `4 ≤ e3 ∧ 2 ≤ e11`, `e3 = 6 ∧ (2 ≤ e4 ∨ 2 ≤ e5)`:** Eliminated purely algebraically via `powSum_ratio_mono` since `w5` is already abundant (contradicting `hprim`).
4. **`e3 = 6 ∧ e11 = 1 ∧ e4 = 1 ∧ e5 = 1`:** Eliminated purely algebraically via `deficient_lower_p` forcing `23343 ≤ p6 ≤ 24869` and `356949 ≤ p7`, hence `n ≥ 10^21`.
5. **`e3 ∈ {4, 5} ∧ e11 = 1`:** `11 ∣ powSum 3 4 = 121` (resp. `7 ∣ powSum 3 5 = 364`) immediately forces `8 ≤ d7`, lifting `CovBad BAD2079` to `n` and contradicting `E ∈ BAD2079`.
-/

namespace OMA.OddWeirdBox2079H1_61_conn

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

/- ## Section 3: `CovBad` base `2079 = 3^3 * 7 * 11` and lifting across `11^e11` -/

def BAD2079 : List ℕ := [2, 5, 6, 26]

lemma ok_props_bad2079 : checkBadProps BAD2079 26 2 = true := by decide
lemma bad_le_2079 : ∀ b ∈ BAD2079, b ≤ 26 := (checkBadProps_sound ok_props_bad2079).1
lemma bad_run_2079 : ∀ a, 2 ≤ a → ∃ d ≤ 2, (a - d) ∉ BAD2079 := (checkBadProps_sound ok_props_bad2079).2

lemma ok_cov_2079 :
    checkCovBad BAD2079 26 2079 148 [1, 3, 7, 9, 11, 21, 27, 33, 63] [77, 99, 189, 231, 297, 693] = true := by
  decide +kernel

lemma ok_mod_2079_11 : checkModCover 2079 11 20 [1, 3, 7, 9] = true := by decide +kernel

lemma covBad_base_2079 : CovBad BAD2079 2079 1734 := by
  have h := covBad_of_check ok_cov_2079
  have hu : 148 + ([77, 99, 189, 231, 297, 693] : List ℕ).sum = 1734 := by decide
  rwa [hu] at h

lemma covBad_lift_2079_e11 (e11 : ℕ) (he11 : 1 ≤ e11) :
    CovBad BAD2079 (3 ^ 3 * 7 * 11 ^ e11) (11 ^ (e11 - 1) * 1734) := by
  have h := covBad_lift_same_prime_pow_of_chk (by decide : Nat.Prime 11) (by omega : 0 < 2079)
    covBad_base_2079 bad_le_2079 ok_mod_2079_11 (by omega : 11 * (26 + 1) + 20 ≤ 1734 + 1) (e11 - 1)
  have hm : 2079 * 11 ^ (e11 - 1) = 3 ^ 3 * 7 * 11 ^ e11 := by
    have hpow : 11 ^ 1 * 11 ^ (e11 - 1) = 11 ^ e11 := by rw [← pow_add, Nat.add_sub_cancel' he11]
    calc 2079 * 11 ^ (e11 - 1) = 3 ^ 3 * 7 * (11 ^ 1 * 11 ^ (e11 - 1)) := by ring
      _ = 3 ^ 3 * 7 * 11 ^ e11 := by rw [hpow]
  rwa [hm] at h

/- ## Section 4: Fast pure-`ℕ` kernel checker for `d7 ≥ 8` and `E ∉ {2, 6, 26}` (`has3`-tracked) -/

def checkE8Pow (has3 : Bool) (w7 s7 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe8, s8p =>
    if Nat.ble LIMIT (w7 * pe8) then true
    else if Nat.blt (2 * w7 * pe8) (s7 * s8p) then
      let E := s7 * s8p - 2 * w7 * pe8
      if has3 then
        Nat.beq (s8p % 3) 0 || !Nat.beq E 6
      else
        !Nat.beq E 2 && !Nat.beq E 6 && !Nat.beq E 26
    else
      checkE8Pow has3 w7 s7 q fuel (pe8 * q) (s8p * q + 1)

def checkE8One (w7 s7 p7 d7 E : ℕ) (needDiv3 : Bool) : Bool :=
  if Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0 then true
  else
    let q := (s7 - E) / d7
    Nat.ble q p7 || Nat.ble LIMIT (w7 * q) || Nat.beq (q % 2) 0 ||
      Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
      (if needDiv3 then !Nat.beq ((q + 1) % 3) 0 else Nat.beq ((q + 1) % 3) 0)

def checkW7 (has3 : Bool) (p7 w7 s7 : ℕ) : Bool :=
  if Nat.ble (2 * w7) s7 then true
  else
    let d7 := 2 * w7 - s7
    if Nat.ble d7 7 then false
    else
      let ok1 :=
        if has3 then
          checkE8One w7 s7 p7 d7 6 false
        else
          checkE8One w7 s7 p7 d7 2 false &&
          checkE8One w7 s7 p7 d7 6 true &&
          checkE8One w7 s7 p7 d7 26 false
      let ok2 :=
        if Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0 then true
        else
          let q := (2 * w7) / d7
          if Nat.ble q p7 || Nat.ble LIMIT (w7 * q * q) then true
          else checkE8Pow has3 w7 s7 q 5 (q * q) (q * q + q + 1)
      ok1 && ok2

def checkP7Pow (has3 : Bool) (w6 s6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7p =>
    if Nat.ble LIMIT (w6 * pe7 * (p7 + 2)) then true
    else
      let d3 := Nat.beq (s7p % 3) 0
      let okCur :=
        if has3 && d3 then true
        else
          let w7 := w6 * pe7
          let s7 := s6 * s7p
          if Nat.ble (2 * w7) s7 then true else checkW7 (has3 || d3) p7 w7 s7
      okCur && checkP7Pow has3 w6 s6 p7 fuel (pe7 * p7) (s7p * p7 + 1)

def checkP7 (has3 : Bool) (w6 s6 lo7 ub7 p7 : ℕ) : Bool :=
  if Nat.blt p7 lo7 || Nat.blt ub7 p7 || Nat.ble LIMIT (w6 * p7 * (p7 + 2)) ||
     Nat.beq (p7 % 11) 0 || Nat.beq (p7 % 13) 0 || Nat.beq (p7 % 17) 0 ||
     Nat.beq (p7 % 19) 0 || Nat.beq (p7 % 23) 0 || Nat.beq (p7 % 29) 0 || Nat.beq (p7 % 31) 0 then true
  else checkP7Pow has3 w6 s6 p7 6 p7 (p7 + 1)

def checkB7Loop (has3 : Bool) (w6 s6 lo7 ub7 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b7 =>
    if Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2)) then true
    else
      MOD210_COP.all (fun r7 => checkP7 has3 w6 s6 lo7 ub7 (b7 + r7)) &&
      checkB7Loop has3 w6 s6 lo7 ub7 fuel (b7 + 210)

def checkW6 (has3 : Bool) (w6 s6 p6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let a := p6 + 2
    let b := s6 / d6 + 1
    let lo7 := if Nat.ble a b then b else a
    let ub7 := (2 * s6) / d6 + 1
    let b7_0 := (lo7 / 210) * 210
    checkB7Loop has3 w6 s6 lo7 ub7 12 b7_0

def checkP6Pow (has3 : Bool) (w5 s5 p6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6p =>
    if Nat.ble LIMIT (w5 * pe6 * (p6 + 2) * (p6 + 4)) then true
    else
      let d3 := Nat.beq (s6p % 3) 0
      let okCur :=
        if has3 && d3 then true
        else
          let w6 := w5 * pe6
          let s6 := s5 * s6p
          if Nat.ble (2 * w6) s6 then true else checkW6 (has3 || d3) w6 s6 p6
      okCur && checkP6Pow has3 w5 s5 p6 fuel (pe6 * p6) (s6p * p6 + 1)

def checkP6 (has3 : Bool) (w5 s5 lo6 ub6 p6 : ℕ) : Bool :=
  if Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) ||
     Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 ||
     Nat.beq (p6 % 19) 0 || Nat.beq (p6 % 23) 0 || Nat.beq (p6 % 29) 0 || Nat.beq (p6 % 31) 0 then true
  else if Nat.ble (s5 * p6 * (p6 + 2) * (p6 + 4)) (2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3)) then true
  else checkP6Pow has3 w5 s5 p6 7 p6 (p6 + 1)

def checkBoxB6 (has3 : Bool) (w5 s5 lo6 ub6 b6 : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r6 => checkP6 has3 w5 s5 lo6 ub6 (b6 + r6))

/- ### Soundness lemmas for the `has3`-tracked checker -/

lemma prime_not_dvd_31 {p : ℕ} (hp : p.Prime) (h31 : 31 < p) :
    p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧ p % 17 ≠ 0 ∧ p % 19 ≠ 0 ∧ p % 23 ≠ 0 ∧ p % 29 ≠ 0 ∧ p % 31 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 19) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 23) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 29) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 31) hp).mp (Nat.dvd_of_mod_eq_zero h); omega

lemma beq_mod3_mul (a b : ℕ) :
    Nat.beq ((a * b) % 3) 0 = (Nat.beq (a % 3) 0 || Nat.beq (b % 3) 0) := by
  by_cases ha : a % 3 = 0 <;> by_cases hb : b % 3 = 0
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, ha, hb]
    simp [ha, hb, h]
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, ha]; simp
    simp [ha, h]
  · have h : (a * b) % 3 = 0 := by rw [Nat.mul_mod, hb]; simp
    simp [hb, h]
  · have h : (a * b) % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ a * b := Nat.dvd_of_mod_eq_zero h0
      rcases Nat.prime_three.dvd_mul.mp hd with h1 | h2
      · exact ha (Nat.mod_eq_zero_of_dvd h1)
      · exact hb (Nat.mod_eq_zero_of_dvd h2)
    simp [beq_false ha, beq_false hb, beq_false h]

lemma checkW7_d7_ge8 {has3 : Bool} {p7 w7 s7 : ℕ}
    (hdef7 : s7 < 2 * w7) (hchk : checkW7 has3 p7 w7 s7 = true) :
    8 ≤ 2 * w7 - s7 := by
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_contra hlt
  have hle : 2 * w7 - s7 ≤ 7 := by omega
  have hble : Nat.ble (2 * w7 - s7) 7 = true := Nat.ble_eq.mpr hle
  rw [hble] at hchk; exact Bool.false_ne_true hchk

lemma checkE8Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w7 s7 q k : ℕ},
    1 ≤ q → checkE8Pow has3 w7 s7 q fuel (q ^ k) (powSum q k) = true →
    ∀ e8, k ≤ e8 → w7 * q ^ e8 < LIMIT →
    2 * (w7 * q ^ e8) < s7 * powSum q e8 →
    (∀ j, j < e8 → s7 * powSum q j < 2 * (w7 * q ^ j)) →
    (has3 = true → powSum q e8 % 3 ≠ 0 ∧ s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 → False) ∧
    (has3 = false →
      (s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 2 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 6 ∨
       s7 * powSum q e8 - 2 * (w7 * q ^ e8) = 26) → False)
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkE8Pow] at h
  | fuel + 1, has3, w7, s7, q, k, hq1, h, e8, hke, hlim, hab, hdef_prev => by
    simp only [checkE8Pow] at h
    have hlim_k : w7 * q ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w7 (Nat.pow_le_pow_right hq1 hke)) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e8 = k
    · subst heq
      have hblt : Nat.blt (2 * w7 * q ^ e8) (s7 * powSum q e8) = true := by
        rw [Nat.blt_eq, mul_assoc]; exact hab
      rw [hblt] at h; simp only [↓reduceIte] at h
      have hmul : 2 * w7 * q ^ e8 = 2 * (w7 * q ^ e8) := by ring
      rw [hmul] at h
      constructor
      · intro htrue ⟨h3, h6⟩
        rw [htrue, beq_false h3, h6] at h
        simp at h
      · intro hfalse hE
        rw [hfalse] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases hE with h2 | h6 | h26
        · rw [h2] at h; exact Bool.false_ne_true h.1.1.symm
        · rw [h6] at h; exact Bool.false_ne_true h.1.2.symm
        · rw [h26] at h; exact Bool.false_ne_true h.2.symm
    · have hprev := hdef_prev k (by omega)
      have hblt : Nat.blt (2 * w7 * q ^ k) (s7 * powSum q k) = false := blt_false (by linarith)
      rw [hblt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE8Pow has3 w7 s7 q fuel (q ^ (k + 1)) (powSum q (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE8Pow_sound fuel hq1 hnext e8 (by omega) hlim hab hdef_prev

lemma checkE8One_sound {w7 s7 p7 p8 E : ℕ} {needDiv3 : Bool}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_7 : 7 < p8)
    (hE_pos : 0 < E) (hs7_E : E < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 < LIMIT)
    (h3cond : if needDiv3 then (p8 + 1) % 3 = 0 else (p8 + 1) % 3 ≠ 0)
    (hchk : checkE8One w7 s7 p7 (2 * w7 - s7) E needDiv3 = true) :
    s7 * (p8 + 1) - 2 * (w7 * p8) ≠ E := by
  intro hE
  set d7 := 2 * w7 - s7
  have hd7_pos : 0 < d7 := by omega
  have hmul : d7 * p8 = s7 - E := by
    have : s7 + d7 = 2 * w7 := by omega
    have h1 : 2 * (w7 * p8) = s7 * p8 + d7 * p8 := by
      calc 2 * (w7 * p8) = (2 * w7) * p8 := by ring
        _ = (s7 + d7) * p8 := by rw [this]
        _ = s7 * p8 + d7 * p8 := by ring
    have h2 : s7 * (p8 + 1) = s7 * p8 + s7 := by ring
    omega
  have hmod : (s7 - E) % d7 = 0 := by rw [← hmul, mul_comm]; exact Nat.mul_mod_left p8 d7
  have hdiv : (s7 - E) / d7 = p8 := by rw [← hmul, Nat.mul_div_right p8 hd7_pos]
  simp only [checkE8One] at hchk
  have hc : (Nat.ble s7 E || !Nat.beq ((s7 - E) % d7) 0) = false := by
    simp [ble_false hs7_E, hmod]
  rw [hc] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, hdiv] at hchk
  have hns := prime_not_dvd_small hp8 hp8_7
  have h3b : (if needDiv3 then !Nat.beq ((p8 + 1) % 3) 0 else Nat.beq ((p8 + 1) % 3) 0) = false := by
    cases needDiv3
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3cond ⊢
      exact beq_false h3cond
    · simp only [↓reduceIte] at h3cond ⊢
      simp [h3cond]
  have hbad : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8) || Nat.beq (p8 % 2) 0 ||
      Nat.beq (p8 % 3) 0 || Nat.beq (p8 % 5) 0 || Nat.beq (p8 % 7) 0 ||
      (if needDiv3 then !Nat.beq ((p8 + 1) % 3) 0 else Nat.beq ((p8 + 1) % 3) 0)) = false := by
    simp [ble_false hp78, ble_false hlim, beq_false hns.1, beq_false hns.2.1,
      beq_false hns.2.2.1, beq_false hns.2.2.2, h3b]
  rw [hbad] at hchk; exact Bool.false_ne_true hchk

lemma checkW7_elim_sound {w7 s7 p7 p8 e8 : ℕ}
    (hp8 : p8.Prime) (hp78 : p7 < p8) (hp8_7 : 7 < p8) (he8 : 1 ≤ e8)
    (hs7_26 : 26 < s7) (hdef7 : s7 < 2 * w7) (hlim : w7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hdef_prev : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j))
    (h3_w7 : 3 ∣ w7) (hnot9_sn : ¬ 9 ∣ s7 * powSum p8 e8)
    (hchk : checkW7 (Nat.beq (s7 % 3) 0) p7 w7 s7 = true)
    (hE : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 2 ∨
          s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 ∨
          s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 26) : False := by
  have hd7_8 : 8 ≤ 2 * w7 - s7 := checkW7_d7_ge8 hdef7 hchk
  simp only [checkW7] at hchk
  rw [ble_false hdef7] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d7 := 2 * w7 - s7
  have hd7_gt7 : ¬ d7 ≤ 7 := by omega
  rw [ble_false (by omega : 7 < d7)] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hd7_pos : 0 < d7 := by omega
  by_cases he8_1 : e8 = 1
  · subst he8_1
    have hps1 : powSum p8 1 = p8 + 1 := by simp [powSum]
    rw [hps1] at hab hnot9_sn hE
    rw [pow_one] at hlim hab hE
    by_cases h3s : s7 % 3 = 0
    · have hb : Nat.beq (s7 % 3) 0 = true := by simp [h3s]
      rw [hb] at hchk; simp only [↓reduceIte] at hchk
      have h3_s7 : 3 ∣ s7 := Nat.dvd_of_mod_eq_zero h3s
      have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_left h3_s7 _
      have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) :=
        Nat.dvd_sub h3_sn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 p8) 2)
      have hE6 : s7 * (p8 + 1) - 2 * (w7 * p8) = 6 := by
        rcases hE with h | h | h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
        · exact h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
      have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
        intro h0; exact hnot9_sn (mul_dvd_mul h3_s7 (Nat.dvd_of_mod_eq_zero h0))
      exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1 hE6
    · have hb : Nat.beq (s7 % 3) 0 = false := beq_false h3s
      rw [hb] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      have h3_2n : 3 ∣ 2 * (w7 * p8) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 p8) 2
      rcases hE with hE2 | hE6 | hE26
      · have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
          intro h0
          have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) s7
          have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) := Nat.dvd_sub h3_sn h3_2n
          rw [hE2] at h3_E; exact absurd h3_E (by decide)
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.1.1 hE2
      · have h3_p8 : (p8 + 1) % 3 = 0 := by
          have hsum : s7 * (p8 + 1) = 2 * (w7 * p8) + 6 := by omega
          have h3_sn : 3 ∣ s7 * (p8 + 1) := by rw [hsum]; exact dvd_add h3_2n ⟨2, by norm_num⟩
          rcases Nat.prime_three.dvd_mul.mp h3_sn with h1 | h2
          · exact absurd (Nat.mod_eq_zero_of_dvd h1) h3s
          · exact Nat.mod_eq_zero_of_dvd h2
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.1.2 hE6
      · have h3_p8 : (p8 + 1) % 3 ≠ 0 := by
          intro h0
          have h3_sn : 3 ∣ s7 * (p8 + 1) := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) s7
          have h3_E : 3 ∣ s7 * (p8 + 1) - 2 * (w7 * p8) := Nat.dvd_sub h3_sn h3_2n
          rw [hE26] at h3_E; exact absurd h3_E (by decide)
        exact checkE8One_sound hp8 hp78 hp8_7 (by omega) (by omega) hdef7 hlim (by simpa using h3_p8) hchk.1.2 hE26
  · have he8_2 : 2 ≤ e8 := by omega
    have huq : d7 * p8 < 2 * w7 ∧ 2 * w7 < d7 * (p8 + 1) :=
      unique_q_bounds hp8 he8_2 hdef7 hab (hdef_prev (e8 - 1) (by omega))
    obtain ⟨hmod_ne, hp8_eq⟩ := unique_q_eq hd7_pos huq.1 huq.2
    have hlim2 : w7 * p8 * p8 < LIMIT := by
      have h1 : p8 * p8 ≤ p8 ^ e8 := by rw [← pow_two]; exact Nat.pow_le_pow_right hp8.pos he8_2
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have hlim_p7 : w7 * p7 * p7 < LIMIT := by
      have h1 : p7 * p7 ≤ p8 * p8 := Nat.mul_le_mul (le_of_lt hp78) (le_of_lt hp78)
      have h2 := Nat.mul_le_mul_left w7 h1
      linarith only [h2, hlim2, show w7 * p7 * p7 = w7 * (p7 * p7) by ring, show w7 * p8 * p8 = w7 * (p8 * p8) by ring]
    have h2 := hchk.2
    have hf1 : (Nat.ble LIMIT (w7 * p7 * p7) || Nat.beq ((2 * w7) % d7) 0) = false := by
      simp [ble_false hlim_p7, beq_false hmod_ne]
    rw [hf1] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [← hp8_eq] at h2
    have hf2 : (Nat.ble p8 p7 || Nat.ble LIMIT (w7 * p8 * p8)) = false := by
      simp [ble_false hp78, ble_false hlim2]
    rw [hf2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have hstart : checkE8Pow (Nat.beq (s7 % 3) 0) w7 s7 p8 5 (p8 ^ 2) (powSum p8 2) = true := by
      have ha : p8 ^ 2 = p8 * p8 := by ring
      have hb : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
      rw [ha, hb]; exact h2
    have hres := checkE8Pow_sound 5 hp8.pos hstart e8 he8_2 hlim hab hdef_prev
    by_cases h3s : s7 % 3 = 0
    · have hb : Nat.beq (s7 % 3) 0 = true := by simp [h3s]
      have h3_s7 : 3 ∣ s7 := Nat.dvd_of_mod_eq_zero h3s
      have h3_sn : 3 ∣ s7 * powSum p8 e8 := dvd_mul_of_dvd_left h3_s7 _
      have h3_E : 3 ∣ s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) :=
        Nat.dvd_sub h3_sn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3_w7 _) 2)
      have hE6 : s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) = 6 := by
        rcases hE with h | h | h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
        · exact h
        · rw [h] at h3_E; exact absurd h3_E (by decide)
      have h3_p8 : powSum p8 e8 % 3 ≠ 0 := by
        intro h0; exact hnot9_sn (mul_dvd_mul h3_s7 (Nat.dvd_of_mod_eq_zero h0))
      exact hres.1 hb ⟨h3_p8, hE6⟩
    · exact hres.2 (beq_false h3s) hE

lemma checkP7Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w6 s6 p7 k : ℕ},
    1 ≤ p7 → has3 = Nat.beq (s6 % 3) 0 →
    checkP7Pow has3 w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7, k ≤ e7 → w6 * p7 ^ e7 * (p7 + 2) < LIMIT →
    s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7) →
    ¬ 9 ∣ s6 * powSum p7 e7 →
    checkW7 (Nat.beq ((s6 * powSum p7 e7) % 3) 0) p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP7Pow] at h
  | fuel + 1, has3, w6, s6, p7, k, hp7, hh3, h, e7, hke, hlim, hdef, hnot9 => by
    simp only [checkP7Pow] at h
    have hlim_k : w6 * p7 ^ k * (p7 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2) (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e7 = k
    · subst heq
      have h1 := h.1
      have hnot_both : ¬ (has3 = true ∧ Nat.beq (powSum p7 e7 % 3) 0 = true) := by
        rintro ⟨hc1, hc2⟩
        have h3a : 3 ∣ s6 := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp (hh3 ▸ hc1))
        have h3b : 3 ∣ powSum p7 e7 := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hc2)
        exact hnot9 (mul_dvd_mul h3a h3b)
      rw [if_neg hnot_both] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [beq_mod3_mul, ← hh3]; exact h1
    · have hnext : checkP7Pow has3 w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP7Pow_sound fuel hp7 hh3 hnext e7 (by omega) hlim hdef hnot9

lemma checkB7Loop_sound : ∀ (fuel : ℕ) {has3 : Bool} {w6 s6 lo7 ub7 b7 : ℕ},
    b7 % 210 = 0 → checkB7Loop has3 w6 s6 lo7 ub7 fuel b7 = true →
    ∀ {p7 : ℕ}, p7.Prime → 7 < p7 → lo7 ≤ p7 → p7 ≤ ub7 → b7 ≤ p7 →
    w6 * p7 * (p7 + 2) < LIMIT →
    checkP7 has3 w6 s6 lo7 ub7 p7 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [checkB7Loop] at h
  | fuel + 1, has3, w6, s6, lo7, ub7, b7, hmod, h, p7, hp7, hp7_7, hlo, hub, hb7, hlim => by
    simp only [checkB7Loop] at h
    have hlim_b : w6 * b7 * (b7 + 2) < LIMIT := by
      have h1 : b7 * (b7 + 2) ≤ p7 * (p7 + 2) := Nat.mul_le_mul hb7 (by omega)
      have h2 := Nat.mul_le_mul_left w6 h1
      linarith only [h2, hlim, show w6 * b7 * (b7 + 2) = w6 * (b7 * (b7 + 2)) by ring,
        show w6 * p7 * (p7 + 2) = w6 * (p7 * (p7 + 2)) by ring]
    have hf : (Nat.blt ub7 b7 || Nat.ble LIMIT (w6 * b7 * (b7 + 2))) = false := by
      simp [blt_false (by omega : b7 ≤ ub7), ble_false hlim_b]
    rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p7 < b7 + 210
    · have hr_mem : p7 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp7 hp7_7
      have hp7_eq : b7 + p7 % 210 = p7 := by omega
      have hall := List.all_eq_true.mp h.1 (p7 % 210) hr_mem
      rwa [hp7_eq] at hall
    · have hmod' : (b7 + 210) % 210 = 0 := by omega
      exact checkB7Loop_sound fuel hmod' h.2 hp7 hp7_7 hlo hub (by omega) hlim

lemma checkW6_sound {has3 : Bool} {w6 s6 p6 p7 e7 p8 e8 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp7_31 : 31 < p7) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hh3 : has3 = Nat.beq (s6 % 3) 0)
    (hdef6 : s6 < 2 * w6) (hdef7 : s6 * powSum p7 e7 < 2 * (w6 * p7 ^ e7))
    (hlim : w6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7 * p8 ^ e8) < s6 * powSum p7 e7 * powSum p8 e8)
    (hnot9 : ¬ 9 ∣ s6 * powSum p7 e7)
    (hchk : checkW6 has3 w6 s6 p6 = true) :
    checkW7 (Nat.beq ((s6 * powSum p7 e7) % 3) 0) p7 (w6 * p7 ^ e7) (s6 * powSum p7 e7) = true := by
  simp only [checkW6] at hchk
  rw [ble_false (by omega)] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d6 := 2 * w6 - s6
  have hd6_pos : 0 < d6 := by omega
  have hlo7_div : s6 / d6 + 1 ≤ p7 :=
    div_add_one_le_of_lt hd6_pos (deficient_lower_p hp7.pos he7 hdef6 hdef7)
  set lo7 := if Nat.ble (p6 + 2) (s6 / d6 + 1) then s6 / d6 + 1 else p6 + 2
  have hlo7 : lo7 ≤ p7 := by
    dsimp only [lo7]
    split_ifs <;> omega
  have hab2 : 2 * w6 * (p7 - 1) * (p7 + 1) < s6 * p7 * (p7 + 2) := by
    have h0 := ab_tail2 hp7.one_lt hp8.one_lt hp7.one_lt (by omega : 1 < p7 + 2) le_rfl hp78 hab
    have ha : (p7 + 2) - 1 = p7 + 1 := by omega
    simpa [ha] using h0
  have hub7 : p7 ≤ (2 * s6) / d6 + 1 :=
    le_div_add_one_of_mul_lt hd6_pos (d_bound_tail2 hdef6 (by omega) hab2)
  have hb7_le : (lo7 / 210) * 210 ≤ p7 := by
    have := Nat.div_mul_le_self lo7 210
    omega
  have hlim7e : w6 * p7 ^ e7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (w6 * p7 ^ e7)
      (le_trans hp78 (Nat.le_self_pow (n := e8) (by omega) p8))) hlim
  have hlim7 : w6 * p7 * (p7 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p7 + 2)
      (Nat.mul_le_mul_left w6 (Nat.le_self_pow (n := e7) (by omega) p7))) hlim7e
  have hmod0 : ((lo7 / 210) * 210) % 210 = 0 := Nat.mul_mod_left _ 210
  have hp7_chk := checkB7Loop_sound 12 hmod0 hchk hp7 (by omega) hlo7 hub7 hb7_le hlim7
  simp only [checkP7] at hp7_chk
  have hns7 := prime_not_dvd_31 hp7 hp7_31
  have hf : (Nat.blt p7 lo7 || Nat.blt ((2 * s6) / d6 + 1) p7 ||
      Nat.ble LIMIT (w6 * p7 * (p7 + 2)) ||
      Nat.beq (p7 % 11) 0 || Nat.beq (p7 % 13) 0 || Nat.beq (p7 % 17) 0 ||
      Nat.beq (p7 % 19) 0 || Nat.beq (p7 % 23) 0 || Nat.beq (p7 % 29) 0 || Nat.beq (p7 % 31) 0) = false := by
    simp [blt_false hlo7, blt_false hub7, ble_false hlim7,
      beq_false hns7.1, beq_false hns7.2.1, beq_false hns7.2.2.1,
      beq_false hns7.2.2.2.1, beq_false hns7.2.2.2.2.1,
      beq_false hns7.2.2.2.2.2.1, beq_false hns7.2.2.2.2.2.2]
  rw [hf] at hp7_chk; simp only [Bool.false_eq_true, ↓reduceIte] at hp7_chk
  have hstart : checkP7Pow has3 w6 s6 p7 6 (p7 ^ 1) (powSum p7 1) = true := by
    simpa [pow_one, powSum] using hp7_chk
  exact checkP7Pow_sound 6 hp7.pos hh3 hstart e7 he7 hlim7e hdef7 hnot9

lemma checkP6Pow_sound : ∀ (fuel : ℕ) {has3 : Bool} {w5 s5 p6 k : ℕ},
    1 ≤ p6 → has3 = Nat.beq (s5 % 3) 0 →
    checkP6Pow has3 w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT →
    s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6) →
    ¬ 9 ∣ s5 * powSum p6 e6 →
    checkW6 (Nat.beq ((s5 * powSum p6 e6) % 3) 0) (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP6Pow] at h
  | fuel + 1, has3, w5, s5, p6, k, hp6, hh3, h, e6, hke, hlim, hdef, hnot9 => by
    simp only [checkP6Pow] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) * (p6 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
        (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6 hke)))) hlim
    rw [ble_false hlim_k] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq
      have h1 := h.1
      have hnot_both : ¬ (has3 = true ∧ Nat.beq (powSum p6 e6 % 3) 0 = true) := by
        rintro ⟨hc1, hc2⟩
        have h3a : 3 ∣ s5 := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp (hh3 ▸ hc1))
        have h3b : 3 ∣ powSum p6 e6 := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hc2)
        exact hnot9 (mul_dvd_mul h3a h3b)
      rw [if_neg hnot_both] at h1
      rw [ble_false hdef] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [beq_mod3_mul, ← hh3]; exact h1
    · have hnext : checkP6Pow has3 w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6Pow_sound fuel hp6 hh3 hnext e6 (by omega) hlim hdef hnot9

lemma checkP6_sound {has3 : Bool} {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_31 : 31 < p6) (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hh3 : has3 = Nat.beq (s5 % 3) 0)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_6 : ¬ 9 ∣ s5 * powSum p6 e6)
    (hchk : checkP6 has3 w5 s5 lo6 ub6 p6 = true) :
    checkW6 (Nat.beq ((s5 * powSum p6 e6) % 3) 0) (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true := by
  have hp68 : p6 + 4 ≤ p8 := by omega
  have hlim6e : w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) < LIMIT := by
    have h1 : p6 + 2 ≤ p7 ^ e7 := le_trans hp67 (Nat.le_self_pow (n := e7) (by omega) p7)
    have h2 : p6 + 4 ≤ p8 ^ e8 := le_trans hp68 (Nat.le_self_pow (n := e8) (by omega) p8)
    have h3' : w5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) ≤ w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    exact lt_of_le_of_lt h3' hlim
  have hlim6 : w5 * p6 * (p6 + 2) * (p6 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 4) (Nat.mul_le_mul_right (p6 + 2)
      (Nat.mul_le_mul_left w5 (Nat.le_self_pow (n := e6) (by omega) p6)))) hlim6e
  have hab3 : 2 * w5 * (p6 - 1) * (p6 + 1) * (p6 + 3) < s5 * p6 * (p6 + 2) * (p6 + 4) := by
    have h0 := ab_tail3 hp6.one_lt hp7.one_lt hp8.one_lt hp6.one_lt (by omega : 1 < p6 + 2)
      (by omega : 1 < p6 + 4) le_rfl hp67 hp68 hab
    have ha : (p6 + 2) - 1 = p6 + 1 := by omega
    have hb : (p6 + 4) - 1 = p6 + 3 := by omega
    simpa [ha, hb] using h0
  simp only [checkP6] at hchk
  have hns6 := prime_not_dvd_31 hp6 hp6_31
  have hf1 : (Nat.blt p6 lo6 || Nat.blt ub6 p6 || Nat.ble LIMIT (w5 * p6 * (p6 + 2) * (p6 + 4)) ||
      Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 ||
      Nat.beq (p6 % 19) 0 || Nat.beq (p6 % 23) 0 || Nat.beq (p6 % 29) 0 || Nat.beq (p6 % 31) 0) = false := by
    simp [blt_false hp6_lo, blt_false hp6_ub, ble_false hlim6,
      beq_false hns6.1, beq_false hns6.2.1, beq_false hns6.2.2.1,
      beq_false hns6.2.2.2.1, beq_false hns6.2.2.2.2.1,
      beq_false hns6.2.2.2.2.2.1, beq_false hns6.2.2.2.2.2.2]
  rw [hf1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [ble_false hab3] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hstart : checkP6Pow has3 w5 s5 p6 7 (p6 ^ 1) (powSum p6 1) = true := by
    simpa [pow_one, powSum] using hchk
  exact checkP6Pow_sound 7 hp6.pos hh3 hstart e6 he6 hlim6e hdef6 hnot9_6

lemma get_checkW7_case {has3 : Bool} {w5 s5 lo6 ub6 p6 e6 p7 e7 p8 e8 : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : lo6 ≤ p6) (hp6_ub : p6 ≤ ub6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hlo6_ge : 31 < lo6) (hh3 : has3 = Nat.beq (s5 % 3) 0)
    (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (w5 * p6 ^ e6 * p7 ^ e7))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_7 : ¬ 9 ∣ s5 * powSum p6 e6 * powSum p7 e7)
    (hchk : checkP6 has3 w5 s5 lo6 ub6 p6 = true) :
    checkW7 (Nat.beq ((s5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (w5 * p6 ^ e6 * p7 ^ e7) (s5 * powSum p6 e6 * powSum p7 e7) = true := by
  have hnot9_6 : ¬ 9 ∣ s5 * powSum p6 e6 := fun h => hnot9_7 (dvd_mul_of_dvd_left h _)
  have hchk_w6 := checkP6_sound hp6 hp7 hp8 (by omega) hp6_lo hp6_ub hp67 hp78 he6 he7 he8 hh3
    hdef6 hlim hab hnot9_6 hchk
  exact checkW6_sound hp7 hp8 (by omega) hp67 hp78 he7 he8 rfl hdef6 hdef7 hlim hab hnot9_7 hchk_w6

/- ### Kernel certificates for `H1_61_conn` (`e3 = 3, 63 ≤ p6 ≤ 103`) -/

theorem ok_t1_1_1_0 : checkBoxB6 true 2409561 4761600 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 2409561 4761600 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_1_0 _ hr

theorem ok_t1_1_3_0 : checkBoxB6 true 8965976481 17722675200 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 8965976481 17722675200 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_3_0 _ hr

theorem ok_t1_1_4_0 : checkBoxB6 true 546924565341 1081083264000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 546924565341 1081083264000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_4_0 _ hr

theorem ok_t1_1_6_0 : checkBoxB6 true 2035106307633861 4022710830105600 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_1_6_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 2035106307633861 4022710830105600 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_1_6_0 _ hr

theorem ok_t1_3_1_0 : checkBoxB6 true 869851521 1723699200 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 869851521 1723699200 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_1_0 _ hr

theorem ok_t1_3_3_0 : checkBoxB6 true 3236717509641 6415608422400 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 3236717509641 6415608422400 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_3_0 _ hr

theorem ok_t1_3_4_0 : checkBoxB6 true 197439768088101 391352141568000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_3_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 197439768088101 391352141568000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_3_4_0 _ hr

theorem ok_t1_4_1_0 : checkBoxB6 true 16527178899 32750522880 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 16527178899 32750522880 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_1_0 _ hr

theorem ok_t1_4_3_0 : checkBoxB6 true 61497632683179 121897446159360 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_4_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 61497632683179 121897446159360 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_4_3_0 _ hr

theorem ok_t1_6_1_0 : checkBoxB6 true 5966311582539 11822943521280 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_6_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 5966311582539 11822943521280 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_6_1_0 _ hr

theorem ok_t1_7_1_0 : checkBoxB6 true 113359920068241 224635927142400 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t1_7_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 113359920068241 224635927142400 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t1_7_1_0 _ hr

theorem ok_t4_1_1_0 : checkBoxB6 false 3207125691 6390464000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 3207125691 6390464000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_1_0 _ hr

theorem ok_t4_1_2_0 : checkBoxB6 true 195634667151 389921376000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 195634667151 389921376000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_2_0 _ hr

theorem ok_t4_1_3_0 : checkBoxB6 false 11933714696211 23785307008000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 11933714696211 23785307008000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_3_0 _ hr

theorem ok_t4_1_4_0 : checkBoxB6 false 727956596468871 1450903830560000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_1_4_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 727956596468871 1450903830560000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_1_4_0 _ hr

theorem ok_t4_2_1_0 : checkBoxB6 true 60935388129 121738339200 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 60935388129 121738339200 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_1_0 _ hr

theorem ok_t4_2_3_0 : checkBoxB6 true 226740579228009 453110098502400 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_2_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 226740579228009 453110098502400 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_2_3_0 _ hr

theorem ok_t4_3_1_0 : checkBoxB6 false 1157772374451 2313347968000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 1157772374451 2313347968000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_1_0 _ hr

theorem ok_t4_3_2_0 : checkBoxB6 true 70624114841511 141151538112000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_3_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 70624114841511 141151538112000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_3_2_0 _ hr

theorem ok_t4_4_1_0 : checkBoxB6 false 21997675114569 43953930915200 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 21997675114569 43953930915200 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_1_0 _ hr

theorem ok_t4_4_2_0 : checkBoxB6 true 1341858181988709 2681898720196800 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t4_4_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 1341858181988709 2681898720196800 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t4_4_2_0 _ hr

theorem ok_t6_1_1_0 : checkBoxB6 false 388062208611 773250905600 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 388062208611 773250905600 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_1_0 _ hr

theorem ok_t6_1_2_0 : checkBoxB6 true 23671794725271 47180777030400 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_2_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 23671794725271 47180777030400 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_2_0 _ hr

theorem ok_t6_1_3_0 : checkBoxB6 false 1443979478241531 2878039870643200 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_1_3_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 1443979478241531 2878039870643200 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_1_3_0 _ hr

theorem ok_t6_2_1_0 : checkBoxB6 true 7373181963609 14730429751680 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_2_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 7373181963609 14730429751680 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_2_1_0 _ hr

theorem ok_t6_3_1_0 : checkBoxB6 false 140090457308571 279916827827200 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_3_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 140090457308571 279916827827200 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_3_1_0 _ hr

theorem ok_t6_4_1_0 : checkBoxB6 false 2661718688862849 5318458391262080 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t6_4_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 false 2661718688862849 5318458391262080 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t6_4_1_0 _ hr

theorem ok_t9_1_1_0 : checkBoxB6 true 516510799661241 1029197008128000 63 103 0 MOD210_COP = true := by decide +kernel
lemma ok_t9_1_1_p6 {p6 : ℕ} (hp6 : p6.Prime) (hlo : 63 ≤ p6) (hub : p6 ≤ 103) :
    checkP6 true 516510799661241 1029197008128000 63 103 p6 = true := by
  have hr : p6 % 210 ∈ MOD210_COP := mod210_cop_of_prime hp6 (by omega)
  have hp_eq : 0 + p6 % 210 = p6 := by omega
  rw [← hp_eq]; exact List.all_eq_true.mp ok_t9_1_1_0 _ hr


lemma split_e4 {e4 : ℕ} (hlo : 1 ≤ e4) (hhi : ¬ 9 ≤ e4) (h5 : e4 ≠ 5) (h8 : e4 ≠ 8) :
    e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 7 := by
  have hlt : e4 < 9 := Nat.lt_of_not_le hhi
  interval_cases e4 <;> first | exact absurd rfl h5 | exact absurd rfl h8 | decide

lemma split_e5 {e5 : ℕ} (hlo : 1 ≤ e5) (hhi : ¬ 7 ≤ e5) (h5 : e5 ≠ 5) :
    e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 := by
  have hlt : e5 < 7 := Nat.lt_of_not_le hhi
  interval_cases e5 <;> first | exact absurd rfl h5 | decide

lemma split_e11 {e11 : ℕ} (hlo : 1 ≤ e11) (hhi : ¬ 10 ≤ e11) (h2 : e11 ≠ 2) (h3 : e11 ≠ 3) (h5 : e11 ≠ 5) (h7 : e11 ≠ 7) (h8 : e11 ≠ 8) :
    e11 = 1 ∨ e11 = 4 ∨ e11 = 6 ∨ e11 = 9 := by
  have hlt : e11 < 10 := Nat.lt_of_not_le hhi
  interval_cases e11 <;> first | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h5 | exact absurd rfl h7 | exact absurd rfl h8 | decide

lemma check_e11_1 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 63 ≤ p6) (hp6_hi : p6 ≤ 103) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 7) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef6 : 320 * powSum 11 1 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 < 2 * (3 ^ 3 * 7 * 11 ^ 1 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6))
    (hdef7 : 320 * powSum 11 1 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 3 * 7 * 11 ^ 1 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 3 * 7 * 11 ^ 1 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 320 * powSum 11 1 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 320 * powSum 11 1 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((320 * powSum 11 1 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 3 * 7 * 11 ^ 1 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (320 * powSum 11 1 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 1 * 61 ^ 1 = 2409561 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 1 * powSum 61 1 = 4761600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 2409561) (s5 := 4761600) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_1_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso; have h9 : 9 ∣ 320 * powSum 11 1 * powSum 19 1 * powSum 61 2 := ⟨32281600, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 1 * 61 ^ 3 = 8965976481 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 1 * powSum 61 3 = 17722675200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 8965976481) (s5 := 17722675200) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_1_3_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 1 * 61 ^ 4 = 546924565341 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 1 * powSum 61 4 = 1081083264000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 546924565341) (s5 := 1081083264000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_1_4_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 1 * 61 ^ 6 = 2035106307633861 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 1 * powSum 61 6 = 4022710830105600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 2035106307633861) (s5 := 4022710830105600) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_1_6_p6 hp6 hp6_lo hp6_hi)
  · exfalso; have h9 : 9 ∣ 320 * powSum 11 1 * powSum 19 2 := ⟨162560, by simp only [powSum]⟩
    exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _) _)
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 3 * 61 ^ 1 = 869851521 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 3 * powSum 61 1 = 1723699200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 869851521) (s5 := 1723699200) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_3_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso; have h9 : 9 ∣ 320 * powSum 11 1 * powSum 19 3 * powSum 61 2 := ⟨11685939200, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 3 * 61 ^ 3 = 3236717509641 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 3 * powSum 61 3 = 6415608422400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 3236717509641) (s5 := 6415608422400) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_3_3_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 3 * 61 ^ 4 = 197439768088101 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 3 * powSum 61 4 = 391352141568000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 197439768088101) (s5 := 391352141568000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_3_4_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 734673377055823821 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 3 * 61 ^ 6 = 734673377055823821 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 4 * 61 ^ 1 = 16527178899 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 4 * powSum 61 1 = 32750522880 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 16527178899) (s5 := 32750522880) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_4_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso; have h9 : 9 ∣ 320 * powSum 11 1 * powSum 19 4 * powSum 61 2 := ⟨222034458880, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 4 * 61 ^ 3 = 61497632683179 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 4 * powSum 61 3 = 121897446159360 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 61497632683179) (s5 := 121897446159360) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_4_3_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 3751355593673919 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 4 * 61 ^ 4 = 3751355593673919 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13958794164060652599 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 4 * 61 ^ 6 = 13958794164060652599 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 6 * 61 ^ 1 = 5966311582539 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 6 * powSum 61 1 = 11822943521280 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 5966311582539) (s5 := 11822943521280) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_6_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso; have h9 : 9 ∣ 320 * powSum 11 1 * powSum 19 6 * powSum 61 2 := ⟨80154471937280, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 22200645398627619 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 6 * 61 ^ 3 = 22200645398627619 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1354239369316284759 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 6 * 61 ^ 4 = 1354239369316284759 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 5039124693225895588239 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 6 * 61 ^ 6 = 5039124693225895588239 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 7 * 61 ^ 1 = 113359920068241 := by norm_num
      have hs : 320 * powSum 11 1 * powSum 19 7 * powSum 61 1 = 224635927142400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 113359920068241) (s5 := 224635927142400) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t1_7_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso; have h9 : 9 ∣ 320 * powSum 11 1 * powSum 19 7 * powSum 61 2 := ⟨1522934968422400, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 421812262573924761 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 7 * 61 ^ 3 = 421812262573924761 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 25730548017009410421 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 7 * 61 ^ 4 = 25730548017009410421 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 95743369171292016176541 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 1 * 19 ^ 7 * 61 ^ 6 = 95743369171292016176541 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e11_4 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 63 ≤ p6) (hp6_hi : p6 ≤ 103) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 7) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef6 : 320 * powSum 11 4 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 < 2 * (3 ^ 3 * 7 * 11 ^ 4 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6))
    (hdef7 : 320 * powSum 11 4 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 3 * 7 * 11 ^ 4 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 3 * 7 * 11 ^ 4 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 320 * powSum 11 4 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 320 * powSum 11 4 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((320 * powSum 11 4 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 3 * 7 * 11 ^ 4 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (320 * powSum 11 4 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 1 * 61 ^ 1 = 3207125691 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 1 * powSum 61 1 = 6390464000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 3207125691) (s5 := 6390464000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_1_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 1 * 61 ^ 2 = 195634667151 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 1 * powSum 61 2 = 389921376000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 195634667151) (s5 := 389921376000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_2_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 1 * 61 ^ 3 = 11933714696211 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 1 * powSum 61 3 = 23785307008000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 11933714696211) (s5 := 23785307008000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_3_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 1 * 61 ^ 4 = 727956596468871 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 1 * powSum 61 4 = 1450903830560000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 727956596468871) (s5 := 1450903830560000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_1_4_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2708726495460668991 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 1 * 61 ^ 6 = 2708726495460668991 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 2 * 61 ^ 1 = 60935388129 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 2 * powSum 61 1 = 121738339200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 60935388129) (s5 := 121738339200) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_2_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso; have h9 : 9 ∣ 320 * powSum 11 4 * powSum 19 2 * powSum 61 2 := ⟨825333579200, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 2 * 61 ^ 3 = 226740579228009 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 2 * powSum 61 3 = 453110098502400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 226740579228009) (s5 := 453110098502400) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_2_3_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 13831175332908549 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 2 * 61 ^ 4 = 13831175332908549 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 51465803413752710829 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 2 * 61 ^ 6 = 51465803413752710829 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 3 * 61 ^ 1 = 1157772374451 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 3 * powSum 61 1 = 2313347968000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 1157772374451) (s5 := 2313347968000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_3_1_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 3 * 61 ^ 2 = 70624114841511 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 3 * powSum 61 2 = 141151538112000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 70624114841511) (s5 := 141151538112000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_3_2_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4308071005332171 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 3 * 61 ^ 3 = 4308071005332171 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 262792331325262431 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 3 * 61 ^ 4 = 262792331325262431 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 977850264861301505751 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 3 * 61 ^ 6 = 977850264861301505751 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 4 * 61 ^ 1 = 21997675114569 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 4 * powSum 61 1 = 43953930915200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 21997675114569) (s5 := 43953930915200) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_4_1_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 4 * 61 ^ 2 = 1341858181988709 := by norm_num
      have hs : 320 * powSum 11 4 * powSum 19 4 * powSum 61 2 = 2681898720196800 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 1341858181988709) (s5 := 2681898720196800) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t4_4_2_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 81853349101311249 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 4 * 61 ^ 3 = 81853349101311249 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 4993054295179986189 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 4 * 61 ^ 4 = 4993054295179986189 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 18579155032364728609269 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 4 * 61 ^ 6 = 18579155032364728609269 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 61 ^ 1 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_ge
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 7941160716359409 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]
      have hm : 7941160716359409 ≤ 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 6 * 61 ^ e5 := by
        rw [show 7941160716359409 = 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 6 * 61 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 61 ^ 1 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_ge
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 150882053610828771 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]
      have hm : 150882053610828771 ≤ 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 7 * 61 ^ e5 := by
        rw [show 150882053610828771 = 3 ^ 3 * 7 * 11 ^ 4 * 19 ^ 7 * 61 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e11_6 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 63 ≤ p6) (hp6_hi : p6 ≤ 103) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 7) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef6 : 320 * powSum 11 6 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 < 2 * (3 ^ 3 * 7 * 11 ^ 6 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6))
    (hdef7 : 320 * powSum 11 6 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 3 * 7 * 11 ^ 6 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 3 * 7 * 11 ^ 6 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 320 * powSum 11 6 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 320 * powSum 11 6 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((320 * powSum 11 6 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 3 * 7 * 11 ^ 6 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (320 * powSum 11 6 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 1 * 61 ^ 1 = 388062208611 := by norm_num
      have hs : 320 * powSum 11 6 * powSum 19 1 * powSum 61 1 = 773250905600 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 388062208611) (s5 := 773250905600) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_1_1_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 1 * 61 ^ 2 = 23671794725271 := by norm_num
      have hs : 320 * powSum 11 6 * powSum 19 1 * powSum 61 2 = 47180777030400 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 23671794725271) (s5 := 47180777030400) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_1_2_p6 hp6 hp6_lo hp6_hi)
    · have hw : 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 1 * 61 ^ 3 = 1443979478241531 := by norm_num
      have hs : 320 * powSum 11 6 * powSum 19 1 * powSum 61 3 = 2878039870643200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 1443979478241531) (s5 := 2878039870643200) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_1_3_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 88082748172733391 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 1 * 61 ^ 4 = 88082748172733391 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 327755905950740947911 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 1 * 61 ^ 6 = 327755905950740947911 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 2 * 61 ^ 1 = 7373181963609 := by norm_num
      have hs : 320 * powSum 11 6 * powSum 19 2 * powSum 61 1 = 14730429751680 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 7373181963609) (s5 := 14730429751680) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_2_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso; have h9 : 9 ∣ 320 * powSum 11 6 * powSum 19 2 * powSum 61 2 := ⟨99865978047680, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 27435610086589089 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 2 * 61 ^ 3 = 27435610086589089 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1673572215281934429 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 2 * 61 ^ 4 = 1673572215281934429 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 6227362213064078010309 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 2 * 61 ^ 6 = 6227362213064078010309 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 3 * 61 ^ 1 = 140090457308571 := by norm_num
      have hs : 320 * powSum 11 6 * powSum 19 3 * powSum 61 1 = 279916827827200 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 140090457308571) (s5 := 279916827827200) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_3_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 8545517895822831 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 3 * 61 ^ 2 = 8545517895822831 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 521276591645192691 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 3 * 61 ^ 3 = 521276591645192691 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 31797872090356754151 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 3 * 61 ^ 4 = 31797872090356754151 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 118319882048217482195871 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 3 * 61 ^ 6 = 118319882048217482195871 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 4 * 61 ^ 1 = 2661718688862849 := by norm_num
      have hs : 320 * powSum 11 6 * powSum 19 4 * powSum 61 1 = 5318458391262080 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := false) (w5 := 2661718688862849) (s5 := 5318458391262080) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t6_4_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 162364840020633789 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 4 * 61 ^ 2 = 162364840020633789 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 9904255241258661129 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 4 * 61 ^ 3 = 9904255241258661129 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 604159569716778328869 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 4 * 61 ^ 4 = 604159569716778328869 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 2248077758916132161721549 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 4 * 61 ^ 6 = 2248077758916132161721549 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 61 ^ 1 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_ge
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 960880446679488489 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]
      have hm : 960880446679488489 ≤ 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 6 * 61 ^ e5 := by
        rw [show 960880446679488489 = 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 6 * 61 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 61 ^ 1 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_ge
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 18256728486910281291 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]
      have hm : 18256728486910281291 ≤ 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 7 * 61 ^ e5 := by
        rw [show 18256728486910281291 = 3 ^ 3 * 7 * 11 ^ 6 * 19 ^ 7 * 61 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

lemma check_e11_9 {n e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 63 ≤ p6) (hp6_hi : p6 ≤ 103) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 7) (he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6)
    (hn_eq : n = 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef6 : 320 * powSum 11 9 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 < 2 * (3 ^ 3 * 7 * 11 ^ 9 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6))
    (hdef7 : 320 * powSum 11 9 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (3 ^ 3 * 7 * 11 ^ 9 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hab_raw : 2 * (3 ^ 3 * 7 * 11 ^ 9 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) < 320 * powSum 11 9 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ 320 * powSum 11 9 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) :
    checkW7 (Nat.beq ((320 * powSum 11 9 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) % 3) 0) p7
      (3 ^ 3 * 7 * 11 ^ 9 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7)
      (320 * powSum 11 9 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) = true := by
  rcases he4_or with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases he5_or with rfl | rfl | rfl | rfl | rfl
    · have hw : 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 1 * 61 ^ 1 = 516510799661241 := by norm_num
      have hs : 320 * powSum 11 9 * powSum 19 1 * powSum 61 1 = 1029197008128000 := by simp only [powSum]
      rw [hw, hs] at hdef6 hdef7 hab_raw ⊢
      rw [hs] at hnot9_s7
      rw [hw] at hn_eq
      exact get_checkW7_case (has3 := true) (w5 := 516510799661241) (s5 := 1029197008128000) (lo6 := 63) (ub6 := 103)
        hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8
        (by norm_num) (by decide)
        hdef6 hdef7 (hn_eq ▸ hsize) hab_raw hnot9_s7 (ok_t9_1_1_p6 hp6 hp6_lo hp6_hi)
    · exfalso; have h9 : 9 ∣ 320 * powSum 11 9 * powSum 19 1 * powSum 61 2 := ⟨6977513049728000, by simp only [powSum]⟩
      exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _)
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 1921936685539477761 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 1 * 61 ^ 3 = 1921936685539477761 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 117238137817908143421 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 1 * 61 ^ 4 = 117238137817908143421 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
    · exfalso
      have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
      have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have hbig : 436243110820436201669541 * 63 * 65 * 67 ≤ n := by
        rw [hn_eq, show 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 1 * 61 ^ 6 = 436243110820436201669541 by norm_num]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h7) h8
      exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso; have h9 : 9 ∣ 320 * powSum 11 9 * powSum 19 2 := ⟨35136564524800, by simp only [powSum]⟩
    exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _) _)
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 61 ^ 1 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_ge
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 186460398677708001 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]
      have hm : 186460398677708001 ≤ 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 3 * 61 ^ e5 := by
        rw [show 186460398677708001 = 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 3 * 61 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 61 ^ 1 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_ge
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3542747574876452019 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]
      have hm : 3542747574876452019 ≤ 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 4 * 61 ^ e5 := by
        rw [show 3542747574876452019 = 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 4 * 61 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 61 ^ 1 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_ge
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 1278931874530399178859 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]
      have hm : 1278931874530399178859 ≤ 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 6 * 61 ^ e5 := by
        rw [show 1278931874530399178859 = 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 6 * 61 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  · exfalso
    have he5_ge : 1 ≤ e5 := by rcases he5_or with rfl | rfl | rfl | rfl | rfl <;> omega
    have h5 : 61 ^ 1 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_ge
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 24299705616077584398321 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]
      have hm : 24299705616077584398321 ≤ 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 7 * 61 ^ e5 := by
        rw [show 24299705616077584398321 = 3 ^ 3 * 7 * 11 ^ 9 * 19 ^ 7 * 61 ^ 1 by norm_num]
        exact Nat.mul_le_mul_left _ h5
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])


lemma check_all_triples {n w7 s7 e11 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (he11 : 1 ≤ e11) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he11_big : ¬ 10 ≤ e11) (he4_big : ¬ 9 ≤ e4) (he5_big : ¬ 7 ≤ e5)
    (hp6_lo : 63 ≤ p6) (hp6_hi : p6 ≤ 103) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hw7_eq : w7 = 3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hs7_eq : s7 = 320 * powSum 11 e11 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7)
    (hn_eq : n = 3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef6 : 320 * powSum 11 e11 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 < 2 * (3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6))
    (hdef7 : s7 < 2 * w7)
    (hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8)
    (hnot9_s7 : ¬ 9 ∣ s7) (hnot7_s7 : ¬ 7 ∣ s7) (hnot11_s7 : ¬ 11 ∣ s7)
    (hnot19_s7 : ¬ 19 ∣ s7) (hnot61_s7 : ¬ 61 ∣ s7) :
    checkW7 (Nat.beq (s7 % 3) 0) p7 w7 s7 = true := by
  subst hw7_eq hs7_eq
  have he11_ne2 : e11 ≠ 2 := by
    rintro rfl; have hq : 7 ∣ powSum 11 2 := ⟨19, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he11_ne3 : e11 ≠ 3 := by
    rintro rfl; have hq : 61 ∣ powSum 11 3 := ⟨24, by simp only [powSum]⟩
    exact hnot61_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he11_ne5 : e11 ≠ 5 := by
    rintro rfl; have hq : 9 ∣ powSum 11 5 := ⟨19684, by simp only [powSum]⟩
    exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he11_ne7 : e11 ≠ 7 := by
    rintro rfl; have hq : 61 ∣ powSum 11 7 := ⟨351408, by simp only [powSum]⟩
    exact hnot61_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he11_ne8 : e11 ≠ 8 := by
    rintro rfl; have hq : 7 ∣ powSum 11 8 := ⟨33684967, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
  have he4_ne5 : e4 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 19 5 := ⟨373380, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he4_ne8 : e4 ≠ 8 := by
    rintro rfl; have hq : 9 ∣ powSum 19 8 := ⟨1991899369, by simp only [powSum]⟩
    exact hnot9_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _)
  have he5_ne5 : e5 ≠ 5 := by
    rintro rfl; have hq : 7 ∣ powSum 61 5 := ⟨122667558, by simp only [powSum]⟩
    exact hnot7_s7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
  have he4_or : e4 = 1 ∨ e4 = 2 ∨ e4 = 3 ∨ e4 = 4 ∨ e4 = 6 ∨ e4 = 7 := split_e4 he4 he4_big he4_ne5 he4_ne8
  have he5_or : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 ∨ e5 = 4 ∨ e5 = 6 := split_e5 he5 he5_big he5_ne5
  have he11_or : e11 = 1 ∨ e11 = 4 ∨ e11 = 6 ∨ e11 = 9 := split_e11 he11 he11_big he11_ne2 he11_ne3 he11_ne5 he11_ne7 he11_ne8
  rcases he11_or with rfl | rfl | rfl | rfl
  · exact check_e11_1 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e11_4 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e11_6 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef6 hdef7 hab_raw hnot9_s7
  · exact check_e11_9 hsize hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 he4_or he5_or hn_eq hdef6 hdef7 hab_raw hnot9_s7

/- ## Section 5: Monotonicity, `CovBad` lifting, and pure-algebra eliminations -/

lemma ok_mod_2079_3 : checkModCover 2079 3 8 [1, 7] = true := by decide +kernel

lemma covBad_lift_2079_e3 (e3 : ℕ) (he3 : 4 ≤ e3) :
    CovBad BAD2079 (3 ^ e3 * 7 * 11) (3 ^ (e3 - 3) * 1734) := by
  have h := covBad_lift_same_prime_pow_of_chk Nat.prime_three (by omega : 0 < 2079)
    covBad_base_2079 bad_le_2079 ok_mod_2079_3 (by omega : 3 * (26 + 1) + 8 ≤ 1734 + 1) (e3 - 3)
  have hm : 2079 * 3 ^ (e3 - 3) = 3 ^ e3 * 7 * 11 := by
    have hpow : 3 ^ 3 * 3 ^ (e3 - 3) = 3 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc 2079 * 3 ^ (e3 - 3) = (3 ^ 3 * 3 ^ (e3 - 3)) * 7 * 11 := by ring
      _ = 3 ^ e3 * 7 * 11 := by rw [hpow]
  rwa [hm] at h

lemma powSum_ratio_mono {p a : ℕ} : ∀ {b : ℕ}, a ≤ b → powSum p a * p ^ b ≤ powSum p b * p ^ a := by
  intro b hab
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact le_rfl
  | succ k ih =>
    by_cases hle : a ≤ k
    · have h1 := ih hle
      rw [pow_succ, powSum]
      have h2 := Nat.mul_le_mul_right p h1
      have hl : powSum p a * (p ^ k * p) = powSum p a * p ^ k * p := by ring
      have hr : (powSum p k * p + 1) * p ^ a = powSum p k * p ^ a * p + p ^ a := by ring
      omega
    · have ha : a = k + 1 := by omega
      subst ha; exact le_rfl

lemma not_abundant_of_monotone {e3 e11 e4 e5 a3 a11 a4 a5 : ℕ}
    (h3 : a3 ≤ e3) (h11 : a11 ≤ e11) (h4 : a4 ≤ e4) (h5 : a5 ≤ e5)
    (hab : 2 * (3 ^ a3 * 7 * 11 ^ a11 * 19 ^ a4 * 61 ^ a5) <
           powSum 3 a3 * 8 * powSum 11 a11 * powSum 19 a4 * powSum 61 a5) :
    ¬ (powSum 3 e3 * 8 * powSum 11 e11 * powSum 19 e4 * powSum 61 e5 <
       2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5)) := by
  intro hdef
  have m3 := powSum_ratio_mono (p := 3) h3
  have m11 := powSum_ratio_mono (p := 11) h11
  have m4 := powSum_ratio_mono (p := 19) h4
  have m5 := powSum_ratio_mono (p := 61) h5
  have hmul : (powSum 3 a3 * 8 * powSum 11 a11 * powSum 19 a4 * powSum 61 a5) *
      (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5) ≤
      (powSum 3 e3 * 8 * powSum 11 e11 * powSum 19 e4 * powSum 61 e5) *
      (3 ^ a3 * 7 * 11 ^ a11 * 19 ^ a4 * 61 ^ a5) := by
    have p1 := Nat.mul_le_mul m3 m11
    have p2 := Nat.mul_le_mul m4 m5
    have p3 := Nat.mul_le_mul_left 56 (Nat.mul_le_mul p1 p2)
    have hl : 56 * (powSum 3 a3 * 3 ^ e3 * (powSum 11 a11 * 11 ^ e11) * (powSum 19 a4 * 19 ^ e4 * (powSum 61 a5 * 61 ^ e5))) =
      (powSum 3 a3 * 8 * powSum 11 a11 * powSum 19 a4 * powSum 61 a5) * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5) := by ring
    have hr : 56 * (powSum 3 e3 * 3 ^ a3 * (powSum 11 e11 * 11 ^ a11) * (powSum 19 e4 * 19 ^ a4 * (powSum 61 e5 * 61 ^ a5))) =
      (powSum 3 e3 * 8 * powSum 11 e11 * powSum 19 e4 * powSum 61 e5) * (3 ^ a3 * 7 * 11 ^ a11 * 19 ^ a4 * 61 ^ a5) := by ring
    linarith only [p3, hl, hr]
  have hw_pos : 0 < 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e3) (by decide))
      (pow_pos (by decide) e11)) (pow_pos (by decide) e4)) (pow_pos (by decide) e5)
  have ha_pos : 0 < 3 ^ a3 * 7 * 11 ^ a11 * 19 ^ a4 * 61 ^ a5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) a3) (by decide))
      (pow_pos (by decide) a11)) (pow_pos (by decide) a4)) (pow_pos (by decide) a5)
  have hlt1 := Nat.mul_lt_mul_of_pos_right hab hw_pos
  have hlt2 := Nat.mul_lt_mul_of_pos_right hdef ha_pos
  have hcomm : 2 * (3 ^ a3 * 7 * 11 ^ a11 * 19 ^ a4 * 61 ^ a5) * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5) =
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5) * (3 ^ a3 * 7 * 11 ^ a11 * 19 ^ a4 * 61 ^ a5) := by ring
  linarith only [hmul, hlt1, hlt2, hcomm]

lemma coprime_3e_7_11e_gt11 {q : ℕ} (e3 e11 : ℕ) (hq : q.Prime) (hq11 : 11 < q) :
    Nat.Coprime (3 ^ e3 * 7 * 11 ^ e11) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_pow_prime_of_lt Nat.prime_three hq (by omega))
    ((Nat.coprime_primes (by decide) hq).mpr (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hq11)

lemma coprime_w5_gt_p5 {q : ℕ} (e3 e11 e4 e5 : ℕ) (hq : q.Prime) (hqp : 61 < q) :
    Nat.Coprime (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5) q :=
  Nat.Coprime.mul_left (Nat.Coprime.mul_left
    (coprime_3e_7_11e_gt11 e3 e11 hq (by omega))
    (coprime_pow_prime_of_lt (by decide) hq (by omega)))
    (coprime_pow_prime_of_lt (by decide) hq hqp)

lemma powSum_mul_sub_lt (p : ℕ) (hp : 1 < p) : ∀ e, (p - 1) * powSum p e < p * p ^ e
  | 0 => by simp [powSum]; omega
  | e + 1 => by
    have ih := powSum_mul_sub_lt p hp e
    rw [powSum, pow_succ]
    have hmul : (p - 1) * (powSum p e * p + 1) = (p - 1) * powSum p e * p + (p - 1) := by ring
    have hstep : (p - 1) * powSum p e * p + p ≤ p * p ^ e * p := by
      have : ((p - 1) * powSum p e + 1) * p ≤ (p * p ^ e) * p := Nat.mul_le_mul_right p ih
      linarith only [this, show ((p - 1) * powSum p e + 1) * p = (p - 1) * powSum p e * p + p by ring]
    have hrhs : p * (p ^ e * p) = p * p ^ e * p := by ring
    omega

lemma d7_mul_p8_lt {w7 s7 p8 e8 : ℕ} (hp8 : 1 < p8) (hdef7 : s7 < 2 * w7)
    (hab : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8) :
    (2 * w7 - s7) * p8 < 2 * w7 := by
  have hps : (p8 - 1) * powSum p8 e8 < p8 * p8 ^ e8 := powSum_mul_sub_lt p8 hp8 e8
  have h1 : (p8 - 1) * (2 * (w7 * p8 ^ e8)) < (p8 - 1) * (s7 * powSum p8 e8) :=
    Nat.mul_lt_mul_of_pos_left hab (by omega)
  have h2 : (p8 - 1) * (s7 * powSum p8 e8) = s7 * ((p8 - 1) * powSum p8 e8) := by ring
  have h3 : s7 * ((p8 - 1) * powSum p8 e8) ≤ s7 * (p8 * p8 ^ e8) :=
    Nat.mul_le_mul_left s7 (le_of_lt hps)
  have h4 : (2 * w7 * (p8 - 1)) * p8 ^ e8 < (s7 * p8) * p8 ^ e8 := by
    have ha : (2 * w7 * (p8 - 1)) * p8 ^ e8 = (p8 - 1) * (2 * (w7 * p8 ^ e8)) := by ring
    have hb : (s7 * p8) * p8 ^ e8 = s7 * (p8 * p8 ^ e8) := by ring
    omega
  have h5 : 2 * w7 * (p8 - 1) < s7 * p8 := lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
  have h6 : 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * p8 := by
    have : (p8 - 1) + 1 = p8 := by omega
    calc 2 * w7 * (p8 - 1) + 2 * w7 = 2 * w7 * ((p8 - 1) + 1) := by ring
      _ = 2 * w7 * p8 := by rw [this]
  have h7 : (2 * w7 - s7) * p8 + s7 * p8 = 2 * w7 * p8 := by
    have : (2 * w7 - s7) + s7 = 2 * w7 := by omega
    calc (2 * w7 - s7) * p8 + s7 * p8 = ((2 * w7 - s7) + s7) * p8 := by ring
      _ = 2 * w7 * p8 := by rw [this]
  omega

lemma d7_cases_of_le7 {w s : ℕ} (hodd : Odd w) (h4 : 4 ∣ s) (hdef : s < 2 * w) (hle : ¬ 8 ≤ 2 * w - s) :
    2 * w - s = 2 ∨ 2 * w - s = 6 := by
  rcases hodd with ⟨k, rfl⟩; rcases h4 with ⟨m, rfl⟩; omega

lemma excess_mod4_of_odd {n sn : ℕ} (hodd : Odd n) (h4 : 4 ∣ sn) (hlt : 2 * n < sn) :
    (sn - 2 * n) % 4 = 2 := by
  rcases hodd with ⟨k, rfl⟩; rcases h4 with ⟨m, rfl⟩; omega

lemma lt_div4_of_mul8 {w d p : ℕ} (hd : 8 ≤ d) (hlt : d * p < 2 * w) : 4 * p < w := by
  have h1 : 8 * p ≤ d * p := Nat.mul_le_mul_right p hd; omega

lemma covBad_of_w7_e3_3 {n e11 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT)
    (he11 : 1 ≤ e11) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_lo : 63 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BAD2079 (3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7) U7 ∧
      83 * (3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  set w3 := 3 ^ 3 * 7 * 11 ^ e11
  set U3 := 11 ^ (e11 - 1) * 1734
  have hcov3 : CovBad BAD2079 w3 U3 := covBad_lift_2079_e11 e11 he11
  have hw3_pos : 0 < w3 := Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (pow_pos (by decide) e11)
  have hU3_ge : 1734 ≤ U3 := Nat.le_mul_of_pos_left 1734 (pow_pos (by decide) _)
  have hrat3 : 83 * w3 ≤ 100 * U3 := by
    have hbase : 83 * 2079 ≤ 100 * 1734 := by norm_num
    have h1 := Nat.mul_le_mul_left (11 ^ (e11 - 1)) hbase
    have hm : 11 ^ (e11 - 1) * 2079 = w3 := by
      have hpow : 11 ^ (e11 - 1) * 11 ^ 1 = 11 ^ e11 := by rw [← pow_add, Nat.sub_add_cancel he11]
      calc 11 ^ (e11 - 1) * 2079 = 3 ^ 3 * 7 * (11 ^ (e11 - 1) * 11 ^ 1) := by ring
        _ = 3 ^ 3 * 7 * 11 ^ e11 := by rw [hpow]
    have hl : 11 ^ (e11 - 1) * (83 * 2079) = 83 * w3 := by rw [← hm]; ring
    have hr : 11 ^ (e11 - 1) * (100 * 1734) = 100 * U3 := by dsimp only [U3]; ring
    linarith only [h1, hl, hr]
  have hcov4 := covBad_lift_new_prime_pow (by decide : Nat.Prime 19) hw3_pos
    (coprime_3e_7_11e_gt11 3 e11 (by decide) (by decide)) hcov3 bad_le_2079 bad_run_2079
    (by linarith only [hU3_ge] : (2 + 1) * 19 + 26 ≤ U3) e4
  set w4 := w3 * 19 ^ e4; set U4 := 19 ^ e4 * U3
  have hw4_pos : 0 < w4 := Nat.mul_pos hw3_pos (pow_pos (by decide) e4)
  have h4p : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
  have hU4_ge : 19 * 1734 ≤ U4 := Nat.mul_le_mul h4p hU3_ge
  have hrat4 : 83 * w4 ≤ 100 * U4 := by
    have h1 := Nat.mul_le_mul_left (19 ^ e4) hrat3
    linarith only [h1, show 19 ^ e4 * (83 * w3) = 83 * w4 by dsimp [w4]; ring,
      show 19 ^ e4 * (100 * U3) = 100 * U4 by dsimp [U4]; ring]
  have hcop45p : Nat.Coprime w4 61 :=
    Nat.Coprime.mul_left (coprime_3e_7_11e_gt11 3 e11 (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
  have hcov5 := covBad_lift_new_prime_pow (by decide : Nat.Prime 61) hw4_pos hcop45p hcov4
    bad_le_2079 bad_run_2079 (by linarith only [hU4_ge] : (2 + 1) * 61 + 26 ≤ U4) e5
  set w5 := w4 * 61 ^ e5; set U5 := 61 ^ e5 * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) e5)
  have hrat5 : 83 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (61 ^ e5) hrat4
    linarith only [h1, show 61 ^ e5 * (83 * w4) = 83 * w5 by dsimp [w5]; ring,
      show 61 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have h5p : 61 ≤ 61 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 61
  have hw5_ge : 2409561 ≤ w5 := by
    have h11p : 11 ≤ 11 ^ e11 := Nat.le_self_pow (Nat.ne_of_gt he11) 11
    have h1 : 3 ^ 3 * 7 * 11 * 19 * 61 ≤ w5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 3 * 7) h11p) h4p) h5p
    rw [show 2409561 = 3 ^ 3 * 7 * 11 * 19 * 61 by norm_num]; exact h1
  have hU5_ge : 2009706 ≤ U5 := by
    rw [show 2009706 = 61 * (19 * 1734) by norm_num]; exact Nat.mul_le_mul h5p hU4_ge
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_p5 3 e11 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_p5 3 e11 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 75500 := by
    by_contra hge; have hge' : 75500 ≤ p6 := not_lt.mp hge
    have h1 : 75500 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 75500 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 75500 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 2409561 * 75500 * 75500 * 75500 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le_2079 bad_run_2079 (by linarith only [hp6_lt, hU5_ge]) e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 83 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (83 * w5) = 83 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 151802343 ≤ w6 := by
    rw [show 151802343 = 2409561 * 63 by norm_num]
    exact Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
  have hp7_lt : p7 < 2570000 := by
    by_contra hge; have hge' : 2570000 ≤ p7 := not_lt.mp hge
    have h1 : 2570000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 2570000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 151802343 * 2570000 * 2570000 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_2079 bad_run_2079 (by linarith only [hw6_ge, hrat6, hp7_lt]) e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 83 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (83 * w6) = 83 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  exact ⟨U7, hcov7, hrat7⟩

lemma covBad_of_w7_e3_ge4 {n e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT)
    (he3 : 4 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_lo : 63 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    ∃ U7, CovBad BAD2079 (3 ^ e3 * 7 * 11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7) U7 ∧
      83 * (3 ^ e3 * 7 * 11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7) ≤ 100 * U7 := by
  set w3 := 3 ^ e3 * 7 * 11
  set U3 := 3 ^ (e3 - 3) * 1734
  have hcov3 : CovBad BAD2079 w3 U3 := covBad_lift_2079_e3 e3 he3
  have hw3_pos : 0 < w3 := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e3) (by decide)) (by decide)
  have h3_ge : 3 ≤ 3 ^ (e3 - 3) := by
    have : 3 ^ 1 ≤ 3 ^ (e3 - 3) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    simpa using this
  have hU3_ge : 3 * 1734 ≤ U3 := Nat.mul_le_mul_right 1734 h3_ge
  have hrat3 : 83 * w3 ≤ 100 * U3 := by
    have hbase : 83 * 2079 ≤ 100 * 1734 := by norm_num
    have h1 := Nat.mul_le_mul_left (3 ^ (e3 - 3)) hbase
    have hm : 3 ^ (e3 - 3) * 2079 = w3 := by
      have hpow : 3 ^ (e3 - 3) * 3 ^ 3 = 3 ^ e3 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc 3 ^ (e3 - 3) * 2079 = (3 ^ (e3 - 3) * 3 ^ 3) * 7 * 11 := by ring
        _ = 3 ^ e3 * 7 * 11 := by rw [hpow]
    have hl : 3 ^ (e3 - 3) * (83 * 2079) = 83 * w3 := by rw [← hm]; ring
    have hr : 3 ^ (e3 - 3) * (100 * 1734) = 100 * U3 := by dsimp only [U3]; ring
    linarith only [h1, hl, hr]
  have hcov4 := covBad_lift_new_prime_pow (by decide : Nat.Prime 19) hw3_pos
    (by simpa [pow_one] using coprime_3e_7_11e_gt11 e3 1 (by decide) (by decide)) hcov3 bad_le_2079 bad_run_2079
    (by linarith only [hU3_ge] : (2 + 1) * 19 + 26 ≤ U3) e4
  set w4 := w3 * 19 ^ e4; set U4 := 19 ^ e4 * U3
  have hw4_pos : 0 < w4 := Nat.mul_pos hw3_pos (pow_pos (by decide) e4)
  have h4p : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
  have hU4_ge : 19 * (3 * 1734) ≤ U4 := Nat.mul_le_mul h4p hU3_ge
  have hrat4 : 83 * w4 ≤ 100 * U4 := by
    have h1 := Nat.mul_le_mul_left (19 ^ e4) hrat3
    linarith only [h1, show 19 ^ e4 * (83 * w3) = 83 * w4 by dsimp [w4]; ring,
      show 19 ^ e4 * (100 * U3) = 100 * U4 by dsimp [U4]; ring]
  have hcop45p : Nat.Coprime w4 61 :=
    Nat.Coprime.mul_left (by simpa [pow_one] using coprime_3e_7_11e_gt11 e3 1 (by decide) (by decide))
      (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))
  have hcov5 := covBad_lift_new_prime_pow (by decide : Nat.Prime 61) hw4_pos hcop45p hcov4
    bad_le_2079 bad_run_2079 (by linarith only [hU4_ge] : (2 + 1) * 61 + 26 ≤ U4) e5
  set w5 := w4 * 61 ^ e5; set U5 := 61 ^ e5 * U4
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos (by decide) e5)
  have hrat5 : 83 * w5 ≤ 100 * U5 := by
    have h1 := Nat.mul_le_mul_left (61 ^ e5) hrat4
    linarith only [h1, show 61 ^ e5 * (83 * w4) = 83 * w5 by dsimp [w5]; ring,
      show 61 ^ e5 * (100 * U4) = 100 * U5 by dsimp [U5]; ring]
  have h5p : 61 ≤ 61 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 61
  have hw5_ge : 7228683 ≤ w5 := by
    have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h1 : 3 ^ 4 * 7 * 11 * 19 * 61 ≤ w5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 h3p)) h4p) h5p
    rw [show 7228683 = 3 ^ 4 * 7 * 11 * 19 * 61 by norm_num]; exact h1
  have hU5_ge : 6029118 ≤ U5 := by
    rw [show 6029118 = 61 * (19 * (3 * 1734)) by norm_num]; exact Nat.mul_le_mul h5p hU4_ge
  set w6 := w5 * p6 ^ e6
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hcop56p : Nat.Coprime w5 p6 := by simpa [pow_one] using coprime_w5_gt_p5 e3 1 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (by simpa [pow_one] using coprime_w5_gt_p5 e3 1 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hp6_lt : p6 < 52000 := by
    by_contra hge; have hge' : 52000 ≤ p6 := not_lt.mp hge
    have h1 : 52000 ≤ p6 ^ e6 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 52000 ≤ p7 ^ e7 := le_trans (by linarith only [hge', hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 52000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h4 : 7228683 * 52000 * 52000 * 52000 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw5_ge h1) h2) h3
    exact absurd (lt_of_le_of_lt h4 hsize) (by norm_num [LIMIT])
  have hcov6 := covBad_lift_new_prime_pow hp6 hw5_pos hcop56p hcov5 bad_le_2079 bad_run_2079 (by linarith only [hp6_lt, hU5_ge]) e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 83 * w6 ≤ 100 * U6 := by
    have h1 := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    linarith only [h1, show p6 ^ e6 * (83 * w5) = 83 * w6 by dsimp [w6]; ring,
      show p6 ^ e6 * (100 * U5) = 100 * U6 by dsimp [U6]; ring]
  have hw6_ge : 455407029 ≤ w6 := by
    rw [show 455407029 = 7228683 * 63 by norm_num]
    exact Nat.mul_le_mul hw5_ge (le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6))
  have hp7_lt : p7 < 1490000 := by
    by_contra hge; have hge' : 1490000 ≤ p7 := not_lt.mp hge
    have h1 : 1490000 ≤ p7 ^ e7 := le_trans hge' (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h2 : 1490000 ≤ p8 ^ e8 := le_trans (by linarith only [hge', hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h3 : 455407029 * 1490000 * 1490000 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h1) h2
    exact absurd (lt_of_le_of_lt h3 hsize) (by norm_num [LIMIT])
  have hcov7 := covBad_lift_new_prime_pow hp7 hw6_pos hcop67p hcov6 bad_le_2079 bad_run_2079 (by linarith only [hw6_ge, hrat6, hp7_lt]) e7
  set U7 := p7 ^ e7 * U6
  have hrat7 : 83 * (w6 * p7 ^ e7) ≤ 100 * U7 := by
    have h1 := Nat.mul_le_mul_left (p7 ^ e7) hrat6
    linarith only [h1, show p7 ^ e7 * (83 * w6) = 83 * (w6 * p7 ^ e7) by ring,
      show p7 ^ e7 * (100 * U6) = 100 * U7 by dsimp [U7]; ring]
  exact ⟨U7, hcov7, hrat7⟩

/- ### Branch 2 helper: `e3 = 3 ∧ 63 ≤ p6 ≤ 103` -/

lemma branch_e3_3 {n e11 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he11 : 1 ≤ e11) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 63 ≤ p6) (hp6_hi : p6 ≤ 103) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  by_cases he11_big : 10 ≤ e11
  · exfalso
    have h11 : 11 ^ 10 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide : 0 < 11) he11_big
    have h4 : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5 : 61 ≤ 61 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 61
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 3 * 7 * 11 ^ 10 * 19 * 61 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 ^ 3 * 7) h11) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he4_big : 9 ≤ e4
  · exfalso
    have h11 : 11 ≤ 11 ^ e11 := Nat.le_self_pow (Nat.ne_of_gt he11) 11
    have h4 : 19 ^ 9 ≤ 19 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 19) he4_big
    have h5 : 61 ≤ 61 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 61
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 3 * 7 * 11 * 19 ^ 9 * 61 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 ^ 3 * 7) h11) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  by_cases he5_big : 7 ≤ e5
  · exfalso
    have h11 : 11 ≤ 11 ^ e11 := Nat.le_self_pow (Nat.ne_of_gt he11) 11
    have h4 : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5 : 61 ^ 7 ≤ 61 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 61) he5_big
    have h6 : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7 : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h8 : 67 ≤ p8 ^ e8 := le_trans (by linarith only [hp6_lo, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 3 ^ 3 * 7 * 11 * 19 * 61 ^ 7 * 63 * 65 * 67 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 ^ 3 * 7) h11) h4) h5) h6) h7) h8
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  set w5 := 3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4 * 61 ^ e5
  set s5 := 320 * powSum 11 e11 * powSum 19 e4 * powSum 61 e5
  set w6 := w5 * p6 ^ e6; set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6; set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (pow_pos (by decide) e11))
      (pow_pos (by decide) e4)) (pow_pos (by decide) e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := coprime_w5_gt_p5 3 e11 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop56 : Nat.Coprime w5 (p6 ^ e6) := hcop56p.pow_right e6
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (coprime_w5_gt_p5 3 e11 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop67 : Nat.Coprime w6 (p7 ^ e7) := hcop67p.pow_right e7
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (coprime_w5_gt_p5 3 e11 e4 e5 hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime (3 ^ 3) 7 := coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide)
    have hc2 : Nat.Coprime (3 ^ 3 * 7) (11 ^ e11) :=
      (Nat.Coprime.mul_left (coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide))).pow_right e11
    have hc3 : Nat.Coprime (3 ^ 3 * 7 * 11 ^ e11) (19 ^ e4) :=
      (coprime_3e_7_11e_gt11 3 e11 (by decide) (by decide)).pow_right e4
    have hc4 : Nat.Coprime (3 ^ 3 * 7 * 11 ^ e11 * 19 ^ e4) (61 ^ e5) :=
      (Nat.Coprime.mul_left (coprime_3e_7_11e_gt11 3 e11 (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e5
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h3 : sigma 1 (3 ^ 3) = 40 := by have := (powSum_eq_sigma Nat.prime_three 3).symm; simpa [powSum] using this
    have h7 : sigma 1 7 = 8 := by have := (powSum_eq_sigma (by decide : Nat.Prime 7) 1).symm; simpa [powSum] using this
    rw [h3, h7, ← powSum_eq_sigma (by decide : Nat.Prime 11),
      ← powSum_eq_sigma (by decide : Nat.Prime 19), ← powSum_eq_sigma (by decide : Nat.Prime 61)]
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
    lt_trans ha (lt_mul_of_one_lt_right (by omega) hb)
  have hdef6 : s6 < 2 * w6 := by
    rw [← hsig6]; exact hdef_of_fac hw6_pos
      (hgt1_mul (hgt1_pow hp7.one_lt he7) (hgt1_pow hp8.one_lt he8)) (by rw [hn_eq]; ring)
  have hdef7 : s7 < 2 * w7 := by
    rw [← hsig7]; exact hdef_of_fac hw7_pos (hgt1_pow hp8.one_lt he8) hn_eq
  have hdef_prev8 : ∀ j, j < e8 → s7 * powSum p8 j < 2 * (w7 * p8 ^ j) := by
    intro j hj
    have hsigj : sigma 1 (w7 * p8 ^ j) = s7 * powSum p8 j := by
      rw [sigma_mul_coprime (hcop78p.pow_right j), hsig7, powSum_eq_sigma hp8]
    rw [← hsigj]
    apply deficient_sigma_lt (hprim (w7 * p8 ^ j) (Nat.mem_properDivisors.mpr ⟨?_, ?_⟩))
    · rw [hn_eq]; exact Nat.mul_dvd_mul_left w7 (Nat.pow_dvd_pow p8 (le_of_lt hj))
    · rw [hn_eq]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp8.one_lt hj) hw7_pos
  have hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
    rwa [hsig_n, hn_eq] at h2n
  have h9_w7 : 9 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨3, by norm_num⟩ _) _) _) _) _) _
  have h3_w7 : 3 ∣ w7 := dvd_trans ⟨3, by norm_num⟩ h9_w7
  have h7_w7 : 7 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left 7 _) _) _) _) _) _
  have h11_w7 : 11 ∣ w7 := by
    have hd : 11 ∣ 11 ^ e11 := dvd_pow_self 11 (Nat.ne_of_gt he11)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hd _) _) _) _) _
  have h19_w7 : 19 ∣ w7 := by
    have hd : 19 ∣ 19 ^ e4 := dvd_pow_self 19 (Nat.ne_of_gt he4)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _
  have h61_w7 : 61 ∣ w7 := by
    have hd : 61 ∣ 61 ^ e5 := dvd_pow_self 61 (Nat.ne_of_gt he5)
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _
  have hodd_w7 : Odd w7 := by
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by linarith only [hp6_lo])
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp6_lo, hp67])
    dsimp only [w7, w6, w5]
    exact (((((((by decide : Odd (3 ^ 3)).mul (by decide)).mul ((by decide : Odd 11).pow)).mul
      ((by decide : Odd 19).pow)).mul ((by decide : Odd 61).pow)).mul hp6_odd.pow).mul hp7_odd.pow)
  have hodd_n : Odd n := by
    have hp8_odd : Odd p8 := hp8.odd_of_ne_two (by linarith only [hp6_lo, hp67, hp78])
    rw [hn_eq]; exact hodd_w7.mul hp8_odd.pow
  have h4_s7 : 4 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left ⟨80, by norm_num⟩ _) _) _) _) _
  have hd7_ge8 : 8 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hd7_cases : 2 * w7 - s7 = 2 ∨ 2 * w7 - s7 = 6 := d7_cases_of_le7 hodd_w7 h4_s7 hdef7 hlt
    have hnot_dvd : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ s7 := by
      intro q hqw hq2 hq6 hqs
      have hqd : q ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right hqw 2) hqs
      rcases hd7_cases with h2 | h6
      · rw [h2] at hqd; exact hq2 hqd
      · rw [h6] at hqd; exact hq6 hqd
    have hchk := check_all_triples hsize hp6 hp7 hp8 he11 he4 he5 he11_big he4_big he5_big
      hp6_lo hp6_hi hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef6 hdef7 hab_raw
      (hnot_dvd h9_w7 (by decide) (by decide))
      (hnot_dvd h7_w7 (by decide) (by decide))
      (hnot_dvd h11_w7 (by decide) (by decide))
      (hnot_dvd h19_w7 (by decide) (by decide))
      (hnot_dvd h61_w7 (by decide) (by decide))
    exact hlt (checkW7_d7_ge8 hdef7 hchk)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7_e3_3 hsize he11 he4 he5 hp6 hp7 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 9867152295 ≤ w7 := by
    have h11p : 11 ≤ 11 ^ e11 := Nat.le_self_pow (Nat.ne_of_gt he11) 11
    have h4p : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5p : 61 ≤ 61 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 61
    have h6p : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    rw [show 9867152295 = 3 ^ 3 * 7 * 11 * 19 * 61 * 63 * 65 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 ^ 3 * 7) h11p) h4p) h5p) h6p) h7p
  have hrat7' : 83 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (2 + 1) * p8 + 26 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le_2079 bad_run_2079 hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 83 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (83 * w7) = 83 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp6_lo, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD2079 := by
    intro hmem
    have hE_eq : E = s7 * powSum p8 e8 - 2 * (w7 * p8 ^ e8) := by dsimp only [E]; rw [hsig_n, hn_eq]
    have h4_sn : 4 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h4_s7 _
    have hE_mod4 : E % 4 = 2 := excess_mod4_of_odd hodd_n h4_sn (by rw [hsig_n, hn_eq]; exact hab_raw)
    have hE_cases : E = 2 ∨ E = 6 ∨ E = 26 := by
      simp only [BAD2079, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h
      · exact Or.inl h
      · rw [h] at hE_mod4; exact absurd hE_mod4 (by decide)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hnot_sn : ∀ {q : ℕ}, q ∣ w7 → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ 26 → ¬ q ∣ s7 * powSum p8 e8 := by
      intro q hqw hq2 hq6 hq26 hqs
      have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left hqw _
      have hqE : q ∣ E := by rw [hE_eq, ← hn_eq]; exact Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
      rcases hE_cases with h2 | h6 | h26
      · rw [h2] at hqE; exact hq2 hqE
      · rw [h6] at hqE; exact hq6 hqE
      · rw [h26] at hqE; exact hq26 hqE
    have hnot9_sn := hnot_sn h9_w7 (by decide) (by decide) (by decide)
    have hnot7_sn := hnot_sn h7_w7 (by decide) (by decide) (by decide)
    have hnot11_sn := hnot_sn h11_w7 (by decide) (by decide) (by decide)
    have hnot19_sn := hnot_sn h19_w7 (by decide) (by decide) (by decide)
    have hnot61_sn := hnot_sn h61_w7 (by decide) (by decide) (by decide)
    have hchk := check_all_triples hsize hp6 hp7 hp8 he11 he4 he5 he11_big he4_big he5_big
      hp6_lo hp6_hi hp67 hp78 he6 he7 he8 rfl rfl hn_eq hdef6 hdef7 hab_raw
      (fun h => hnot9_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot7_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot11_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot19_sn (dvd_mul_of_dvd_left h _))
      (fun h => hnot61_sn (dvd_mul_of_dvd_left h _))
    have hs7_26 : 26 < s7 := by
      have hpos : 1 ≤ powSum 11 e11 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 11 e11) (powSum_pos 19 e4))
          (powSum_pos 61 e5)) (powSum_pos p6 e6)) (powSum_pos p7 e7)
      have hmul : s7 = 320 * (powSum 11 e11 * powSum 19 e4 * powSum 61 e5 * powSum p6 e6 * powSum p7 e7) := by
        dsimp only [s7, s6, s5]; ring
      linarith only [hpos, hmul]
    rw [hE_eq] at hE_cases
    exact checkW7_elim_sound hp8 (by linarith only [hp78]) (by linarith only [hp6_lo, hp67, hp78]) he8 hs7_26 hdef7 (hn_eq ▸ hsize) hab_raw hdef_prev8
      h3_w7 hnot9_sn hchk hE_cases
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

/- ### Branch 5 helper: `e3 ∈ {4, 5} ∧ e11 = 1` (pure algebra, 0 kernel leaves!) -/

lemma branch_e3_45 {n e3 e4 e5 p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hab_n : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he3_45 : e3 = 4 ∨ e3 = 5) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hp6_lo : 63 ≤ p6) (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 ^ e4 * 61 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :
    n.Pseudoperfect := by
  have he3 : 4 ≤ e3 := by rcases he3_45 with rfl | rfl <;> decide
  set w5 := 3 ^ e3 * 7 * 11 * 19 ^ e4 * 61 ^ e5
  set s5 := powSum 3 e3 * 96 * powSum 19 e4 * powSum 61 e5
  set w6 := w5 * p6 ^ e6; set w7 := w6 * p7 ^ e7
  set s6 := s5 * powSum p6 e6; set s7 := s6 * powSum p7 e7
  have hw5_pos : 0 < w5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e3) (by decide)) (by decide))
      (pow_pos (by decide) e4)) (pow_pos (by decide) e5)
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hw7_pos : 0 < w7 := Nat.mul_pos hw6_pos (pow_pos hp7.pos e7)
  have hcop56p : Nat.Coprime w5 p6 := by simpa [pow_one] using coprime_w5_gt_p5 e3 1 e4 e5 hp6 (by linarith only [hp6_lo])
  have hcop67p : Nat.Coprime w6 p7 :=
    Nat.Coprime.mul_left (by simpa [pow_one] using coprime_w5_gt_p5 e3 1 e4 e5 hp7 (by linarith only [hp6_lo, hp67]))
      (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))
  have hcop78p : Nat.Coprime w7 p8 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (by simpa [pow_one] using coprime_w5_gt_p5 e3 1 e4 e5 hp8 (by linarith only [hp6_lo, hp67, hp78]))
      (coprime_pow_prime_of_lt hp6 hp8 (by linarith only [hp67, hp78])))
      (coprime_pow_prime_of_lt hp7 hp8 (by linarith only [hp78]))
  have hcop78 : Nat.Coprime w7 (p8 ^ e8) := hcop78p.pow_right e8
  have hsig5 : sigma 1 w5 = s5 := by
    have hc1 : Nat.Coprime (3 ^ e3) 7 := coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide)
    have hc2 : Nat.Coprime (3 ^ e3 * 7) 11 :=
      Nat.Coprime.mul_left (coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide))
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide))
    have hc3 : Nat.Coprime (3 ^ e3 * 7 * 11) (19 ^ e4) :=
      Nat.Coprime.pow_right e4 (by simpa [pow_one] using coprime_3e_7_11e_gt11 e3 1 (by decide) (by decide))
    have hc4 : Nat.Coprime (3 ^ e3 * 7 * 11 * 19 ^ e4) (61 ^ e5) :=
      (Nat.Coprime.mul_left (by simpa [pow_one] using coprime_3e_7_11e_gt11 e3 1 (by decide) (by decide))
        (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right e5
    dsimp only [w5, s5]
    rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
    have h7 : sigma 1 7 = 8 := by have := (powSum_eq_sigma (by decide : Nat.Prime 7) 1).symm; simpa [powSum] using this
    have h11 : sigma 1 11 = 12 := by have := (powSum_eq_sigma (by decide : Nat.Prime 11) 1).symm; simpa [powSum] using this
    rw [← powSum_eq_sigma Nat.prime_three, h7, h11,
      ← powSum_eq_sigma (by decide : Nat.Prime 19), ← powSum_eq_sigma (by decide : Nat.Prime 61)]
    ring
  have hsig6 : sigma 1 w6 = s6 := by dsimp only [w6, s6]; rw [sigma_mul_coprime (hcop56p.pow_right e6), hsig5, powSum_eq_sigma hp6]
  have hsig7 : sigma 1 w7 = s7 := by dsimp only [w7, s7]; rw [sigma_mul_coprime (hcop67p.pow_right e7), hsig6, powSum_eq_sigma hp7]
  have hsig_n : sigma 1 n = s7 * powSum p8 e8 := by rw [hn_eq, sigma_mul_coprime hcop78, hsig7, powSum_eq_sigma hp8]
  have hdef7 : s7 < 2 * w7 := by
    rw [← hsig7]
    apply deficient_sigma_lt (hprim w7 (Nat.mem_properDivisors.mpr ⟨⟨p8 ^ e8, hn_eq⟩, ?_⟩))
    have hp8_gt1 : 1 < p8 ^ e8 := lt_of_lt_of_le hp8.one_lt (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    rw [hn_eq]; exact lt_mul_of_one_lt_right hw7_pos hp8_gt1
  have hab_raw : 2 * (w7 * p8 ^ e8) < s7 * powSum p8 e8 := by
    have h2n : 2 * n < sigma 1 n := by
      have h := hab_n; unfold Nat.Abundant at h
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
    rwa [hsig_n, hn_eq] at h2n
  have hodd_w7 : Odd w7 := by
    have hp6_odd : Odd p6 := hp6.odd_of_ne_two (by linarith only [hp6_lo])
    have hp7_odd : Odd p7 := hp7.odd_of_ne_two (by linarith only [hp6_lo, hp67])
    dsimp only [w7, w6, w5]
    exact (((((((by decide : Odd 3).pow).mul (by decide)).mul (by decide)).mul
      ((by decide : Odd 19).pow)).mul ((by decide : Odd 61).pow)).mul hp6_odd.pow).mul hp7_odd.pow
  have h4_s7 : 4 ∣ s7 := by
    dsimp only [s7, s6, s5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ⟨24, by norm_num⟩ _) _) _) _) _
  have h7_w7 : 7 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left 7 _) _) _) _) _) _
  have h11_w7 : 11 ∣ w7 := by
    dsimp only [w7, w6, w5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left 11 _) _) _) _) _
  have hd7_ge8 : 8 ≤ 2 * w7 - s7 := by
    by_contra hlt
    have hd7_cases : 2 * w7 - s7 = 2 ∨ 2 * w7 - s7 = 6 := d7_cases_of_le7 hodd_w7 h4_s7 hdef7 hlt
    rcases he3_45 with rfl | rfl
    · have h11_s : 11 ∣ s7 := by
        dsimp only [s7, s6, s5]
        have h11_3 : 11 ∣ powSum 3 4 := ⟨11, by simp only [powSum]⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left h11_3 _) _) _) _) _
      have h11_d : 11 ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right h11_w7 2) h11_s
      rcases hd7_cases with h2 | h6
      · rw [h2] at h11_d; exact absurd h11_d (by decide)
      · rw [h6] at h11_d; exact absurd h11_d (by decide)
    · have h7_s : 7 ∣ s7 := by
        dsimp only [s7, s6, s5]
        have h7_3 : 7 ∣ powSum 3 5 := ⟨52, by simp only [powSum]⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left h7_3 _) _) _) _) _
      have h7_d : 7 ∣ 2 * w7 - s7 := Nat.dvd_sub (dvd_mul_of_dvd_right h7_w7 2) h7_s
      rcases hd7_cases with h2 | h6
      · rw [h2] at h7_d; exact absurd h7_d (by decide)
      · rw [h6] at h7_d; exact absurd h7_d (by decide)
  obtain ⟨U7, hcov7, hrat7⟩ := covBad_of_w7_e3_ge4 hsize he3 he4 he5 hp6 hp7 hp6_lo hp67 hp78 he6 he7 he8 hn_eq
  have hp8_mul : 4 * p8 < w7 := lt_div4_of_mul8 hd7_ge8 (d7_mul_p8_lt hp8.one_lt hdef7 hab_raw)
  have hw7_ge : 29601456885 ≤ w7 := by
    have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
    have h4p : 19 ≤ 19 ^ e4 := Nat.le_self_pow (Nat.ne_of_gt he4) 19
    have h5p : 61 ≤ 61 ^ e5 := Nat.le_self_pow (Nat.ne_of_gt he5) 61
    have h6p : 63 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h7p : 65 ≤ p7 ^ e7 := le_trans (by linarith only [hp6_lo, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    rw [show 29601456885 = 3 ^ 4 * 7 * 11 * 19 * 61 * 63 * 65 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 h3p)) h4p) h5p) h6p) h7p
  have hrat7' : 83 * w7 ≤ 100 * U7 := hrat7
  have hstep8 : (2 + 1) * p8 + 26 ≤ U7 := by linarith only [hp8_mul, hw7_ge, hrat7']
  have hcov_n := covBad_lift_new_prime_pow hp8 hw7_pos hcop78p hcov7 bad_le_2079 bad_run_2079 hstep8 e8
  rw [← hn_eq] at hcov_n
  set Un := p8 ^ e8 * U7
  have hrat_n : 83 * n ≤ 100 * Un := by
    have h1 := Nat.mul_le_mul_left (p8 ^ e8) hrat7'
    rw [hn_eq]
    linarith only [h1, show p8 ^ e8 * (83 * w7) = 83 * (w7 * p8 ^ e8) by ring,
      show p8 ^ e8 * (100 * U7) = 100 * Un by dsimp [Un]; ring]
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp8 (by linarith only [hp6_lo, hp67, hp78]) he8 (by rwa [hsig7]) hcop78
    rwa [← hn_eq] at this
  have hE_not_bad : E ∉ BAD2079 := by
    intro hmem
    simp only [BAD2079, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases he3_45 with rfl | rfl
    · have h11_n : 11 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left h11_w7 _
      have h11_sn : 11 ∣ sigma 1 n := by
        rw [hsig_n]; dsimp only [s7, s6, s5]
        have h11_3 : 11 ∣ powSum 3 4 := ⟨11, by simp only [powSum]⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h11_3 _) _) _) _) _) _
      have h11_E : 11 ∣ E := Nat.dvd_sub h11_sn (dvd_mul_of_dvd_right h11_n 2)
      rcases hmem with h | h | h | h <;> (rw [h] at h11_E; exact absurd h11_E (by decide))
    · have h7_n : 7 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left h7_w7 _
      have h7_sn : 7 ∣ sigma 1 n := by
        rw [hsig_n]; dsimp only [s7, s6, s5]
        have h7_3 : 7 ∣ powSum 3 5 := ⟨52, by simp only [powSum]⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h7_3 _) _) _) _) _) _
      have h7_E : 7 ∣ E := Nat.dvd_sub h7_sn (dvd_mul_of_dvd_right h7_n 2)
      rcases hmem with h | h | h | h <;> (rw [h] at h7_E; exact absurd h7_E (by decide))
  obtain ⟨T, hT_sub, hT_sum⟩ := hcov_n E ⟨by linarith only [h9E, hrat_n], hE_not_bad⟩
  exact pseudoperfect_of_excess_subset hab_n hT_sub hT_sum

/- ### Branch 4 helper: `e3 = 6 ∧ e11 = 1 ∧ e4 = 1 ∧ e5 = 1` (pure algebra size kill!) -/

lemma branch_e3_6_ones {n p6 e6 p7 e7 p8 e8 : ℕ}
    (hsize : n < LIMIT) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp67 : p6 + 2 ≤ p7) (hp78 : p7 + 2 ≤ p8)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 65058147 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hdef6 : 130110720 * powSum p6 e6 < 2 * (65058147 * p6 ^ e6))
    (hdef7 : 130110720 * powSum p6 e6 * powSum p7 e7 < 2 * (65058147 * p6 ^ e6 * p7 ^ e7)) :
    False := by
  have hp6_lo : 23343 ≤ p6 := by
    have hlt := deficient_lower_p hp6.pos he6 (by norm_num : 130110720 < 2 * 65058147) hdef6
    omega
  have hp6_hi : p6 ≤ 24869 := by
    by_contra hgt
    have hge : 24870 ≤ p6 := by omega
    have h1 : 24870 ≤ p6 ^ e6 := le_trans hge (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
    have h2 : 24870 ≤ p7 ^ e7 := le_trans (by linarith only [hge, hp67]) (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
    have h3 : 24870 ≤ p8 ^ e8 := le_trans (by linarith only [hge, hp67, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have hbig : 65058147 * 24870 * 24870 * 24870 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 65058147 h1) h2) h3
    exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])
  have hmono6 : (p6 + 1) * p6 ^ e6 ≤ powSum p6 e6 * p6 := by
    have h := powSum_ratio_mono (p := p6) he6
    simpa [pow_one, powSum] using h
  have hdl7 : 130110720 * powSum p6 e6 < (2 * (65058147 * p6 ^ e6) - 130110720 * powSum p6 e6) * p7 :=
    deficient_lower_p hp7.pos he7 hdef6 hdef7
  have hmul_p6 : 130110720 * (p6 + 1) * p6 ^ e6 < (5574 * p6 - 130110720) * p7 * p6 ^ e6 := by
    have h1 : 130110720 * ((p6 + 1) * p6 ^ e6) ≤ 130110720 * (powSum p6 e6 * p6) :=
      Nat.mul_le_mul_left 130110720 hmono6
    have h2 : (130110720 * powSum p6 e6) * p6 < ((2 * (65058147 * p6 ^ e6) - 130110720 * powSum p6 e6) * p7) * p6 :=
      Nat.mul_lt_mul_of_pos_right hdl7 hp6.pos
    have h3 : (2 * (65058147 * p6 ^ e6) - 130110720 * powSum p6 e6) * p6 ≤ (5574 * p6 - 130110720) * p6 ^ e6 := by
      have ha : 130110720 * (p6 + 1) * p6 ^ e6 ≤ 130110720 * powSum p6 e6 * p6 := by linarith only [h1]
      have hb : 2 * (65058147 * p6 ^ e6) * p6 = (5574 * p6 + 130110720 * p6) * p6 ^ e6 := by ring
      have hc : (2 * (65058147 * p6 ^ e6) - 130110720 * powSum p6 e6) * p6 + 130110720 * powSum p6 e6 * p6 =
          2 * (65058147 * p6 ^ e6) * p6 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef6)]
      have hd : (5574 * p6 - 130110720) * p6 ^ e6 + 130110720 * (p6 + 1) * p6 ^ e6 =
          (5574 * p6 + 130110720 * p6) * p6 ^ e6 := by
        have hge : 130110720 ≤ 5574 * p6 := by omega
        calc (5574 * p6 - 130110720) * p6 ^ e6 + 130110720 * (p6 + 1) * p6 ^ e6
            = ((5574 * p6 - 130110720 + 130110720) + 130110720 * p6) * p6 ^ e6 := by ring
          _ = (5574 * p6 + 130110720 * p6) * p6 ^ e6 := by rw [Nat.sub_add_cancel hge]
      omega
    have h4 : ((2 * (65058147 * p6 ^ e6) - 130110720 * powSum p6 e6) * p6) * p7 ≤ ((5574 * p6 - 130110720) * p6 ^ e6) * p7 :=
      Nat.mul_le_mul_right p7 h3
    have hr1 : ((2 * (65058147 * p6 ^ e6) - 130110720 * powSum p6 e6) * p7) * p6 =
        ((2 * (65058147 * p6 ^ e6) - 130110720 * powSum p6 e6) * p6) * p7 := by ring
    have hr2 : ((5574 * p6 - 130110720) * p6 ^ e6) * p7 = (5574 * p6 - 130110720) * p7 * p6 ^ e6 := by ring
    linarith only [h1, h2, h4, hr1, hr2]
  have hcancel : 130110720 * (p6 + 1) < (5574 * p6 - 130110720) * p7 :=
    lt_of_mul_lt_mul_right hmul_p6 (Nat.zero_le _)
  have hp7_lo : 356949 ≤ p7 := by
    by_contra hlt
    have hle : p7 ≤ 356948 := by omega
    have h1 : 130110720 * 23344 ≤ 130110720 * (p6 + 1) := Nat.mul_le_mul_left 130110720 (by omega)
    have h2 : (5574 * p6 - 130110720) * p7 ≤ (5574 * 24869 - 130110720) * 356948 :=
      Nat.mul_le_mul (by omega) hle
    omega
  have h6 : 23343 ≤ p6 ^ e6 := le_trans hp6_lo (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
  have h7 : 356949 ≤ p7 ^ e7 := le_trans hp7_lo (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
  have h8 : 356949 ≤ p8 ^ e8 := le_trans (by linarith only [hp7_lo, hp78]) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
  have hbig : 65058147 * 23343 * 356949 * 356949 ≤ n := by
    rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 65058147 h6) h7) h8
  exact absurd (lt_of_le_of_lt hbig hsize) (by norm_num [LIMIT])

/- ## Section 6: Main connective proof for `H1_61_conn` -/

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hH2 xs ys ⟨hxs, hys_fold, hys_len⟩ hpc n hsize hweird hprim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨x1, xs1, ⟨hx1_pr, hx1p, hx1_le, _⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨x2, xs2, ⟨hx2_pr, hx2p, hx2_le, hx2e⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨x3, xs3, ⟨hx3_pr, hx3p, hx3_le, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨x4, xs4, ⟨hx4_pr, hx4p, hx4_le, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨x5, xs5, ⟨hx5_pr, hx5p, hx5_le, _⟩, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  have he2 : x2.2 = 1 := (hx2e rfl).symm
  dsimp only at hx1_le hx3_le hx4_le hx5_le
  rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩⟩
  · simp at hys_len
  · simp at hys_len
  · simp at hys_len
  · dsimp only [List.foldr] at hys_fold
    rcases hys_fold with ⟨hp6_lo, hp6_gt2, hp6, hp6_odd, he6, hp67, hp7_gt2, hp7, hp7_odd, he7, hp78, hp8_gt2, hp8, hp8_odd, he8, _⟩
    have hn_eq : n = 3 ^ x1.2 * 7 * 11 ^ x3.2 * 19 ^ x4.2 * 61 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, ← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, he2]
      ring
    by_cases he3_3 : x1.2 = 3
    · by_cases hp6_105 : 105 ≤ p6
      · apply hH2 [x1, x2, x3, x4, x5] [(p6, e6), (p7, e7), (p8, e8)]
        · refine ⟨?_, ?_, rfl⟩
          · refine List.Forall₂.cons ⟨hx1_pr, hx1p, hx1_le, fun _ => he3_3.symm⟩ ?_
            refine List.Forall₂.cons ⟨hx2_pr, hx2p, hx2_le, hx2e⟩ ?_
            refine List.Forall₂.cons ⟨hx3_pr, hx3p, hx3_le, fun h => Bool.false_ne_true h |>.elim⟩ ?_
            refine List.Forall₂.cons ⟨hx4_pr, hx4p, hx4_le, fun h => Bool.false_ne_true h |>.elim⟩ ?_
            exact List.Forall₂.cons ⟨hx5_pr, hx5p, hx5_le, fun h => Bool.false_ne_true h |>.elim⟩ List.Forall₂.nil
          · exact ⟨hp6_105, hp6_gt2, hp6, hp6_odd, he6, hp67, hp7_gt2, hp7, hp7_odd, he7, hp78, hp8_gt2, hp8, hp8_odd, he8, trivial⟩
        · exact hpc
        · exact hsize
        · exact hweird
        · exact hprim
      · have hp6_hi : p6 ≤ 103 := by rcases hp6_odd with ⟨k, hk⟩; omega
        rw [he3_3] at hn_eq
        exact hweird.2 (branch_e3_3 hsize hweird.1 hprim hx3_le hx4_le hx5_le hp6 hp7 hp8 hp6_lo hp6_hi hp67 hp78 he6 he7 he8 hn_eq)
    · have he3_ge4 : 4 ≤ x1.2 := by omega
      -- Compute sigma 1 w5 and show w5 is deficient (proper divisor of n)
      set w5 := 3 ^ x1.2 * 7 * 11 ^ x3.2 * 19 ^ x4.2 * 61 ^ x5.2
      set s5 := powSum 3 x1.2 * 8 * powSum 11 x3.2 * powSum 19 x4.2 * powSum 61 x5.2
      have hw5_pos : 0 < w5 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (by decide))
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)
      have hsig5 : sigma 1 w5 = s5 := by
        have hc1 : Nat.Coprime (3 ^ x1.2) 7 := coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide)
        have hc2 : Nat.Coprime (3 ^ x1.2 * 7) (11 ^ x3.2) :=
          (Nat.Coprime.mul_left (coprime_pow_prime_of_lt Nat.prime_three (by decide) (by decide))
            ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide))).pow_right _
        have hc3 : Nat.Coprime (3 ^ x1.2 * 7 * 11 ^ x3.2) (19 ^ x4.2) :=
          (coprime_3e_7_11e_gt11 x1.2 x3.2 (by decide) (by decide)).pow_right _
        have hc4 : Nat.Coprime (3 ^ x1.2 * 7 * 11 ^ x3.2 * 19 ^ x4.2) (61 ^ x5.2) :=
          (Nat.Coprime.mul_left (coprime_3e_7_11e_gt11 x1.2 x3.2 (by decide) (by decide))
            (coprime_pow_prime_of_lt (by decide) (by decide) (by decide))).pow_right _
        dsimp only [w5, s5]
        rw [sigma_mul_coprime hc4, sigma_mul_coprime hc3, sigma_mul_coprime hc2, sigma_mul_coprime hc1]
        have h7 : sigma 1 7 = 8 := by have := (powSum_eq_sigma (by decide : Nat.Prime 7) 1).symm; simpa [powSum] using this
        rw [← powSum_eq_sigma Nat.prime_three, h7, ← powSum_eq_sigma (by decide : Nat.Prime 11),
          ← powSum_eq_sigma (by decide : Nat.Prime 19), ← powSum_eq_sigma (by decide : Nat.Prime 61)]
      have hdef5 : s5 < 2 * w5 := by
        rw [← hsig5]
        apply deficient_sigma_lt (hprim w5 (Nat.mem_properDivisors.mpr ⟨⟨p6 ^ e6 * p7 ^ e7 * p8 ^ e8, by rw [hn_eq]; ring⟩, ?_⟩))
        have h1 : 1 < p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          have ha : 1 < p6 ^ e6 := lt_of_lt_of_le hp6.one_lt (Nat.le_self_pow (Nat.ne_of_gt he6) p6)
          have hb : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ hp7.pos
          have hc : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8.pos
          have : p6 ^ e6 * 1 * 1 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hc
          omega
        rw [hn_eq]
        have heq : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 = w5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by ring
        rw [heq]; exact lt_mul_of_one_lt_right hw5_pos h1
      -- Kill e3 ≥ 7
      by_cases he3_ge7 : 7 ≤ x1.2
      · exact not_abundant_of_monotone he3_ge7 hx3_le hx4_le hx5_le (by simp only [powSum]; norm_num) hdef5
      -- Kill e11 ≥ 2 (since e3 ≥ 4)
      by_cases he11_ge2 : 2 ≤ x3.2
      · exact not_abundant_of_monotone he3_ge4 he11_ge2 hx4_le hx5_le (by simp only [powSum]; norm_num) hdef5
      have he11_1 : x3.2 = 1 := by omega
      -- Now e3 ∈ {4, 5, 6} and e11 = 1
      by_cases he3_6 : x1.2 = 6
      · by_cases he4_ge2 : 2 ≤ x4.2
        · exact not_abundant_of_monotone (by omega : 6 ≤ x1.2) hx3_le he4_ge2 hx5_le (by simp only [powSum]; norm_num) hdef5
        by_cases he5_ge2 : 2 ≤ x5.2
        · exact not_abundant_of_monotone (by omega : 6 ≤ x1.2) hx3_le hx4_le he5_ge2 (by simp only [powSum]; norm_num) hdef5
        have he4_1 : x4.2 = 1 := by omega
        have he5_1 : x5.2 = 1 := by omega
        have hw5_val : w5 = 65058147 := by dsimp only [w5]; rw [he3_6, he11_1, he4_1, he5_1]; norm_num
        have hs5_val : s5 = 130110720 := by dsimp only [s5]; rw [he3_6, he11_1, he4_1, he5_1]; simp only [powSum]
        have hcop56 : Nat.Coprime w5 (p6 ^ e6) := (coprime_w5_gt_p5 x1.2 x3.2 x4.2 x5.2 hp6 (by linarith only [hp6_lo])).pow_right e6
        have hcop67 : Nat.Coprime (w5 * p6 ^ e6) (p7 ^ e7) :=
          (Nat.Coprime.mul_left (coprime_w5_gt_p5 x1.2 x3.2 x4.2 x5.2 hp7 (by linarith only [hp6_lo, hp67]))
            (coprime_pow_prime_of_lt hp6 hp7 (by linarith only [hp67]))).pow_right e7
        have hsig6 : sigma 1 (w5 * p6 ^ e6) = s5 * powSum p6 e6 := by rw [sigma_mul_coprime hcop56, hsig5, powSum_eq_sigma hp6]
        have hsig7 : sigma 1 (w5 * p6 ^ e6 * p7 ^ e7) = s5 * powSum p6 e6 * powSum p7 e7 := by
          rw [sigma_mul_coprime hcop67, hsig6, powSum_eq_sigma hp7]
        have hdef6 : 130110720 * powSum p6 e6 < 2 * (65058147 * p6 ^ e6) := by
          rw [← hw5_val, ← hs5_val, ← hsig6]
          apply deficient_sigma_lt (hprim (w5 * p6 ^ e6) (Nat.mem_properDivisors.mpr ⟨⟨p7 ^ e7 * p8 ^ e8, by rw [hn_eq]; ring⟩, ?_⟩))
          have h1 : 1 < p7 ^ e7 * p8 ^ e8 := by
            have ha : 1 < p7 ^ e7 := lt_of_lt_of_le hp7.one_lt (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
            have hb : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8.pos
            have : p7 ^ e7 * 1 ≤ p7 ^ e7 * p8 ^ e8 := Nat.mul_le_mul_left _ hb
            omega
          rw [hn_eq]
          have heq : w5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 = w5 * p6 ^ e6 * (p7 ^ e7 * p8 ^ e8) := by ring
          rw [heq]; exact lt_mul_of_one_lt_right (Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)) h1
        have hdef7 : 130110720 * powSum p6 e6 * powSum p7 e7 < 2 * (65058147 * p6 ^ e6 * p7 ^ e7) := by
          rw [← hw5_val, ← hs5_val, ← hsig7]
          apply deficient_sigma_lt (hprim (w5 * p6 ^ e6 * p7 ^ e7) (Nat.mem_properDivisors.mpr ⟨⟨p8 ^ e8, hn_eq⟩, ?_⟩))
          have h1 : 1 < p8 ^ e8 := lt_of_lt_of_le hp8.one_lt (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
          rw [hn_eq]; exact lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) h1
        have hn_6 : n = 65058147 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by rw [hn_eq, hw5_val]
        exact branch_e3_6_ones hsize hp6 hp7 hp67 hp78 he6 he7 he8 hn_6 hdef6 hdef7
      · have he3_45 : x1.2 = 4 ∨ x1.2 = 5 := by omega
        have hn_45 : n = 3 ^ x1.2 * 7 * 11 * 19 ^ x4.2 * 61 ^ x5.2 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
          rw [hn_eq]; dsimp only [w5]; rw [he11_1, pow_one]
        exact hweird.2 (branch_e3_45 hsize hweird.1 hprim he3_45 hx4_le hx5_le hp6 hp7 hp8 hp6_lo hp67 hp78 he6 he7 he8 hn_45)
  · simp at hys_len

end OMA.OddWeirdBox2079H1_61_conn

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.OddWeirdBox2079H1_61_conn.main
