import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H1.R1.H2`

Proves that every odd primitive abundant number `n < 10^21` with exactly 7 distinct prime
factors of the form `3 * 5^e5 * 7^e7 * p4^e4 * p5^e5' * p6^e6 * p7^e7'` satisfying the `H2`
prime bounds is pseudoperfect.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Mod-4 excess & deficiency structure:** Since `3 ∥ n`, `sigma 1 3 = 4 ∣ sigma 1 n`,
   while `2 * n ≡ 2 (mod 4)`. Hence `E = sigma 1 n - 2 * n` satisfies `E % 4 = 2`, every odd
   deficient multiple `w` with `3 ∥ w` satisfies `(2 * w - sigma 1 w) % 4 = 2`, and `9 * E < n`.
2. **`Cov18` covering-and-lifting framework:** `S18 U x := x ≤ U ∧ x ≠ 2 ∧ x ≠ 14 ∧ x ≠ 17`,
   `Cov18 m U := ∀ x, S18 U x → ∃ T ⊆ m.properDivisors, T.sum id = x`.
   - 20 explicit base `Cov18` certificates (`525`, `3675`, `105 * p4` for `p4 ∈ {11..31}`,
     `735 * p4` for `p4 ∈ {17..47}`, and `105 * 37 * p5` for `p5 ∈ {41, 43}`), all satisfying
     `85 * m ≤ 100 * U`.
   - Same-prime lifting (`cov18_lift_same_prime_pow`) via coprime residue-covering subsets
     `B5 = {1, 3, 7}`, `B7 = {1, 3, 5}`, and `PD(105)`.
   - New-prime lifting (`cov18_lift_new_prime_pow`) whenever `2 * q + 17 ≤ U`.
   - Special `w4 = 1155` branch (`p5 ≤ 1143`) via `Cov3 1155 1146` and `cov3_step_1155`.
3. **Deficiency lower bounds (`ok_h2_d4_d5`):** A fast kernel certificate over all 6,751
   deficient `w4` prefixes proves `w4 ≠ 1155 → 18 ≤ D4` (giving `2 * p5 + 17 ≤ 0.85 * w4 ≤ U4`)
   and `10 ≤ D5` for all `w5` (giving `2 * p6 + 17 ≤ 0.85 * w5 ≤ U5`).
4. **Final prime `p7`:** Either `2 * p7 + 17 ≤ U6` lifts `Cov18` to `n` (covering `E < n / 9`),
   or `2 * p7 + 17 > U6` forces `D6 = 2`, `e7' = 1`, `E = 2 * w6 - 2 - 2 * p7`, covered directly
   by `w6.properDivisors` (if `E ≤ U6`) or `{p7} ∪ T` with `T ⊆ w6.properDivisors` (if `E > U6`).
5. **Small excesses `E ∈ {2, 14}`:** Ruled out when `3 ∣ sigma 1 n` or `5 ∣ sigma 1 n` by
   divisibility, and when `3 ∤ sigma 1 n ∧ 5 ∤ sigma 1 n` by 9 partitioned `decide +kernel`
   certificates (`ok_h2_e214_*`).
-/

namespace OMA.OddWeirdH2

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

/- ## Section 2: `Cov18` / `Cov3` bitmask+greedy certificates and lifting lemmas -/

lemma ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.ble_eq] at h1; omega

lemma blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.blt_eq] at h1; omega

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h1; rw [Nat.beq_eq] at h1; exact h h1

def S18 (U x : ℕ) : Prop := x ≤ U ∧ x ≠ 2 ∧ x ≠ 14 ∧ x ≠ 17

def Cov18 (m U : ℕ) : Prop :=
  ∀ x, S18 U x → ∃ T ⊆ m.properDivisors, T.sum id = x

def Cov18Set (S : Finset ℕ) (U : ℕ) : Prop :=
  ∀ x, S18 U x → ∃ T ⊆ S, T.sum id = x

def Cov3 (m U : ℕ) : Prop :=
  ∀ x, (x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ U)) → ∃ T ⊆ m.properDivisors, T.sum id = x

def Cov3Set (S : Finset ℕ) (U : ℕ) : Prop :=
  ∀ x, (x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ U)) → ∃ T ⊆ S, T.sum id = x

lemma cov18_of_cov3 {m U : ℕ} (h : Cov3 m U) : Cov18 m U := by
  intro x hx
  apply h x
  rcases hx with ⟨hle, h2, _, _⟩
  omega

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

def checkGreedy18 : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, d :: ds => Nat.ble 18 d && Nat.ble (d + 17) cur && checkGreedy18 (cur + d) ds

lemma cov18Set_insert {S : Finset ℕ} {cur d : ℕ} (hcov : Cov18Set S cur)
    (hnd : d ∉ S) (_hd18 : 18 ≤ d) (hstep : d + 17 ≤ cur) :
    Cov18Set (insert d S) (cur + d) := by
  intro x hx
  by_cases hle : x ≤ cur
  · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2.1, hx.2.2.1, hx.2.2.2⟩
    exact ⟨T, hT.trans (Finset.subset_insert d S), hTs⟩
  · have hxd : S18 cur (x - d) := by
      have := hx.1; unfold S18; omega
    obtain ⟨T, hT, hTs⟩ := hcov (x - d) hxd
    have hdT : d ∉ T := fun h => hnd (hT h)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert hdT, hTs]; simp only [id_eq]; omega

lemma checkGreedy18_sound : ∀ (tail : List ℕ) (S : Finset ℕ) (cur : ℕ),
    Cov18Set S cur → tail.Nodup → (∀ d ∈ tail, d ∉ S) →
    checkGreedy18 cur tail = true →
    Cov18Set (S ∪ tail.toFinset) (cur + tail.sum)
  | [], S, cur, hcov, _, _, _ => by simpa using hcov
  | d :: ds, S, cur, hcov, hnd, hdisj, hchk => by
    simp only [checkGreedy18, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨⟨hd18, hstep⟩, hrest⟩ := hchk
    have hnd_p := List.nodup_cons.mp hnd
    have hcov1 := cov18Set_insert hcov (hdisj d (List.mem_cons_self ..)) hd18 hstep
    have hdisj1 : ∀ y ∈ ds, y ∉ insert d S := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyS
      · exact hnd_p.1 hy
      · exact hdisj y (List.mem_cons_of_mem d hy) hyS
    have h2 := checkGreedy18_sound ds (insert d S) (cur + d) hcov1 hnd_p.2 hdisj1 hrest
    have hunion : insert d S ∪ ds.toFinset = S ∪ (d :: ds).toFinset := by
      ext y; simp
    have hsum : cur + d + ds.sum = cur + (d :: ds).sum := by simp [List.sum_cons]; omega
    rw [hunion, hsum] at h2
    exact h2

def checkCov18 (m hi : ℕ) (pref tail : List ℕ) : Bool :=
  let all := pref ++ tail
  isStrictInc all &&
  all.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
  let mask := subsetMask pref
  (List.range (hi + 1)).all (fun x =>
    Nat.beq x 2 || Nat.beq x 14 || Nat.beq x 17 || mask.testBit x) &&
  checkGreedy18 hi tail

lemma cov18_of_check {m hi : ℕ} {pref tail : List ℕ}
    (h : checkCov18 m hi pref tail = true) : Cov18 m (hi + tail.sum) := by
  simp only [checkCov18, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨hinc, hdiv⟩, hmask, hgreedy⟩ := h
  have hnd_all : (pref ++ tail).Nodup := isStrictInc_nodup _ hinc
  have hnd_p := List.nodup_append.mp hnd_all
  have hcov_pref : Cov18Set pref.toFinset hi := by
    intro x hx
    have hxm := hmask x (by have := hx.1; omega)
    have hbit : (subsetMask pref).testBit x = true := by
      rcases hx with ⟨_, h2, h14, h17⟩
      rcases hxm with ((rfl | rfl) | rfl) | hb
      · exact absurd rfl h2
      · exact absurd rfl h14
      · exact absurd rfl h17
      · exact hb
    exact subsetMask_sound pref x hnd_p.1 hbit
  have hdisj : ∀ d ∈ tail, d ∉ pref.toFinset := by
    intro d hd hdp
    exact hnd_p.2.2 d (List.mem_toFinset.mp hdp) d hd rfl
  have hcov_all := checkGreedy18_sound tail pref.toFinset hi hcov_pref hnd_p.2.1 hdisj hgreedy
  intro x hx
  obtain ⟨T, hT, hTs⟩ := hcov_all x hx
  refine ⟨T, hT.trans ?_, hTs⟩
  intro d hd
  have hmem : d ∈ pref ++ tail := by
    simp only [Finset.mem_union, List.mem_toFinset] at hd
    exact List.mem_append.mpr hd
  obtain ⟨hmod, hlt⟩ := hdiv d hmem
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

def checkGreedy3 : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, d :: ds => Nat.ble 3 d && Nat.ble (d + 2) cur && checkGreedy3 (cur + d) ds

lemma cov3Set_insert {S : Finset ℕ} {cur d : ℕ} (hcov : Cov3Set S cur)
    (hnd : d ∉ S) (hd3 : 3 ≤ d) (hstep : d + 2 ≤ cur) :
    Cov3Set (insert d S) (cur + d) := by
  intro x hx
  by_cases hle : x ≤ cur
  · obtain ⟨T, hT, hTs⟩ := hcov x (by rcases hx with rfl | rfl | ⟨h3, _⟩ <;> omega)
    exact ⟨T, hT.trans (Finset.subset_insert d S), hTs⟩
  · have hxd : 3 ≤ x - d ∧ x - d ≤ cur := by
      rcases hx with rfl | rfl | ⟨h3, hhi⟩ <;> omega
    obtain ⟨T, hT, hTs⟩ := hcov (x - d) (Or.inr (Or.inr hxd))
    have hdT : d ∉ T := fun h => hnd (hT h)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert hdT, hTs]; simp only [id_eq]; omega

lemma checkGreedy3_sound : ∀ (tail : List ℕ) (S : Finset ℕ) (cur : ℕ),
    Cov3Set S cur → tail.Nodup → (∀ d ∈ tail, d ∉ S) →
    checkGreedy3 cur tail = true →
    Cov3Set (S ∪ tail.toFinset) (cur + tail.sum)
  | [], S, cur, hcov, _, _, _ => by simpa using hcov
  | d :: ds, S, cur, hcov, hnd, hdisj, hchk => by
    simp only [checkGreedy3, Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨⟨hd3, hstep⟩, hrest⟩ := hchk
    have hnd_p := List.nodup_cons.mp hnd
    have hcov1 := cov3Set_insert hcov (hdisj d (List.mem_cons_self ..)) hd3 hstep
    have hdisj1 : ∀ y ∈ ds, y ∉ insert d S := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyS
      · exact hnd_p.1 hy
      · exact hdisj y (List.mem_cons_of_mem d hy) hyS
    have h2 := checkGreedy3_sound ds (insert d S) (cur + d) hcov1 hnd_p.2 hdisj1 hrest
    have hunion : insert d S ∪ ds.toFinset = S ∪ (d :: ds).toFinset := by
      ext y; simp
    have hsum : cur + d + ds.sum = cur + (d :: ds).sum := by simp [List.sum_cons]; omega
    rw [hunion, hsum] at h2
    exact h2

def checkCov3 (m hi : ℕ) (pref tail : List ℕ) : Bool :=
  let all := pref ++ tail
  Nat.ble 3 hi &&
  isStrictInc all &&
  all.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
  let mask := subsetMask pref
  (List.range (hi + 1)).all (fun x => Nat.beq x 2 || mask.testBit x) &&
  checkGreedy3 hi tail

lemma cov3_of_check {m hi : ℕ} {pref tail : List ℕ}
    (h : checkCov3 m hi pref tail = true) : Cov3 m (hi + tail.sum) := by
  simp only [checkCov3, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hhi3, hinc⟩, hdiv⟩, hmask, hgreedy⟩ := h
  have hnd_all : (pref ++ tail).Nodup := isStrictInc_nodup _ hinc
  have hnd_p := List.nodup_append.mp hnd_all
  have hcov_pref : Cov3Set pref.toFinset hi := by
    intro x hx
    have hxm := hmask x (by rcases hx with rfl | rfl | ⟨_, hle⟩ <;> omega)
    have hbit : (subsetMask pref).testBit x = true := by
      rcases hxm with rfl | hb
      · rcases hx with h0 | h1 | ⟨h3, _⟩ <;> omega
      · exact hb
    exact subsetMask_sound pref x hnd_p.1 hbit
  have hdisj : ∀ d ∈ tail, d ∉ pref.toFinset := by
    intro d hd hdp
    exact hnd_p.2.2 d (List.mem_toFinset.mp hdp) d hd rfl
  have hcov_all := checkGreedy3_sound tail pref.toFinset hi hcov_pref hnd_p.2.1 hdisj hgreedy
  intro x hx
  obtain ⟨T, hT, hTs⟩ := hcov_all x hx
  refine ⟨T, hT.trans ?_, hTs⟩
  intro d hd
  have hmem : d ∈ pref ++ tail := by
    simp only [Finset.mem_union, List.mem_toFinset] at hd
    exact List.mem_append.mpr hd
  obtain ⟨hmod, hlt⟩ := hdiv d hmem
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

/- ### Lifting lemmas for `Cov18` and `Cov3` -/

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

lemma cov18_lift_same_prime_step {m p U MB : ℕ} {BF : Finset ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : Cov18 m U)
    (hBF : ∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b)
    (hmod : ∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)
    (hbound : p * 18 + MB ≤ U + 1) :
    Cov18 (m * p) (p * U) := by
  intro x hx
  by_cases hle : x ≤ U
  · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2.1, hx.2.2.1, hx.2.2.2⟩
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
      have hk_eq : a = k := by
        dsimp [a]; rw [hk, Nat.mul_div_right k hp.pos]
      rw [hk_eq, mul_comm]; exact hk.symm
    have ha_lo : 18 ≤ a := by
      have : p * 18 ≤ p * a := by rw [mul_comm p a]; omega
      exact Nat.le_of_mul_le_mul_left this hp.pos
    have ha_hi : a ≤ U := by
      have : a * p ≤ U * p := by
        have hx1 := hx.1; rw [mul_comm] at hx1; omega
      exact Nat.le_of_mul_le_mul_right this hp.pos
    obtain ⟨T2, hT2, hTs2⟩ := hcov a ⟨ha_hi, by omega, by omega, by omega⟩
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

lemma cov18_lift_same_prime_pow {m p U MB : ℕ} {BF : Finset ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcov : Cov18 m U)
    (hBF : ∀ b ∈ BF, b ∣ m ∧ ¬ p ∣ b)
    (hmod : ∀ r < p, ∃ T ⊆ BF, T.sum id % p = r ∧ T.sum id ≤ MB)
    (hbound : p * 18 + MB ≤ U + 1) :
    ∀ k, Cov18 (m * p ^ k) (p ^ k * U)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov18_lift_same_prime_pow hp hm hcov hBF hmod hbound k
    have hmk : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos k)
    have hBFk : ∀ b ∈ BF, b ∣ m * p ^ k ∧ ¬ p ∣ b := fun b hb =>
      ⟨dvd_mul_of_dvd_left (hBF b hb).1 _, (hBF b hb).2⟩
    have hUk : U ≤ p ^ k * U := Nat.le_mul_of_pos_left U (pow_pos hp.pos k)
    have hstep := cov18_lift_same_prime_step hp hmk ih hBFk hmod (by omega)
    have hm_eq : m * p ^ k * p = m * p ^ (k + 1) := by rw [pow_succ]; ring
    have hU_eq : p * (p ^ k * U) = p ^ (k + 1) * U := by rw [pow_succ]; ring
    rw [hm_eq, hU_eq] at hstep
    exact hstep

lemma cov18_lift_new_prime_pow {m q U : ℕ} (hq : q.Prime) (hm : 0 < m)
    (hcop : Nat.Coprime m q) (hcov : Cov18 m U) (hstep : 2 * q + 17 ≤ U) :
    ∀ k, Cov18 (m * q ^ k) (q ^ k * U)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov18_lift_new_prime_pow hq hm hcop hcov hstep k
    intro x hx
    by_cases hle : x ≤ U
    · obtain ⟨T, hT, hTs⟩ := hcov x ⟨hle, hx.2.1, hx.2.2.1, hx.2.2.2⟩
      exact ⟨T, hT.trans (properDivisors_subset_mul hm (pow_pos hq.pos (k + 1))), hTs⟩
    · have hq_pos : 0 < q := hq.pos
      have hx_hi : x ≤ q * (q ^ k * U) := by
        have h1 := hx.1; rw [pow_succ] at h1; linarith only [h1, show q ^ k * q * U = q * (q ^ k * U) by ring]
      set a0 := (x - 18) / q
      have hdiv : a0 * q + (x - 18) % q = x - 18 := by
        rw [mul_comm]; exact Nat.div_add_mod (x - 18) q
      have hmod := Nat.mod_lt (x - 18) hq_pos
      have ha0_ge2 : 2 ≤ a0 := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
      have ha0_le : a0 ≤ q ^ k * U := by
        have : a0 * q ≤ q * (q ^ k * U) := by omega
        rw [mul_comm] at this
        exact Nat.le_of_mul_le_mul_left this hq_pos
      have hpair : ∃ a r, S18 (q ^ k * U) a ∧ S18 U r ∧ r + a * q = x := by
        by_cases hbad : a0 = 2 ∨ a0 = 14 ∨ a0 = 17
        · refine ⟨a0 - 1, x - (a0 - 1) * q, ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_⟩
          · have heq : (a0 - 1) * q + q = a0 * q := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
            unfold S18; omega
          · have : (a0 - 1) * q ≤ a0 * q := Nat.mul_le_mul_right q (by omega)
            omega
        · refine ⟨a0, x - a0 * q, ⟨ha0_le, by omega, by omega, by omega⟩, ?_, by omega⟩
          unfold S18; omega
      obtain ⟨a, r, haS, hrS, hsum⟩ := hpair
      obtain ⟨T1, hT1, hTs1⟩ := hcov r hrS
      obtain ⟨T2, hT2, hTs2⟩ := ih a haS
      have hdisj : Disjoint T1 (T2.image (· * q)) := by
        apply disjoint_image_mul_of_not_dvd
        intro d hd hqd
        have hdm := (Nat.mem_properDivisors.mp (hT1 hd)).1
        have hq_m : q ∣ m := dvd_trans hqd hdm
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
      rw [Finset.sum_union hdisj, sum_image_mul_right hq_pos, hTs1, hTs2, hsum]

/- ### Residue-covering bases `B5`, `B7`, and `PD105` -/

def B5 : Finset ℕ := {1, 3, 7}
def B7 : Finset ℕ := {1, 3, 5}
def PD105 : Finset ℕ := {1, 3, 5, 7, 15, 21, 35}

lemma b5_mod_cover : ∀ r < 5, ∃ T ⊆ B5, T.sum id % 5 = r ∧ T.sum id ≤ 7 := by
  intro r hr
  interval_cases r
  · exact ⟨∅, Finset.empty_subset _, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide, by decide⟩

lemma b7_mod_cover : ∀ r < 7, ∃ T ⊆ B7, T.sum id % 7 = r ∧ T.sum id ≤ 9 := by
  intro r hr
  interval_cases r
  · exact ⟨∅, Finset.empty_subset _, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide, by decide⟩
  · exact ⟨{1, 3, 5}, by decide, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide, by decide⟩

lemma ok_pd105_interval :
    (List.range 52).all (fun i => (subsetMask [1, 3, 5, 7, 15, 21, 35]).testBit (18 + i)) = true := by
  decide

lemma pd105_mod_cover {p : ℕ} (hp_lo : 1 ≤ p) (hp_hi : p ≤ 47) :
    ∀ r < p, ∃ T ⊆ PD105, T.sum id % p = r ∧ T.sum id ≤ 64 := by
  intro r hr
  have h18_lt : 18 % p < p := Nat.mod_lt 18 hp_lo
  set k := (r + p - 18 % p) % p
  have hk_lt : k < p := Nat.mod_lt _ hp_lo
  have hbit : (subsetMask [1, 3, 5, 7, 15, 21, 35]).testBit (18 + k) = true := by
    have h := List.all_eq_true.mp ok_pd105_interval k (List.mem_range.mpr (by omega))
    exact h
  obtain ⟨T, hT, hTs⟩ := subsetMask_sound [1, 3, 5, 7, 15, 21, 35] (18 + k) (by decide) hbit
  have hTsub : T ⊆ PD105 := hT.trans (by decide)
  have hmod : (18 + k) % p = r := by
    have h1 : 18 + (r + p - 18 % p) = p * (18 / p + 1) + r := by
      have hdm := Nat.div_add_mod 18 p
      have : p * (18 / p + 1) = p * (18 / p) + p := by ring
      omega
    calc (18 + k) % p
        = (18 % p + ((r + p - 18 % p) % p)) % p := by rw [Nat.add_mod, Nat.mod_mod]
      _ = (18 + (r + p - 18 % p)) % p := (Nat.add_mod 18 (r + p - 18 % p) p).symm
      _ = (p * (18 / p + 1) + r) % p := by rw [h1]
      _ = r % p := Nat.mul_add_mod p (18 / p + 1) r
      _ = r := Nat.mod_eq_of_lt hr
  exact ⟨T, hTsub, by rw [hTs]; exact hmod, by omega⟩

lemma b5_dvd_not5 {b m : ℕ} (hb : b ∈ B5) (h21 : 21 ∣ m) : b ∣ m ∧ ¬ 5 ∣ b := by
  simp only [B5, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨one_dvd m, by decide⟩
  · exact ⟨dvd_trans (by decide : 3 ∣ 21) h21, by decide⟩
  · exact ⟨dvd_trans (by decide : 7 ∣ 21) h21, by decide⟩

lemma b7_dvd_not7 {b m : ℕ} (hb : b ∈ B7) (h15 : 15 ∣ m) : b ∣ m ∧ ¬ 7 ∣ b := by
  simp only [B7, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨one_dvd m, by decide⟩
  · exact ⟨dvd_trans (by decide : 3 ∣ 15) h15, by decide⟩
  · exact ⟨dvd_trans (by decide : 5 ∣ 15) h15, by decide⟩

lemma pd105_dvd_notp {b m p : ℕ} (hb : b ∈ PD105) (h105 : 105 ∣ m) (hp : p.Prime) (hgt : 7 < p) :
    b ∣ m ∧ ¬ p ∣ b := by
  have hbd : b ∣ 105 := by
    simp only [PD105, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨dvd_trans hbd h105, ?_⟩
  intro hpb
  have hp105 : p ∣ 105 := dvd_trans hpb hbd
  have h105_eq : (105 : ℕ) = 3 * 5 * 7 := by decide
  rw [h105_eq] at hp105
  rcases hp.dvd_mul.mp hp105 with h35 | h7
  · rcases hp.dvd_mul.mp h35 with h3 | h5
    · exact absurd (Nat.le_of_dvd (by decide) h3) (by omega)
    · exact absurd (Nat.le_of_dvd (by decide) h5) (by omega)
  · exact absurd (Nat.le_of_dvd (by decide) h7) (by omega)

/- ### The 20 explicit base `Cov18` certificates + `Cov3 1155 1146` -/

lemma ok_cov18_525 : checkCov18 525 59 [1, 3, 5, 7, 15, 21, 25] [35, 75, 105, 175] = true := by decide
lemma ok_cov18_3675 : checkCov18 3675 59 [1, 3, 5, 7, 15, 21, 25] [35, 49, 75, 105, 147, 175, 245, 525, 735, 1225] = true := by decide
lemma ok_cov3_1155 : checkCov3 1155 39 [1, 3, 5, 7, 11, 15] [21, 33, 35, 55, 77, 105, 165, 231, 385] = true := by decide
lemma ok_cov18_105_13 : checkCov18 (105 * 13) 41 [1, 3, 5, 7, 13, 15] [21, 35, 39, 65, 91, 105, 195, 273, 455] = true := by decide
lemma ok_cov18_105_17 : checkCov18 (105 * 17) 54 [1, 3, 5, 7, 15, 17, 21] [35, 51, 85, 105, 119, 255, 357, 595] = true := by decide
lemma ok_cov18_105_19 : checkCov18 (105 * 19) 53 [1, 3, 5, 7, 15, 19, 21] [35, 57, 95, 105, 133, 285, 399, 665] = true := by decide
lemma ok_cov18_105_23 : checkCov18 (105 * 23) 57 [1, 3, 5, 7, 15, 21, 23] [35, 69, 105, 115, 161, 345, 483, 805] = true := by decide
lemma ok_cov18_105_29 : checkCov18 (105 * 29) 185 [1, 3, 5, 7, 15, 21, 29, 35, 87] [105, 145, 203, 435, 609, 1015] = true := by decide +kernel
lemma ok_cov18_105_31 : checkCov18 (105 * 31) 193 [1, 3, 5, 7, 15, 21, 31, 35, 93] [105, 155, 217, 465, 651, 1085] = true := by decide +kernel

lemma ok_cov18_735_17 : checkCov18 (735 * 17) 54 [1, 3, 5, 7, 15, 17, 21] [35, 49, 51, 85, 105, 119, 147, 245, 255, 357, 595, 735, 833, 1785, 2499, 4165] = true := by decide
lemma ok_cov18_735_19 : checkCov18 (735 * 19) 53 [1, 3, 5, 7, 15, 19, 21] [35, 49, 57, 95, 105, 133, 147, 245, 285, 399, 665, 735, 931, 1995, 2793, 4655] = true := by decide
lemma ok_cov18_735_23 : checkCov18 (735 * 23) 57 [1, 3, 5, 7, 15, 21, 23] [35, 49, 69, 105, 115, 147, 161, 245, 345, 483, 735, 805, 1127, 2415, 3381, 5635] = true := by decide
lemma ok_cov18_735_29 : checkCov18 (735 * 29) 63 [1, 3, 5, 7, 15, 21, 29] [35, 49, 87, 105, 145, 147, 203, 245, 435, 609, 735, 1015, 1421, 3045, 4263, 7105] = true := by decide
lemma ok_cov18_735_31 : checkCov18 (735 * 31) 65 [1, 3, 5, 7, 15, 21, 31] [35, 49, 93, 105, 147, 155, 217, 245, 465, 651, 735, 1085, 1519, 3255, 4557, 7595] = true := by decide
lemma ok_cov18_735_37 : checkCov18 (735 * 37) 69 [1, 3, 5, 7, 15, 21, 35] [37, 49, 105, 111, 147, 185, 245, 259, 555, 735, 777, 1295, 1813, 3885, 5439, 9065] = true := by decide
lemma ok_cov18_735_41 : checkCov18 (735 * 41) 69 [1, 3, 5, 7, 15, 21, 35] [41, 49, 105, 123, 147, 205, 245, 287, 615, 735, 861, 1435, 2009, 4305, 6027, 10045] = true := by decide
lemma ok_cov18_735_43 : checkCov18 (735 * 43) 69 [1, 3, 5, 7, 15, 21, 35] [43, 49, 105, 129, 147, 215, 245, 301, 645, 735, 903, 1505, 2107, 4515, 6321, 10535] = true := by decide
lemma ok_cov18_735_47 : checkCov18 (735 * 47) 69 [1, 3, 5, 7, 15, 21, 35] [47, 49, 105, 141, 147, 235, 245, 329, 705, 735, 987, 1645, 2303, 4935, 6909, 11515] = true := by decide

lemma ok_cov18_105_37_41 : checkCov18 (105 * 37 * 41) 69 [1, 3, 5, 7, 15, 21, 35] [37, 41, 105, 111, 123, 185, 205, 259, 287, 555, 615, 777, 861, 1295, 1435, 1517, 3885, 4305, 4551, 7585, 10619, 22755, 31857, 53095] = true := by decide
lemma ok_cov18_105_37_43 : checkCov18 (105 * 37 * 43) 69 [1, 3, 5, 7, 15, 21, 35] [37, 43, 105, 111, 129, 185, 215, 259, 301, 555, 645, 777, 903, 1295, 1505, 1591, 3885, 4515, 4773, 7955, 11137, 23865, 33411, 55685] = true := by decide

lemma cov18_525 : Cov18 525 449 := cov18_of_check ok_cov18_525
lemma cov18_3675 : Cov18 3675 3375 := cov18_of_check ok_cov18_3675
lemma cov3_1155 : Cov3 1155 1146 := cov3_of_check ok_cov3_1155

/- ### Special `w4 = 1155` lifting lemma (`565 ≤ p5 ≤ 1143`) -/

lemma d1155_covers {x : ℕ} (hx : (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    ∃ T ⊆ (1155 : ℕ).divisors, T.sum id = x := by
  rcases hx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · obtain ⟨T, hT, hTs⟩ := cov3_1155 x (Or.inr (Or.inr ⟨hlo, hhi⟩))
    exact ⟨T, hT.trans Nat.properDivisors_subset_divisors, hTs⟩
  · obtain ⟨T, hT, hTs⟩ := cov3_1155 (x - 1155) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hnot : 1155 ∉ T := fun hm => (Nat.mem_properDivisors.mp (hT hm)).2.ne rfl
    refine ⟨insert 1155 T, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, by decide⟩)
      (hT.trans Nat.properDivisors_subset_divisors), ?_⟩
    rw [Finset.sum_insert hnot, hTs]; simp only [id_eq]; omega

lemma cov3_step_1155 {m U p : ℕ} (hp : p.Prime) (hlo : 565 ≤ p) (hhi : p ≤ 1143)
    (h1155 : 1155 ∣ m) (hm_pos : 0 < m) (_hU : 1146 ≤ U) (hcov : Cov3 m U) :
    Cov3 (m * p) (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have h1155_le : 1155 ≤ m := Nat.le_of_dvd hm_pos h1155
  have hsub_d1155 : (1155 : ℕ).divisors ⊆ (m * p).properDivisors := by
    intro d hd
    have hdm : d ∣ 1155 := (Nat.mem_divisors.mp hd).1
    have hd_le : d ≤ 1155 := Nat.le_of_dvd (by decide) hdm
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_trans hdm h1155) p, by nlinarith⟩
  have hnot_p : ∀ d ∈ (1155 : ℕ).divisors, ¬ p ∣ d := by
    intro d hd hpd
    have hdm : d ∣ 1155 := (Nat.mem_divisors.mp hd).1
    have hp1155 : p ∣ 1155 := dvd_trans hpd hdm
    have hfac : (1155 : ℕ) = 3 * 5 * 7 * 11 := by decide
    rw [hfac] at hp1155
    rcases hp.dvd_mul.mp hp1155 with h105 | h11
    · rcases hp.dvd_mul.mp h105 with h15 | h7
      · rcases hp.dvd_mul.mp h15 with h3 | h5
        · exact absurd (Nat.le_of_dvd (by decide) h3) (by omega)
        · exact absurd (Nat.le_of_dvd (by decide) h5) (by omega)
      · exact absurd (Nat.le_of_dvd (by decide) h7) (by omega)
    · exact absurd (Nat.le_of_dvd (by decide) h11) (by omega)
  have hcomb : ∀ a r, (a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ U)) →
      ((3 ≤ r ∧ r ≤ 1146) ∨ (1158 ≤ r ∧ r ≤ 2301)) →
      ∃ T ⊆ (m * p).properDivisors, T.sum id = r + a * p := by
    intro a r ha hr
    obtain ⟨T1, hT1, hTs1⟩ := d1155_covers hr
    obtain ⟨T2, hT2, hTs2⟩ := hcov a ha
    have hdisj : Disjoint T1 (T2.image (· * p)) :=
      disjoint_image_mul_of_not_dvd (fun d hd => hnot_p d (hT1 hd))
    refine ⟨T1 ∪ T2.image (· * p),
      Finset.union_subset (hT1.trans hsub_d1155) (properDivisors_image_mul hp_pos hT2), ?_⟩
    rw [Finset.sum_union hdisj, sum_image_mul_right hp_pos, hTs1, hTs2]
  intro x hx
  rcases hx with rfl | rfl | ⟨hx3, hxhi⟩
  · exact ⟨∅, Finset.empty_subset _, rfl⟩
  · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr ⟨one_dvd _, by nlinarith⟩), by decide⟩
  · by_cases h1 : x ≤ 1146
    · obtain ⟨T, hT, hTs⟩ := d1155_covers (Or.inl ⟨hx3, h1⟩)
      exact ⟨T, hT.trans hsub_d1155, hTs⟩
    · set k := (x - 3) / p
      have hdiv : k * p + (x - 3) % p = x - 3 := by rw [mul_comm]; exact Nat.div_add_mod (x - 3) p
      have hmod := Nat.mod_lt (x - 3) hp_pos
      have hk_pos : 1 ≤ k := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
      have hk_le : k ≤ U := by
        have : k * p ≤ p * U := by omega
        rw [mul_comm] at this
        exact Nat.le_of_mul_le_mul_left this hp_pos
      by_cases hk2 : k = 2
      · rw [hk2] at hdiv
        by_cases hr1 : x - p ≤ 1146
        · have := hcomb 1 (x - p) (Or.inr (Or.inl rfl)) (Or.inl ⟨by omega, hr1⟩)
          simpa only [one_mul, Nat.sub_add_cancel (by omega : p ≤ x)] using this
        · by_cases hr2 : 1158 ≤ x - p
          · have := hcomb 1 (x - p) (Or.inr (Or.inl rfl)) (Or.inr ⟨hr2, by omega⟩)
            simpa only [one_mul, Nat.sub_add_cancel (by omega : p ≤ x)] using this
          · obtain ⟨T, hT, hTs⟩ := d1155_covers (x := x) (Or.inr ⟨by omega, by omega⟩)
            exact ⟨T, hT.trans hsub_d1155, hTs⟩
      · have := hcomb k (x - k * p) (by omega) (Or.inl ⟨by omega, by omega⟩)
        simpa only [Nat.sub_add_cancel (by omega : k * p ≤ x)] using this

lemma cov3_1155_pow {p : ℕ} (hp : p.Prime) (hlo : 565 ≤ p) (hhi : p ≤ 1143) :
    ∀ k, Cov3 (1155 * p ^ k) (1146 * p ^ k)
  | 0 => by simpa using cov3_1155
  | k + 1 => by
    have ih := cov3_1155_pow hp hlo hhi k
    have hstep := cov3_step_1155 hp hlo hhi (dvd_mul_right 1155 _)
      (Nat.mul_pos (by decide) (pow_pos hp.pos k))
      (Nat.le_mul_of_pos_right 1146 (pow_pos hp.pos k)) ih
    have hm_eq : 1155 * p ^ k * p = 1155 * p ^ (k + 1) := by rw [pow_succ]; ring
    have hU_eq : p * (1146 * p ^ k) = 1146 * p ^ (k + 1) := by rw [pow_succ]; ring
    rw [hm_eq, hU_eq] at hstep
    exact hstep

/- ## Section 3: Kernel verification of `D4 >= 18` (for `w4 != 1155`) and `D5 >= 10` -/

def PRIMES_11_37 : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37]
def PRIMES_17_47 : List ℕ := [17, 19, 23, 29, 31, 37, 41, 43, 47]
def PRIMES_19_73 : List ℕ := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
def PRIMES_29_131 : List ℕ :=
  [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

def checkD5Pow (w4 s4 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5p =>
    if Nat.ble LIMIT (w4 * pe5 * (q + 2) * (q + 4)) then true
    else if Nat.ble (2 * w4 * pe5) (s4 * s5p) then true
    else
      let d5 := 2 * w4 * pe5 - s4 * s5p
      Nat.ble 10 d5 && checkD5Pow w4 s4 q fuel (pe5 * q) (s5p * q + 1)

def checkW4D4D5 (w4 s4 p4 : ℕ) : Bool :=
  if Nat.ble (2 * w4) s4 then true
  else
    let d4 := 2 * w4 - s4
    let okD4 := Nat.beq w4 1155 || Nat.ble 18 d4
    let okE1_2 :=
      if Nat.beq ((s4 + 2) % d4) 0 then
        let q := (s4 + 2) / d4
        Nat.ble q p4 || Nat.beq (q % 2) 0 || Nat.beq (q % 3) 0 ||
        Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
        Nat.ble LIMIT (w4 * q * (q + 2) * (q + 4))
      else true
    let okE1_6 :=
      if Nat.beq ((s4 + 6) % d4) 0 then
        let q := (s4 + 6) / d4
        Nat.ble q p4 || Nat.beq (q % 2) 0 || Nat.beq (q % 3) 0 ||
        Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
        Nat.ble LIMIT (w4 * q * (q + 2) * (q + 4))
      else true
    let q2 := s4 / d4 + 1
    let okE2 :=
      if Nat.ble q2 p4 || Nat.beq (q2 % 2) 0 || Nat.beq (q2 % 3) 0 ||
         Nat.beq (q2 % 5) 0 || Nat.beq (q2 % 7) 0 ||
         Nat.ble LIMIT (w4 * q2 * q2 * (q2 + 2) * (q2 + 4)) then true
      else checkD5Pow w4 s4 q2 20 (q2 * q2) (q2 * q2 + q2 + 1)
    okD4 && okE1_2 && okE1_6 && okE2

def checkP4D4D5 (w3 s3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4p =>
    if Nat.ble LIMIT (w3 * pe4 * (p4 + 2) * (p4 + 4) * (p4 + 6)) then true
    else checkW4D4D5 (w3 * pe4) (s3 * s4p) p4 &&
         checkP4D4D5 w3 s3 p4 fuel (pe4 * p4) (s4p * p4 + 1)

def checkW3D4D5 (w3 s3 : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun p4 => checkP4D4D5 w3 s3 p4 20 p4 (p4 + 1)

def checkE7D4D5 (pe5 s5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7 =>
    if Nat.ble LIMIT (3 * pe5 * pe7 * 11 * 13 * 15 * 17) then true
    else
      let ps :=
        if Nat.beq pe5 5 then
          if Nat.beq pe7 7 then PRIMES_11_37 else PRIMES_17_47
        else
          if Nat.beq pe7 7 then PRIMES_19_73 else PRIMES_29_131
      checkW3D4D5 (3 * pe5 * pe7) (4 * s5 * s7) ps &&
      checkE7D4D5 pe5 s5 fuel (pe7 * 7) (s7 * 7 + 1)

def checkE5D4D5 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5 =>
    if Nat.ble LIMIT (3 * pe5 * 7 * 11 * 13 * 15 * 17) then true
    else checkE7D4D5 pe5 s5 25 7 8 &&
         checkE5D4D5 fuel (pe5 * 5) (s5 * 5 + 1)

theorem ok_h2_d4_d5 : checkE5D4D5 30 5 6 = true := by decide +kernel

lemma checkD5Pow_sound : ∀ (fuel : ℕ) {w4 s4 q k : ℕ},
    1 ≤ q → checkD5Pow w4 s4 q fuel (q ^ k) (powSum q k) = true →
    ∀ e, k ≤ e → w4 * q ^ e * (q + 2) * (q + 4) < LIMIT →
    s4 * powSum q e < 2 * (w4 * q ^ e) →
    10 ≤ 2 * (w4 * q ^ e) - s4 * powSum q e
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
    (hs4_pos : 0 < s4) (hdef4 : s4 < 2 * w4) :
    (w4 ≠ 1155 → 18 ≤ 2 * w4 - s4) ∧
    (∀ p5 e5', p5.Prime → p4 < p5 → 7 < p5 → 1 ≤ e5' →
      w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) < LIMIT →
      s4 * powSum p5 e5' < 2 * (w4 * p5 ^ e5') →
      (2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5') % 4 = 2 →
      10 ≤ 2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5') := by
  simp only [checkW4D4D5] at hchk
  have hbl : Nat.ble (2 * w4) s4 = false := ble_false (by omega)
  rw [hbl] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hokD4, hok1_2⟩, hok1_6⟩, hok2⟩ := hchk
  set d4 := 2 * w4 - s4
  have hd4_pos : 0 < d4 := by omega
  have hD4 : w4 ≠ 1155 → 18 ≤ d4 := by
    intro hne
    simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hokD4
    rcases hokD4 with h1155 | h18
    · exact absurd h1155 hne
    · exact h18
  refine ⟨hD4, ?_⟩
  intro p5 e5' hp5 hp45 hp5_7 he5' hlim5 hdef5 hmod5
  have hnot_small : p5 % 2 ≠ 0 ∧ p5 % 3 ≠ 0 ∧ p5 % 5 ≠ 0 ∧ p5 % 7 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
    · intro h; have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
  by_contra hlt10
  have hd5_le6 : 2 * (w4 * p5 ^ e5') - s4 * powSum p5 e5' ≤ 6 := by omega
  by_cases he1 : e5' = 1
  · subst he1
    have hp1 : powSum p5 1 = p5 + 1 := by simp [powSum]
    rw [pow_one] at hlim5 hdef5 hmod5 hlt10 hd5_le6
    rw [hp1] at hdef5 hmod5 hlt10 hd5_le6
    have hd5_eq : 2 * (w4 * p5) - s4 * (p5 + 1) = 2 ∨ 2 * (w4 * p5) - s4 * (p5 + 1) = 6 := by omega
    have hlin : d4 * p5 = s4 + (2 * (w4 * p5) - s4 * (p5 + 1)) := by
      have hw : 2 * w4 = s4 + d4 := by omega
      have h1 : 2 * (w4 * p5) = s4 * p5 + d4 * p5 := by nlinarith
      have h2 : s4 * (p5 + 1) = s4 * p5 + s4 := by ring
      omega
    rcases hd5_eq with h2 | h6
    · rw [h2] at hlin
      have hmod0 : (s4 + 2) % d4 = 0 := by rw [← hlin]; exact Nat.mul_mod_right d4 p5
      have hq_eq : (s4 + 2) / d4 = p5 := by rw [← hlin, Nat.mul_div_right p5 hd4_pos]
      rw [Nat.beq_eq.mpr hmod0] at hok1_2
      simp only [↓reduceIte, hq_eq, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hok1_2
      omega
    · rw [h6] at hlin
      have hmod0 : (s4 + 6) % d4 = 0 := by rw [← hlin]; exact Nat.mul_mod_right d4 p5
      have hq_eq : (s4 + 6) / d4 = p5 := by rw [← hlin, Nat.mul_div_right p5 hd4_pos]
      rw [Nat.beq_eq.mpr hmod0] at hok1_6
      simp only [↓reduceIte, hq_eq, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hok1_6
      omega
  · have he2 : 2 ≤ e5' := by omega
    have hlow : s4 < d4 * p5 := deficient_lower_p hp5.pos he5' hdef4 hdef5
    have hhi : d4 * p5 ≤ s4 + d4 := by
      have hps := powSum_mul_sub_one hp5.one_lt e5'
      have hps_lt : powSum p5 e5' * (p5 - 1) < p5 ^ (e5' + 1) := by omega
      have h1 : 2 * (w4 * p5 ^ e5') ≤ s4 * powSum p5 e5' + 6 := by omega
      have hmul := Nat.mul_le_mul_right (p5 - 1) h1
      have h2 : 2 * (w4 * p5 ^ e5') * (p5 - 1) < s4 * p5 ^ (e5' + 1) + 6 * (p5 - 1) := by
        calc 2 * (w4 * p5 ^ e5') * (p5 - 1)
            ≤ (s4 * powSum p5 e5' + 6) * (p5 - 1) := hmul
          _ = s4 * (powSum p5 e5' * (p5 - 1)) + 6 * (p5 - 1) := by ring
          _ < s4 * p5 ^ (e5' + 1) + 6 * (p5 - 1) := by
              linarith [Nat.mul_lt_mul_of_pos_left hps_lt hs4_pos]
      have hpow : p5 ^ (e5' + 1) = p5 ^ e5' * p5 := pow_succ p5 e5'
      have hw : 2 * w4 = s4 + d4 := by omega
      have h6lt : 6 * (p5 - 1) < p5 ^ e5' := by
        have hp2 : p5 * p5 ≤ p5 ^ e5' := by rw [← sq]; exact Nat.pow_le_pow_right hp5.pos he2
        have hlt2 : 6 * (p5 - 1) < p5 * p5 := by
          have : p5 - 1 ≤ p5 := by omega
          nlinarith
        omega
      have h3 : (d4 * p5) * p5 ^ e5' < (2 * w4 + 1) * p5 ^ e5' := by
        have hstep1 : 2 * (w4 * p5 ^ e5') * (p5 - 1) + 2 * w4 * p5 ^ e5' = 2 * w4 * p5 ^ e5' * p5 := by
          have hp1 : (p5 - 1) + 1 = p5 := by omega
          calc 2 * (w4 * p5 ^ e5') * (p5 - 1) + 2 * w4 * p5 ^ e5'
              = 2 * w4 * p5 ^ e5' * ((p5 - 1) + 1) := by ring
            _ = 2 * w4 * p5 ^ e5' * p5 := by rw [hp1]
        have hstep2 : 2 * w4 * p5 ^ e5' * p5 = s4 * p5 ^ (e5' + 1) + (d4 * p5) * p5 ^ e5' := by
          rw [hpow, hw]; ring
        have hstep3 : (2 * w4 + 1) * p5 ^ e5' = 2 * w4 * p5 ^ e5' + p5 ^ e5' := by ring
        omega
      have h4 := Nat.lt_of_mul_lt_mul_right h3
      omega
    have hp5_eq : s4 / d4 + 1 = p5 := by
      have hdm := Nat.div_add_mod s4 d4
      have hmr := Nat.mod_lt s4 hd4_pos
      have hlt1 : d4 * (s4 / d4) < d4 * p5 := by omega
      have hlt2 : d4 * p5 < d4 * (s4 / d4 + 2) := by
        have : d4 * (s4 / d4 + 2) = d4 * (s4 / d4) + d4 + d4 := by ring
        omega
      have h1 := Nat.lt_of_mul_lt_mul_left hlt1
      have h2 := Nat.lt_of_mul_lt_mul_left hlt2
      omega
    rw [hp5_eq] at hok2
    have hlim2 : w4 * p5 * p5 * (p5 + 2) * (p5 + 4) < LIMIT := by
      have hpow2 : p5 * p5 ≤ p5 ^ e5' := by
        rw [← sq]; exact Nat.pow_le_pow_right hp5.pos he2
      have hle : w4 * p5 * p5 * (p5 + 2) * (p5 + 4) ≤ w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) := by
        calc w4 * p5 * p5 * (p5 + 2) * (p5 + 4)
            = w4 * (p5 * p5) * (p5 + 2) * (p5 + 4) := by ring
          _ ≤ w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow2))
      omega
    have hcond_false : (Nat.ble p5 p4 || Nat.beq (p5 % 2) 0 || Nat.beq (p5 % 3) 0 ||
        Nat.beq (p5 % 5) 0 || Nat.beq (p5 % 7) 0 ||
        Nat.ble LIMIT (w4 * p5 * p5 * (p5 + 2) * (p5 + 4))) = false := by
      rw [ble_false (by omega), beq_false hnot_small.1, beq_false hnot_small.2.1,
        beq_false hnot_small.2.2.1, beq_false hnot_small.2.2.2, ble_false (by omega)]
      rfl
    rw [hcond_false] at hok2
    simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    have hq2_eq : p5 * p5 = p5 ^ 2 := by ring
    have hs2_eq : p5 ^ 2 + p5 + 1 = powSum p5 2 := by simp [powSum]; ring
    rw [hq2_eq, hs2_eq] at hok2
    have h10 := checkD5Pow_sound 20 hp5.pos hok2 e5' he2 hlim5 hdef5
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

lemma checkE7D4D5_sound : ∀ (fuel : ℕ) {pe5 s5 k : ℕ},
    checkE7D4D5 pe5 s5 fuel (7 ^ k) (powSum 7 k) = true →
    ∀ e7, k ≤ e7 → 3 * pe5 * 7 ^ e7 * 11 * 13 * 15 * 17 < LIMIT →
    checkW3D4D5 (3 * pe5 * 7 ^ e7) (4 * s5 * powSum 7 e7)
      (if Nat.beq pe5 5 then
        if Nat.beq (7 ^ e7) 7 then PRIMES_11_37 else PRIMES_17_47
      else
        if Nat.beq (7 ^ e7) 7 then PRIMES_19_73 else PRIMES_29_131) = true
  | 0, _, _, _, h, _, _, _ => by simp [checkE7D4D5] at h
  | fuel + 1, pe5, s5, k, h, e7, hke, hlim => by
    simp only [checkE7D4D5] at h
    by_cases hlim_k : LIMIT ≤ 3 * pe5 * 7 ^ k * 11 * 13 * 15 * 17
    · have hmono : 3 * pe5 * 7 ^ k * 11 * 13 * 15 * 17 ≤ 3 * pe5 * 7 ^ e7 * 11 * 13 * 15 * 17 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hke)))))
      omega
    · have hbl : Nat.ble LIMIT (3 * pe5 * 7 ^ k * 11 * 13 * 15 * 17) = false := ble_false (by omega)
      rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e7 = k
      · subst heq; exact h.1
      · have hnext : checkE7D4D5 pe5 s5 fuel (7 ^ (k + 1)) (powSum 7 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkE7D4D5_sound fuel hnext e7 (by omega) hlim

lemma checkE5D4D5_sound : ∀ (fuel : ℕ) {k : ℕ},
    checkE5D4D5 fuel (5 ^ k) (powSum 5 k) = true →
    ∀ e5, k ≤ e5 → 3 * 5 ^ e5 * 7 * 11 * 13 * 15 * 17 < LIMIT →
    checkE7D4D5 (5 ^ e5) (powSum 5 e5) 25 7 8 = true
  | 0, _, h, _, _, _ => by simp [checkE5D4D5] at h
  | fuel + 1, k, h, e5, hke, hlim => by
    simp only [checkE5D4D5] at h
    by_cases hlim_k : LIMIT ≤ 3 * 5 ^ k * 7 * 11 * 13 * 15 * 17
    · have hmono : 3 * 5 ^ k * 7 * 11 * 13 * 15 * 17 ≤ 3 * 5 ^ e5 * 7 * 11 * 13 * 15 * 17 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by decide) hke))))))
      omega
    · have hbl : Nat.ble LIMIT (3 * 5 ^ k * 7 * 11 * 13 * 15 * 17) = false := ble_false (by omega)
      rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : e5 = k
      · subst heq; exact h.1
      · have hnext : checkE5D4D5 fuel (5 ^ (k + 1)) (powSum 5 (k + 1)) = true := by
          rw [pow_succ, powSum]; exact h.2
        exact checkE5D4D5_sound fuel hnext e5 (by omega) hlim

lemma prime_mem_list {p : ℕ} (hp : p.Prime) :
    (11 ≤ p → p ≤ 37 → p ∈ PRIMES_11_37) ∧
    (17 ≤ p → p ≤ 47 → p ∈ PRIMES_17_47) ∧
    (19 ≤ p → p ≤ 73 → p ∈ PRIMES_19_73) ∧
    (29 ≤ p → p ≤ 131 → p ∈ PRIMES_29_131) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  · intro h1 h2; interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  · intro h1 h2; interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  · intro h1 h2; interval_cases p <;> first | decide | (exfalso; norm_num at hp)

lemma h2_d4_d5_bounds {e5 e7 p4 e4 : ℕ}
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (hp4 : p4.Prime) (he4 : 1 ≤ e4)
    (h11 : 11 ≤ p4) (hhi : p4 ≤ 131)
    (h5_1 : e5 = 1 → p4 ≤ 47) (h7_1 : e7 = 1 → p4 ≤ 73) (h57_1 : e5 = 1 → e7 = 1 → p4 ≤ 37)
    (h5_2 : 2 ≤ e5 → 19 ≤ p4) (h7_2 : 2 ≤ e7 → 17 ≤ p4) (h57_2 : 2 ≤ e5 → 2 ≤ e7 → 29 ≤ p4)
    (hlim4 : 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT)
    (hdef4 : 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 < 2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4)) :
    (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 ≠ 1155 →
      18 ≤ 2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4) - 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4) ∧
    (∀ p5 e5', p5.Prime → p4 < p5 → 7 < p5 → 1 ≤ e5' →
      3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) < LIMIT →
      4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' <
        2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5') →
      (2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5') -
        4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5') % 4 = 2 →
      10 ≤ 2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5') -
        4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5') := by
  have hlim_e7 : 3 * 5 ^ e5 * 7 ^ e7 * 11 * 13 * 15 * 17 < LIMIT := by
    have h4p : 11 ≤ p4 ^ e4 := le_trans h11 (Nat.le_self_pow (by omega) p4)
    have hle : 3 * 5 ^ e5 * 7 ^ e7 * 11 * 13 * 15 * 17 ≤
        3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ h4p) (by omega)) (by omega)) (by omega)
    omega
  have hlim_e5 : 3 * 5 ^ e5 * 7 * 11 * 13 * 15 * 17 < LIMIT := by
    have h7p : 7 ≤ 7 ^ e7 := Nat.le_self_pow (by omega) 7
    have hle : 3 * 5 ^ e5 * 7 * 11 * 13 * 15 * 17 ≤ 3 * 5 ^ e5 * 7 ^ e7 * 11 * 13 * 15 * 17 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h7p))))
    omega
  have hok5 : checkE5D4D5 30 (5 ^ 1) (powSum 5 1) = true := ok_h2_d4_d5
  have hok7 : checkE7D4D5 (5 ^ e5) (powSum 5 e5) 25 (7 ^ 1) (powSum 7 1) = true :=
    checkE5D4D5_sound 30 hok5 e5 he5 hlim_e5
  have hokw3 := checkE7D4D5_sound 25 hok7 e7 he7 hlim_e7
  have hmem : p4 ∈ (if Nat.beq (5 ^ e5) 5 then
        if Nat.beq (7 ^ e7) 7 then PRIMES_11_37 else PRIMES_17_47
      else
        if Nat.beq (7 ^ e7) 7 then PRIMES_19_73 else PRIMES_29_131) := by
    by_cases h5 : e5 = 1
    · have h5q : Nat.beq (5 ^ e5) 5 = true := by rw [h5]; decide
      rw [h5q]; simp only [↓reduceIte]
      by_cases h7 : e7 = 1
      · have h7q : Nat.beq (7 ^ e7) 7 = true := by rw [h7]; decide
        rw [h7q]; simp only [↓reduceIte]
        exact (prime_mem_list hp4).1 h11 (h57_1 h5 h7)
      · have h7ge : 2 ≤ e7 := by omega
        have h7q : Nat.beq (7 ^ e7) 7 = false :=
          beq_false (ne_of_gt (lt_of_lt_of_le (by decide : 7 < 7 ^ 2)
            (Nat.pow_le_pow_right (by decide) h7ge)))
        rw [h7q]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (prime_mem_list hp4).2.1 (h7_2 h7ge) (h5_1 h5)
    · have h5ge : 2 ≤ e5 := by omega
      have h5q : Nat.beq (5 ^ e5) 5 = false :=
        beq_false (ne_of_gt (lt_of_lt_of_le (by decide : 5 < 5 ^ 2)
          (Nat.pow_le_pow_right (by decide) h5ge)))
      rw [h5q]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h7 : e7 = 1
      · have h7q : Nat.beq (7 ^ e7) 7 = true := by rw [h7]; decide
        rw [h7q]; simp only [↓reduceIte]
        exact (prime_mem_list hp4).2.2.1 (h5_2 h5ge) (h7_1 h7)
      · have h7ge : 2 ≤ e7 := by omega
        have h7q : Nat.beq (7 ^ e7) 7 = false :=
          beq_false (ne_of_gt (lt_of_lt_of_le (by decide : 7 < 7 ^ 2)
            (Nat.pow_le_pow_right (by decide) h7ge)))
        rw [h7q]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (prime_mem_list hp4).2.2.2 (h57_2 h5ge h7ge) hhi
  have hokp4 : checkP4D4D5 (3 * 5 ^ e5 * 7 ^ e7) (4 * powSum 5 e5 * powSum 7 e7) p4 20
      (p4 ^ 1) (powSum p4 1) = true := by
    have h := List.all_eq_true.mp hokw3 p4 hmem
    simpa [powSum] using h
  have hokw4 := checkP4D4D5_sound 20 hp4.pos hokp4 e4 he4 hlim4
  have hs4_pos : 0 < 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 := by
    have p1 : 0 < powSum 5 e5 := by cases e5 <;> simp [powSum]
    have p2 : 0 < powSum 7 e7 := by cases e7 <;> simp [powSum]
    have p3 : 0 < powSum p4 e4 := by cases e4 <;> simp [powSum]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) p1) p2) p3
  exact checkW4D4D5_sound hokw4 hs4_pos hdef4

/- ## Section 4: Kernel verification ruling out `E ∈ {2, 14}` when `3 ∤ sigma 1 n ∧ 5 ∤ sigma 1 n` -/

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
      !(Nat.beq E 2) && !(Nat.beq E 14)
    else checkE7Pow w6 s6 p7 fuel (pe7 * p7) (s7 * p7 + 1)

def checkW6 (w6 s6 p6 : ℕ) : Bool :=
  if Nat.ble (2 * w6) s6 then true
  else
    let d6 := 2 * w6 - s6
    let ok1 :=
      if Nat.ble 14 d6 then
        let r := (s6 - 2) % d6
        !(Nat.beq r 0) && !(Nat.beq r 12)
      else
        !(Nat.beq ((s6 - 2) % d6) 0) && !(Nat.beq ((s6 - 14) % d6) 0)
    let ok2 :=
      if Nat.ble LIMIT (w6 * p6 * p6) then true
      else if Nat.beq ((2 * w6) % d6) 0 then true
      else
        let q := (2 * w6) / d6
        if Nat.ble q p6 then true
        else if Nat.ble LIMIT (w6 * q * q) then true
        else checkE7Pow w6 s6 q 20 (q * q) (q * q + q + 1)
    ok1 && ok2

def MOD210_E1 : List ℕ :=
  [1, 13, 31, 37, 43, 61, 67, 73, 97, 103, 121, 127, 151, 157, 163, 181, 187, 193]

def MOD30_E2 : List ℕ := [11, 17, 23, 29]

def MOD30_ODD : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]

def checkP6E1Block (w5 s5 lo hi base : ℕ) : Bool :=
  if Nat.blt hi base then true
  else
    MOD210_E1.all fun r =>
      let p6 := base + r
      if Nat.blt p6 lo || Nat.blt hi p6 then true
      else if Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 || Nat.beq (p6 % 19) 0 then true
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
      else if Nat.beq (p6 % 7) 0 || Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 || Nat.beq (p6 % 19) 0 then true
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
        if Nat.beq (s6 % 3) 0 || Nat.beq (s6 % 5) 0 then true
        else checkW6 (w5 * pe6) (s5 * s6) p6
      ok && checkP6E3Pow w5 s5 p6 fuel (pe6 * p6) (s6 * p6 + 1)

def checkP6E3Tree (w5 s5 lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, i =>
    let p6 := lo + 2 * i
    if Nat.blt hi p6 then true
    else if Nat.beq (p6 % 3) 0 || Nat.beq (p6 % 5) 0 || Nat.beq (p6 % 7) 0 || Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 || Nat.beq (p6 % 19) 0 then true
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
        if Nat.beq (s5p % 3) 0 || Nat.beq (s5p % 5) 0 then true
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
              (Nat.blt 19 p5 && Nat.beq (p5 % 19) 0) ||
              (Nat.blt 23 p5 && Nat.beq (p5 % 23) 0) ||
              (Nat.blt 29 p5 && Nat.beq (p5 % 29) 0) ||
              (Nat.blt 31 p5 && Nat.beq (p5 % 31) 0) then true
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
    let lo5 := p4 + 2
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
        if Nat.beq (s4p % 3) 0 || Nat.beq (s4p % 5) 0 then true
        else checkW4 (w3 * pe4) (s3 * s4p) p4
      ok && checkP4Pow w3 s3 p4 fuel (pe4 * p4) (s4p * p4 + 1)

def checkW3 (w3 s3 : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun p4 =>
    if Nat.beq (s3 % p4) 0 then true
    else checkP4Pow w3 s3 p4 20 p4 (p4 + 1)

def checkE7Loop (w5b s5b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7 =>
    if Nat.ble LIMIT (w5b * pe7 * 19 * 21 * 23 * 25) then true
    else
      let ok :=
        if Nat.beq (s7 % 3) 0 || Nat.beq (s7 % 5) 0 then true
        else checkW3 (w5b * pe7) (s5b * s7) (if Nat.beq pe7 7 then PRIMES_19_73 else PRIMES_29_131)
      ok && checkE7Loop w5b s5b fuel (pe7 * 7) (s7 * 7 + 1)

def checkE5Loop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5 =>
    if Nat.ble LIMIT (3 * pe5 * 7 * 19 * 21 * 23 * 25) then true
    else
      let ok :=
        if Nat.beq (s5 % 3) 0 || Nat.beq (s5 % 5) 0 then true
        else checkE7Loop (3 * pe5) (4 * s5) 25 7 8
      ok && checkE5Loop fuel (pe5 * 25) (s5 * 25 + 6)

theorem ok_h2_e214_5_2_7_1 : checkW3 (3 * 5 ^ 2 * 7) (4 * 31 * 8) PRIMES_19_73 = true := by decide +kernel
theorem ok_h2_e214_5_2_7_4 : checkW3 (3 * 5 ^ 2 * 7 ^ 4) (4 * 31 * 2801) PRIMES_29_131 = true := by decide +kernel
theorem ok_h2_e214_5_2_7_ge5 : checkE7Loop (3 * 5 ^ 2) (4 * 31) 21 (7 ^ 5) (powSum 7 5) = true := by decide +kernel
theorem ok_h2_e214_5_4_7_1 : checkW3 (3 * 5 ^ 4 * 7) (4 * 781 * 8) PRIMES_19_73 = true := by decide +kernel
theorem ok_h2_e214_5_4_7_4 : checkW3 (3 * 5 ^ 4 * 7 ^ 4) (4 * 781 * 2801) PRIMES_29_131 = true := by decide +kernel
theorem ok_h2_e214_5_4_7_ge5 : checkE7Loop (3 * 5 ^ 4) (4 * 781) 21 (7 ^ 5) (powSum 7 5) = true := by decide +kernel
theorem ok_h2_e214_5_6 : checkE7Loop (3 * 5 ^ 6) (4 * powSum 5 6) 25 (7 ^ 1) (powSum 7 1) = true := by decide +kernel
theorem ok_h2_e214_5_8 : checkE7Loop (3 * 5 ^ 8) (4 * powSum 5 8) 25 (7 ^ 1) (powSum 7 1) = true := by decide +kernel
theorem ok_h2_e214_5_ge10 : checkE5Loop 11 (5 ^ (2 * 5)) (powSum 5 (2 * 5)) = true := by decide +kernel

/- ### Soundness lemmas for Section 4 -/

lemma shiftLeft_one_eq (d : ℕ) : (1 : ℕ) <<< d = 2 ^ d := by
  rw [Nat.shiftLeft_eq, one_mul]

lemma checkE7Pow_sound : ∀ (fuel : ℕ) {w6 s6 p7 k : ℕ},
    1 ≤ p7 → checkE7Pow w6 s6 p7 fuel (p7 ^ k) (powSum p7 k) = true →
    ∀ e7', k ≤ e7' → w6 * p7 ^ e7' < LIMIT →
    2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7' →
    (∀ j, k ≤ j → j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j)) →
    s6 * powSum p7 e7' - 2 * (w6 * p7 ^ e7') ≠ 2 ∧
    s6 * powSum p7 e7' - 2 * (w6 * p7 ^ e7') ≠ 14
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkE7Pow] at h
  | fuel + 1, w6, s6, p7, k, hp7, h, e7', hke, hlim, hab, hdef_prev => by
    simp only [checkE7Pow] at h
    have hlim_k : w6 * p7 ^ k < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7 hke)) hlim
    have hbl1 : Nat.ble LIMIT (w6 * p7 ^ k) = false := ble_false (by omega)
    rw [hbl1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : e7' = k
    · subst heq
      have hlt : Nat.blt (2 * w6 * p7 ^ e7') (s6 * powSum p7 e7') = true := by
        rw [Nat.blt_eq]; linarith
      rw [hlt] at h; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      have heq_mul : 2 * w6 * p7 ^ e7' = 2 * (w6 * p7 ^ e7') := by ring
      rw [heq_mul] at h
      exact ⟨fun h2 => by have := h.1; rw [h2] at this; exact absurd this (by decide),
        fun h14 => by have := h.2; rw [h14] at this; exact absurd this (by decide)⟩
    · have hdef_k := hdef_prev k le_rfl (by omega)
      have hbl2 : Nat.blt (2 * w6 * p7 ^ k) (s6 * powSum p7 k) = false := blt_false (by linarith)
      rw [hbl2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnext : checkE7Pow w6 s6 p7 fuel (p7 ^ (k + 1)) (powSum p7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h
      exact checkE7Pow_sound fuel hp7 hnext e7' (by omega) hlim hab
        (fun j hj1 hj2 => hdef_prev j (by omega) hj2)

lemma checkW6_sound {w6 s6 p6 p7 e7' : ℕ}
    (hp7 : p7.Prime) (hp67 : p6 < p7) (he7' : 1 ≤ e7') (hs6_ge14 : 14 ≤ s6)
    (hdef6 : s6 < 2 * w6) (hlim : w6 * p7 ^ e7' < LIMIT)
    (hab : 2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7')
    (hdef_prev : ∀ j, j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j))
    (hchk : checkW6 w6 s6 p6 = true) :
    s6 * powSum p7 e7' - 2 * (w6 * p7 ^ e7') ≠ 2 ∧
    s6 * powSum p7 e7' - 2 * (w6 * p7 ^ e7') ≠ 14 := by
  simp only [checkW6] at hchk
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
    rw [hE]
    have hdp_lt : d6 * p7 < s6 := by
      have hw : 2 * w6 = s6 + d6 := by omega
      nlinarith
    have hmod_ne : (s6 - 2) % d6 ≠ 0 ∧ (s6 - 14) % d6 ≠ 0 := by
      by_cases h14 : 14 ≤ d6
      · rw [Nat.ble_eq.mpr h14] at hok1
        simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hok1
        have hne0 : (s6 - 2) % d6 ≠ 0 := fun h0 => by
          have := hok1.1; rw [h0] at this; exact absurd this (by decide)
        have hne12 : (s6 - 2) % d6 ≠ 12 := fun h12 => by
          have := hok1.2; rw [h12] at this; exact absurd this (by decide)
        refine ⟨hne0, ?_⟩
        intro h0
        have heq : s6 - 2 = (s6 - 14) + 12 := by omega
        have h12 : (s6 - 2) % d6 = 12 := by
          rw [heq, Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        exact hne12 h12
      · have hbf : Nat.ble 14 d6 = false := ble_false (by omega)
        rw [hbf] at hok1
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hok1
        exact ⟨fun h0 => by have := hok1.1; rw [h0] at this; exact absurd this (by decide),
          fun h0 => by have := hok1.2; rw [h0] at this; exact absurd this (by decide)⟩
    refine ⟨?_, ?_⟩
    · intro h2
      have : s6 - 2 = d6 * p7 := by omega
      exact hmod_ne.1 (by rw [this]; exact Nat.mul_mod_right d6 p7)
    · intro h14
      have : s6 - 14 = d6 * p7 := by omega
      exact hmod_ne.2 (by rw [this]; exact Nat.mul_mod_right d6 p7)
  · have he2 : 2 ≤ e7' := by omega
    have huq : d6 * p7 < 2 * w6 ∧ 2 * w6 < d6 * (p7 + 1) :=
      unique_q_bounds hp7 he2 hdef6 hab (hdef_prev (e7' - 1) (by omega))
    have hmod_ne0 : (2 * w6) % d6 ≠ 0 := by
      intro h0
      have hdiv := Nat.div_add_mod (2 * w6) d6
      rw [h0, add_zero] at hdiv
      have h1 : d6 * p7 < d6 * (2 * w6 / d6) := by omega
      have h2 : d6 * (2 * w6 / d6) < d6 * (p7 + 1) := by omega
      have := Nat.lt_of_mul_lt_mul_left h1
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hq_eq : (2 * w6) / d6 = p7 := by
      have hdiv := Nat.div_add_mod (2 * w6) d6
      have hmr := Nat.mod_lt (2 * w6) hd6_pos
      have h1 : d6 * p7 < d6 * ((2 * w6) / d6 + 1) := by
        have : d6 * ((2 * w6) / d6 + 1) = d6 * ((2 * w6) / d6) + d6 := by ring
        omega
      have h2 : d6 * ((2 * w6) / d6) < d6 * (p7 + 1) := by omega
      have := Nat.lt_of_mul_lt_mul_left h1
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hlim_q2 : w6 * p7 * p7 < LIMIT := by
      have hsq : p7 * p7 ≤ p7 ^ e7' := by rw [← sq]; exact Nat.pow_le_pow_right hp7.pos he2
      have : w6 * p7 * p7 ≤ w6 * p7 ^ e7' := by
        calc w6 * p7 * p7 = w6 * (p7 * p7) := by ring
          _ ≤ w6 * p7 ^ e7' := Nat.mul_le_mul_left w6 hsq
      omega
    have hlim_p6 : w6 * p6 * p6 < LIMIT := by
      have : w6 * p6 * p6 ≤ w6 * p7 * p7 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left w6 (le_of_lt hp67)) (le_of_lt hp67)
      omega
    have hb1 : Nat.ble LIMIT (w6 * p6 * p6) = false := ble_false (by omega)
    have hb2 : Nat.beq ((2 * w6) % d6) 0 = false := beq_false hmod_ne0
    have hb3 : Nat.ble p7 p6 = false := ble_false (by omega)
    have hb4 : Nat.ble LIMIT (w6 * p7 * p7) = false := ble_false (by omega)
    rw [hb1] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    rw [hb2] at hok2; simp only [Bool.false_eq_true, ↓reduceIte, hq_eq] at hok2
    rw [hb3] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    rw [hb4] at hok2; simp only [Bool.false_eq_true, ↓reduceIte] at hok2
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
    · simp only [checkP6E1Block]
      have hgtj : hi < startB + 210 * j := by nlinarith
      rw [Nat.blt_eq.mpr hgtj]; rfl
    · have hbf : Nat.blt hi (startB + 210 * b) = false := blt_false (by omega)
      rw [hbf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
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
    · simp only [checkP6E2Block]
      have hgtj : hi < startB + 30 * j := by nlinarith
      rw [Nat.blt_eq.mpr hgtj]; rfl
    · have hbf : Nat.blt hi (startB + 30 * b) = false := blt_false (by omega)
      rw [hbf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
      by_cases hmid : j < b + 2 ^ d
      · exact checkP6E2Tree_sound d b h.1 j hj1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        exact checkP6E2Tree_sound d (b + 2 ^ d) h.2 j (by omega) (by omega)

lemma checkP6E3Pow_sound : ∀ (fuel : ℕ) {w5 s5 p6 k : ℕ},
    1 ≤ p6 → checkP6E3Pow w5 s5 p6 fuel (p6 ^ k) (powSum p6 k) = true →
    ∀ e6, k ≤ e6 → w5 * p6 ^ e6 * (p6 + 2) < LIMIT →
    powSum p6 e6 % 3 ≠ 0 → powSum p6 e6 % 5 ≠ 0 →
    checkW6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP6E3Pow] at h
  | fuel + 1, w5, s5, p6, k, hp6, h, e6, hke, hlim, hm3, hm5 => by
    simp only [checkP6E3Pow] at h
    have hlim_k : w5 * p6 ^ k * (p6 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (p6 + 2) (Nat.mul_le_mul_left w5 (Nat.pow_le_pow_right hp6 hke))) hlim
    have hbl : Nat.ble LIMIT (w5 * p6 ^ k * (p6 + 2)) = false := ble_false (by omega)
    rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e6 = k
    · subst heq
      have hf : (Nat.beq (powSum p6 e6 % 3) 0 || Nat.beq (powSum p6 e6 % 5) 0) = false := by
        rw [beq_false hm3, beq_false hm5]; rfl
      have h1 := h.1; rw [hf] at h1; simpa using h1
    · have hnext : checkP6E3Pow w5 s5 p6 fuel (p6 ^ (k + 1)) (powSum p6 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP6E3Pow_sound fuel hp6 hnext e6 (by omega) hlim hm3 hm5

lemma checkP6E3Tree_sound : ∀ (d i : ℕ) {w5 s5 lo hi : ℕ},
    checkP6E3Tree w5 s5 lo hi d i = true →
    ∀ j, i ≤ j → j < i + 2 ^ d →
    let p6 := lo + 2 * j
    p6 ≤ hi → p6 % 3 ≠ 0 → p6 % 5 ≠ 0 → p6 % 7 ≠ 0 → p6 % 11 ≠ 0 →
    p6 % 13 ≠ 0 → p6 % 17 ≠ 0 → p6 % 19 ≠ 0 →
    w5 * p6 * p6 * p6 * (p6 + 2) < LIMIT →
    checkP6E3Pow w5 s5 p6 20 (p6 ^ 3) (powSum p6 3) = true
  | 0, i, w5, s5, lo, hi, h, j, hj1, hj2, hhi, h3, h5, h7, h11, h13, h17, h19, hlim => by
    have : j = i := by omega
    subst this
    simp only [checkP6E3Tree] at h
    set p6 := lo + 2 * j
    have hb1 : Nat.blt hi p6 = false := blt_false (by omega)
    have hb2 : (Nat.beq (p6 % 3) 0 || Nat.beq (p6 % 5) 0 || Nat.beq (p6 % 7) 0 ||
        Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 ||
        Nat.beq (p6 % 19) 0) = false := by
      rw [beq_false h3, beq_false h5, beq_false h7, beq_false h11,
        beq_false h13, beq_false h17, beq_false h19]; rfl
    have hb3 : Nat.ble LIMIT (w5 * p6 * p6 * p6 * (p6 + 2)) = false := ble_false (by omega)
    rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [hb3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hp3 : p6 * p6 * p6 = p6 ^ 3 := by ring
    have hs3 : p6 ^ 3 + p6 * p6 + p6 + 1 = powSum p6 3 := by simp [powSum]; ring
    rw [hp3, hs3] at h
    exact h
  | d + 1, i, w5, s5, lo, hi, h, j, hj1, hj2, hhi, h3, h5, h7, h11, h13, h17, h19, hlim => by
    simp only [checkP6E3Tree] at h
    have hle_i : lo + 2 * i ≤ hi := by omega
    have hbf : Nat.blt hi (lo + 2 * i) = false := blt_false (by omega)
    rw [hbf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
    by_cases hmid : j < i + 2 ^ d
    · exact checkP6E3Tree_sound d i h.1 j hj1 hmid hhi h3 h5 h7 h11 h13 h17 h19 hlim
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      exact checkP6E3Tree_sound d (i + 2 ^ d) h.2 j (by omega) (by omega) hhi h3 h5 h7 h11 h13 h17 h19 hlim

lemma mem_mod210_e1 {r : ℕ} (hr : r < 210)
    (h2 : r % 2 ≠ 0) (h3 : (r + 1) % 3 ≠ 0) (h3' : r % 3 ≠ 0)
    (h5 : (r + 1) % 5 ≠ 0) (h5' : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    r ∈ MOD210_E1 := by
  interval_cases r <;> first | decide | omega

lemma mem_mod30_e2 {r : ℕ} (hr : r < 30)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h3q : (r * r + r + 1) % 3 ≠ 0) (h5 : r % 5 ≠ 0) :
    r ∈ MOD30_E2 := by
  interval_cases r <;> first | decide | omega

lemma mem_mod30_odd {r : ℕ} (hr : r < 30)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) :
    r ∈ MOD30_ODD := by
  interval_cases r <;> first | decide | omega

lemma mem_mod210_e1_of_nat {p : ℕ}
    (h2 : p % 2 ≠ 0) (h3 : (p + 1) % 3 ≠ 0) (h3' : p % 3 ≠ 0)
    (h5 : (p + 1) % 5 ≠ 0) (h5' : p % 5 ≠ 0) (h7 : p % 7 ≠ 0) :
    p % 210 ∈ MOD210_E1 :=
  mem_mod210_e1 (Nat.mod_lt p (by decide)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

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

lemma prime_gt19_mods {p : ℕ} (hp : p.Prime) (hgt : 19 < p) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧
    p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧ p % 17 ≠ 0 ∧ p % 19 ≠ 0 := by
  have hnot : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := fun q hq hlt h0 => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h0); omega
  exact ⟨hnot 2 (by decide) (by omega), hnot 3 Nat.prime_three (by omega),
    hnot 5 Nat.prime_five (by omega), hnot 7 (by decide) (by omega),
    hnot 11 (by decide) (by omega), hnot 13 (by decide) (by omega),
    hnot 17 (by decide) (by omega), hnot 19 (by decide) (by omega)⟩

lemma checkW5_sound {w5 s5 p5 p6 e6 p7 e7' : ℕ}
    (hp5 : p5.Prime) (hp5_ge : 23 ≤ p5) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp56 : p5 < p6) (hp67 : p6 < p7) (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hdef5 : s5 < 2 * w5) (hdef6 : s5 * powSum p6 e6 < 2 * (w5 * p6 ^ e6))
    (hlim : w5 * p6 ^ e6 * p7 ^ e7' < LIMIT)
    (hab : 2 * (w5 * p6 ^ e6 * p7 ^ e7') < s5 * powSum p6 e6 * powSum p7 e7')
    (hm3 : powSum p6 e6 % 3 ≠ 0) (hm5 : powSum p6 e6 % 5 ≠ 0)
    (hchk : checkW5 w5 s5 p5 = true) :
    checkW6 (w5 * p6 ^ e6) (s5 * powSum p6 e6) p6 = true := by
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_mods := prime_gt19_mods hp6 (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hodd56 : p5 + 2 ≤ p6 := by omega
  have hodd67 : p6 + 2 ≤ p7 := by omega
  have hlim_5 : w5 * (p5 + 2) * (p5 + 4) < LIMIT := by
    have h1 : p5 + 2 ≤ p6 ^ e6 := le_trans hodd56 (Nat.le_self_pow (by omega) p6)
    have h2 : p5 + 4 ≤ p7 ^ e7' := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
    have h3 : w5 * (p5 + 2) * (p5 + 4) ≤ w5 * p6 ^ e6 * p7 ^ e7' :=
      Nat.mul_le_mul (Nat.mul_le_mul_left w5 h1) h2
    omega
  simp only [checkW5] at hchk
  have hbl1 : Nat.ble (2 * w5) s5 = false := ble_false (by omega)
  have hbl2 : Nat.ble LIMIT (w5 * (p5 + 2) * (p5 + 4)) = false := ble_false (by omega)
  rw [hbl1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [hbl2] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨⟨hok1, hok2⟩, hok3⟩ := hchk
  set d5 := 2 * w5 - s5
  have hd5_pos : 0 < d5 := by omega
  have hlo1_le : max (p5 + 2) (s5 / d5 + 1) ≤ p6 := by
    have hlow : s5 < d5 * p6 := deficient_lower_p hp6.pos he6 hdef5 hdef6
    have hdiv := Nat.div_add_mod s5 d5
    have hmr := Nat.mod_lt s5 hd5_pos
    have : s5 / d5 < p6 := by
      have h1 : d5 * (s5 / d5) < d5 * p6 := by omega
      exact Nat.lt_of_mul_lt_mul_left h1
    omega
  have hab2 := ab_tail2 hp6.one_lt hp7.one_lt (by omega : 1 < p6) (by omega : 1 < p6 + 2)
    le_rfl hodd67 hab
  have hd5_ub : d5 * (p6 - 1) < 2 * s5 := d_bound_tail2 hdef5 (by omega : 3 ≤ p6) hab2
  have hp6_le_d5 : p6 ≤ (2 * s5) / d5 + 1 := by
    have hdiv := Nat.div_add_mod (2 * s5) d5
    have hmr := Nat.mod_lt (2 * s5) hd5_pos
    have h1 : d5 * (p6 - 1) < d5 * ((2 * s5) / d5 + 1) := by
      have : d5 * ((2 * s5) / d5 + 1) = d5 * ((2 * s5) / d5) + d5 := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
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
    have hdiv := Nat.div_add_mod LIMIT w5
    have hmr := Nat.mod_lt LIMIT hw5_pos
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
  rcases (show e6 = 1 ∨ e6 = 2 ∨ 3 ≤ e6 by omega) with rfl | rfl | he6_3
  · -- e6 = 1
    have hlim_lo1 : w5 * lo1 * (lo1 + 2) < LIMIT := by
      have h1 : w5 * lo1 * (lo1 + 2) ≤ w5 * p6 ^ 1 * p7 ^ e7' := by
        rw [pow_one]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left w5 hlo1_le)
          (le_trans (by omega : lo1 + 2 ≤ p7) (Nat.le_self_pow (by omega) p7))
      omega
    have hok1' := hok1.2
    have hbf1 : Nat.blt ub1 lo1 = false := blt_false (by omega)
    have hbf2 : Nat.ble LIMIT (w5 * lo1 * (lo1 + 2)) = false := ble_false (by omega)
    rw [hbf1] at hok1'; simp only [Bool.false_eq_true, ↓reduceIte] at hok1'
    rw [hbf2] at hok1'; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
      shiftLeft_one_eq] at hok1'
    set startB1 := (lo1 / 210) * 210
    set cnt1 := (ub1 - startB1) / 210 + 1
    set dep1 := ilog2 cnt1 + 1
    have hstart_le : startB1 ≤ p6 := by
      have := Nat.div_add_mod lo1 210
      dsimp [startB1]; omega
    set j := (p6 - startB1) / 210
    set r := (p6 - startB1) % 210
    have hdiv_j : startB1 + 210 * j + r = p6 := by
      have := Nat.div_add_mod (p6 - startB1) 210
      dsimp [j, r]; omega
    have hj_lt : j < 2 ^ dep1 := by
      have : 210 * j < 210 * 2 ^ dep1 := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hblk := checkP6E1Tree_sound dep1 0 hok1'.2 j (Nat.zero_le j) (by simpa using hj_lt)
    have hbase_le : startB1 + 210 * j ≤ ub1 := by omega
    simp only [checkP6E1Block, blt_false hbase_le, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true] at hblk
    have hr_mod : r = p6 % 210 := by
      have h1 : p6 = 210 * (lo1 / 210 + j) + r := by dsimp [startB1] at hdiv_j; linarith
      have hr_lt : r < 210 := Nat.mod_lt _ (by decide)
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hps1 : powSum p6 1 = p6 + 1 := by simp [powSum]
    rw [hps1] at hm3 hm5
    have hr_mem : r ∈ MOD210_E1 := by
      rw [hr_mod]
      exact mem_mod210_e1_of_nat hp6_mods.1 hm3 hp6_mods.2.1 hm5 hp6_mods.2.2.1 hp6_mods.2.2.2.1
    have hres := hblk r hr_mem
    rw [hdiv_j] at hres
    have hlim_p6 : w5 * p6 * (p6 + 2) < LIMIT := by
      have : w5 * p6 * (p6 + 2) ≤ w5 * p6 ^ 1 * p7 ^ e7' := by
        rw [pow_one]
        exact Nat.mul_le_mul_left _ (le_trans hodd67 (Nat.le_self_pow (by omega) p7))
      omega
    have hf1 : (Nat.blt p6 lo1 || Nat.blt ub1 p6) = false := by
      rw [blt_false (by omega), blt_false (by omega)]; rfl
    have hf2 : (Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 || Nat.beq (p6 % 17) 0 ||
        Nat.beq (p6 % 19) 0) = false := by
      rw [beq_false hp6_mods.2.2.2.2.1, beq_false hp6_mods.2.2.2.2.2.1,
        beq_false hp6_mods.2.2.2.2.2.2.1, beq_false hp6_mods.2.2.2.2.2.2.2]; rfl
    have hf3 : Nat.ble LIMIT (w5 * p6 * (p6 + 2)) = false := ble_false (by omega)
    rw [hf1] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [hf2] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [hf3] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [pow_one, hps1]; exact hres
  · -- e6 = 2
    have hlim_lo2 : w5 * lo1 * lo1 * (lo1 + 2) < LIMIT := by
      have h1 : w5 * lo1 * lo1 * (lo1 + 2) ≤ w5 * p6 ^ 2 * p7 ^ e7' := by
        calc w5 * lo1 * lo1 * (lo1 + 2)
            = w5 * (lo1 * lo1) * (lo1 + 2) := by ring
          _ ≤ w5 * (p6 * p6) * (p6 + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left w5 (Nat.mul_le_mul hlo1_le hlo1_le)) (by omega)
          _ ≤ w5 * p6 ^ 2 * p7 ^ e7' := by
              rw [sq]; exact Nat.mul_le_mul_left _ (le_trans hodd67 (Nat.le_self_pow (by omega) p7))
      omega
    have hbf0 : Nat.ble LIMIT (w5 * lo1 * lo1 * (lo1 + 2)) = false := ble_false (by omega)
    rw [hbf0] at hok2; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok2
    set lim2 := LIMIT / (w5 * lo1) + 1
    set sq2 := isqrtCeil lim2
    set ub2 := min ub1 sq2
    have hw5lo_pos : 0 < w5 * lo1 := Nat.mul_pos hw5_pos (by omega)
    have hp6_sq2_lt : p6 * p6 < lim2 := by
      have h1 : (w5 * lo1) * (p6 * p6) < LIMIT := by
        calc (w5 * lo1) * (p6 * p6)
            = w5 * (p6 * p6) * lo1 := by ring
          _ ≤ w5 * p6 ^ 2 * p7 ^ e7' := by
              rw [sq]
              exact Nat.mul_le_mul_left _ (le_trans (by omega : lo1 ≤ p7) (Nat.le_self_pow (by omega) p7))
          _ < LIMIT := hlim
      have hdiv := Nat.div_add_mod LIMIT (w5 * lo1)
      have hmr := Nat.mod_lt LIMIT hw5lo_pos
      have : (w5 * lo1) * (p6 * p6) < (w5 * lo1) * (LIMIT / (w5 * lo1) + 1) := by
        have : (w5 * lo1) * (LIMIT / (w5 * lo1) + 1) = (w5 * lo1) * (LIMIT / (w5 * lo1)) + w5 * lo1 := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hsq2_ge : lim2 ≤ sq2 * sq2 := Nat.ble_eq.mp hok2.1
    have hp6_le_sq2 : p6 ≤ sq2 := by
      by_contra hgt; push Not at hgt
      have : sq2 * sq2 < p6 * p6 := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
    have hp6_le_ub2 : p6 ≤ ub2 := le_min hp6_le_ub1 hp6_le_sq2
    have hok2' := hok2.2
    have hbf1 : Nat.blt ub2 lo1 = false := blt_false (by omega)
    rw [hbf1] at hok2'; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
      shiftLeft_one_eq] at hok2'
    set startB2 := (lo1 / 30) * 30
    set cnt2 := (ub2 - startB2) / 30 + 1
    set dep2 := ilog2 cnt2 + 1
    have hstart_le : startB2 ≤ p6 := by
      have := Nat.div_add_mod lo1 30
      dsimp [startB2]; omega
    set j := (p6 - startB2) / 30
    set r := (p6 - startB2) % 30
    have hdiv_j : startB2 + 30 * j + r = p6 := by
      have := Nat.div_add_mod (p6 - startB2) 30
      dsimp [j, r]; omega
    have hj_lt : j < 2 ^ dep2 := by
      have : 30 * j < 30 * 2 ^ dep2 := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hblk := checkP6E2Tree_sound dep2 0 hok2'.2 j (Nat.zero_le j) (by simpa using hj_lt)
    have hbase_le : startB2 + 30 * j ≤ ub2 := by omega
    simp only [checkP6E2Block, blt_false hbase_le, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true] at hblk
    have hr_mod : r = p6 % 30 := by
      have h1 : p6 = 30 * (lo1 / 30 + j) + r := by dsimp [startB2] at hdiv_j; linarith
      have hr_lt : r < 30 := Nat.mod_lt _ (by decide)
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hps2 : powSum p6 2 = p6 * p6 + p6 + 1 := by simp [powSum]; ring
    rw [hps2] at hm3
    have hr_mem : r ∈ MOD30_E2 := by
      rw [hr_mod]
      exact mem_mod30_e2_of_nat hp6_mods.1 hp6_mods.2.1 hm3 hp6_mods.2.2.1
    have hres := hblk r hr_mem
    rw [hdiv_j] at hres
    have hlim_p6 : w5 * p6 * p6 * (p6 + 2) < LIMIT := by
      have : w5 * p6 * p6 * (p6 + 2) ≤ w5 * p6 ^ 2 * p7 ^ e7' := by
        calc w5 * p6 * p6 * (p6 + 2) = w5 * (p6 * p6) * (p6 + 2) := by ring
          _ ≤ w5 * p6 ^ 2 * p7 ^ e7' := by
              rw [sq]; exact Nat.mul_le_mul_left _ (le_trans hodd67 (Nat.le_self_pow (by omega) p7))
      omega
    have hf1 : (Nat.blt p6 lo1 || Nat.blt ub2 p6) = false := by
      rw [blt_false (by omega), blt_false (by omega)]; rfl
    have hf2 : (Nat.beq (p6 % 7) 0 || Nat.beq (p6 % 11) 0 || Nat.beq (p6 % 13) 0 ||
        Nat.beq (p6 % 17) 0 || Nat.beq (p6 % 19) 0) = false := by
      rw [beq_false hp6_mods.2.2.2.1, beq_false hp6_mods.2.2.2.2.1,
        beq_false hp6_mods.2.2.2.2.2.1, beq_false hp6_mods.2.2.2.2.2.2.1,
        beq_false hp6_mods.2.2.2.2.2.2.2]; rfl
    have hf3 : Nat.ble LIMIT (w5 * p6 * p6 * (p6 + 2)) = false := ble_false (by omega)
    rw [hf1] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [hf2] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    rw [hf3] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
    have hsq : w5 * p6 ^ 2 = w5 * p6 * p6 := by ring
    rw [hsq, hps2]; exact hres
  · -- e6 >= 3
    set lo3 := if Nat.beq (lo1 % 2) 0 then lo1 + 1 else lo1
    have hlo3_odd : lo3 % 2 = 1 := by
      dsimp [lo3]; split <;> rename_i h
      · rw [Nat.beq_eq] at h; omega
      · have hne : lo1 % 2 ≠ 0 := fun h0 => h (Nat.beq_eq.mpr h0); omega
    have hlo3_le : lo3 ≤ p6 := by
      dsimp [lo3]; split <;> rename_i h
      · rw [Nat.beq_eq] at h; omega
      · exact hlo1_le
    have hlim_lo3 : w5 * lo3 * lo3 * lo3 * (lo3 + 2) < LIMIT := by
      have h3p : p6 ^ 3 ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos he6_3
      have hle : w5 * lo3 * lo3 * lo3 * (lo3 + 2) ≤ w5 * p6 ^ e6 * p7 ^ e7' := by
        calc w5 * lo3 * lo3 * lo3 * (lo3 + 2)
            = w5 * (lo3 * lo3 * lo3) * (lo3 + 2) := by ring
          _ ≤ w5 * (p6 * p6 * p6) * (p6 + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left w5 (Nat.mul_le_mul (Nat.mul_le_mul hlo3_le hlo3_le) hlo3_le)) (by omega)
          _ = w5 * p6 ^ 3 * (p6 + 2) := by ring
          _ ≤ w5 * p6 ^ e6 * p7 ^ e7' :=
              Nat.mul_le_mul (Nat.mul_le_mul_left w5 h3p) (le_trans hodd67 (Nat.le_self_pow (by omega) p7))
      omega
    have hbf0 : Nat.ble LIMIT (w5 * lo3 * lo3 * lo3 * (lo3 + 2)) = false := ble_false (by omega)
    rw [hbf0] at hok3; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok3
    set lim3 := LIMIT / (w5 * lo3 * lo3) + 1
    set sq3 := isqrtCeil lim3
    set ub3 := min ub1 sq3
    have hw5lo3_pos : 0 < w5 * lo3 * lo3 := Nat.mul_pos (Nat.mul_pos hw5_pos (by omega)) (by omega)
    have hp6_sq3_lt : p6 * p6 < lim3 := by
      have h1 : (w5 * lo3 * lo3) * (p6 * p6) < LIMIT := by
        have h3p : p6 ^ 3 ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos he6_3
        calc (w5 * lo3 * lo3) * (p6 * p6)
            ≤ w5 * (p6 * p6) * (p6 * p6) := by
                have := Nat.mul_le_mul_left w5 (Nat.mul_le_mul hlo3_le hlo3_le)
                have h2 := Nat.mul_le_mul_right (p6 * p6) this
                linarith only [h2, show w5 * lo3 * lo3 * (p6 * p6) = w5 * (lo3 * lo3) * (p6 * p6) by ring]
          _ = w5 * p6 ^ 3 * p6 := by ring
          _ ≤ w5 * p6 ^ e6 * p7 ^ e7' :=
              Nat.mul_le_mul (Nat.mul_le_mul_left w5 h3p) (le_trans (le_of_lt hp67) (Nat.le_self_pow (by omega) p7))
          _ < LIMIT := hlim
      have hdiv := Nat.div_add_mod LIMIT (w5 * lo3 * lo3)
      have hmr := Nat.mod_lt LIMIT hw5lo3_pos
      have : (w5 * lo3 * lo3) * (p6 * p6) < (w5 * lo3 * lo3) * (LIMIT / (w5 * lo3 * lo3) + 1) := by
        have : (w5 * lo3 * lo3) * (LIMIT / (w5 * lo3 * lo3) + 1) =
            (w5 * lo3 * lo3) * (LIMIT / (w5 * lo3 * lo3)) + w5 * lo3 * lo3 := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hsq3_ge : lim3 ≤ sq3 * sq3 := Nat.ble_eq.mp hok3.1
    have hp6_le_sq3 : p6 ≤ sq3 := by
      by_contra hgt; push Not at hgt
      have : sq3 * sq3 < p6 * p6 := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
    have hp6_le_ub3 : p6 ≤ ub3 := le_min hp6_le_ub1 hp6_le_sq3
    have hok3' := hok3.2
    have hbf1 : Nat.blt ub3 lo3 = false := blt_false (by omega)
    rw [hbf1] at hok3'; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
      shiftLeft_one_eq] at hok3'
    set cnt3 := (ub3 - lo3) / 2 + 1
    set dep3 := ilog2 cnt3 + 1
    set j := (p6 - lo3) / 2
    have hj_eq : lo3 + 2 * j = p6 := by dsimp [j]; omega
    have hj_lt : j < 2 ^ dep3 := by omega
    have hlim_p6_3 : w5 * p6 * p6 * p6 * (p6 + 2) < LIMIT := by
      have h3p : p6 ^ 3 ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos he6_3
      have hle : w5 * p6 * p6 * p6 * (p6 + 2) ≤ w5 * p6 ^ e6 * p7 ^ e7' := by
        calc w5 * p6 * p6 * p6 * (p6 + 2) = w5 * p6 ^ 3 * (p6 + 2) := by ring
          _ ≤ w5 * p6 ^ e6 * p7 ^ e7' :=
              Nat.mul_le_mul (Nat.mul_le_mul_left w5 h3p) (le_trans hodd67 (Nat.le_self_pow (by omega) p7))
      omega
    have hpow3 := checkP6E3Tree_sound dep3 0 hok3'.2 j (Nat.zero_le j) (by simpa using hj_lt)
      (by rw [hj_eq]; exact hp6_le_ub3)
      (by rw [hj_eq]; exact hp6_mods.2.1) (by rw [hj_eq]; exact hp6_mods.2.2.1)
      (by rw [hj_eq]; exact hp6_mods.2.2.2.1) (by rw [hj_eq]; exact hp6_mods.2.2.2.2.1)
      (by rw [hj_eq]; exact hp6_mods.2.2.2.2.2.1) (by rw [hj_eq]; exact hp6_mods.2.2.2.2.2.2.1)
      (by rw [hj_eq]; exact hp6_mods.2.2.2.2.2.2.2) (by rw [hj_eq]; exact hlim_p6_3)
    rw [hj_eq] at hpow3
    have hlim_e6 : w5 * p6 ^ e6 * (p6 + 2) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans hodd67 (Nat.le_self_pow (by omega) p7))) hlim
    exact checkP6E3Pow_sound 20 hp6.pos hpow3 e6 he6_3 hlim_e6 hm3 hm5

lemma checkP5Pow_sound : ∀ (fuel : ℕ) {w4 s4 p5 k : ℕ},
    1 ≤ p5 → checkP5Pow w4 s4 p5 fuel (p5 ^ k) (powSum p5 k) = true →
    ∀ e5', k ≤ e5' → w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) < LIMIT →
    powSum p5 e5' % 3 ≠ 0 → powSum p5 e5' % 5 ≠ 0 →
    checkW5 (w4 * p5 ^ e5') (s4 * powSum p5 e5') p5 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP5Pow] at h
  | fuel + 1, w4, s4, p5, k, hp5, h, e5', hke, hlim, hm3, hm5 => by
    simp only [checkP5Pow] at h
    have hlim_k : w4 * p5 ^ k * (p5 + 2) * (p5 + 4) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp5 hke)))) hlim
    have hbl : Nat.ble LIMIT (w4 * p5 ^ k * (p5 + 2) * (p5 + 4)) = false := ble_false (by omega)
    rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e5' = k
    · subst heq
      have hf : (Nat.beq (powSum p5 e5' % 3) 0 || Nat.beq (powSum p5 e5' % 5) 0) = false := by
        rw [beq_false hm3, beq_false hm5]; rfl
      have h1 := h.1; rw [hf] at h1; simpa using h1
    · have hnext : checkP5Pow w4 s4 p5 fuel (p5 ^ (k + 1)) (powSum p5 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP5Pow_sound fuel hp5 hnext e5' (by omega) hlim hm3 hm5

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
    · simp only [checkP5Block]
      have hgtj : hi5 < startB + 30 * j := by nlinarith
      rw [Nat.blt_eq.mpr hgtj]; rfl
    · have hbf : Nat.blt hi5 (startB + 30 * b) = false := blt_false (by omega)
      rw [hbf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, shiftLeft_one_eq] at h
      by_cases hmid : j < b + 2 ^ d
      · exact checkP5Tree_sound d b h.1 j hj1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        exact checkP5Tree_sound d (b + 2 ^ d) h.2 j (by omega) (by omega)

lemma checkW4_sound {w4 s4 p4 p5 e5' p6 e6 p7 e7' : ℕ}
    (hp4 : p4.Prime) (hp4_19 : 19 ≤ p4) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hdef4 : s4 < 2 * w4) (hlim : w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' < LIMIT)
    (hab : 2 * (w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') < s4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hndvd_s4 : s4 % p5 ≠ 0) (hm3 : powSum p5 e5' % 3 ≠ 0) (hm5 : powSum p5 e5' % 5 ≠ 0)
    (hchk : checkW4 w4 s4 p4 = true) :
    checkW5 (w4 * p5 ^ e5') (s4 * powSum p5 e5') p5 = true := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_mods := prime_gt19_mods hp5 (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hodd45 : p4 + 2 ≤ p5 := by omega
  have hodd56 : p5 + 2 ≤ p6 := by omega
  have hodd67 : p6 + 2 ≤ p7 := by omega
  have hlim4 : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT := by
    have hle : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤ w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4
        (le_trans hodd45 (Nat.le_self_pow (by omega) p5)))
        (le_trans (by omega : p4 + 4 ≤ p6) (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega : p4 + 6 ≤ p7) (Nat.le_self_pow (by omega) p7))
    omega
  simp only [checkW4] at hchk
  have hb1 : Nat.ble (2 * w4) s4 = false := ble_false (by omega)
  have hb2 : Nat.ble LIMIT (w4 * (p4 + 2) * (p4 + 4) * (p4 + 6)) = false := ble_false (by omega)
  rw [hb1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [hb2] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set d4 := 2 * w4 - s4
  have hd4_pos : 0 < d4 := by omega
  have hab3 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt
    (by omega : 1 < p5) (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
    le_rfl hodd56 (by omega) hab
  have hd4_ub : d4 * (p5 - 1) < 3 * s4 := d_bound_tail3 hdef4 (by omega : 3 ≤ p5) hab3
  set ub5 := (3 * s4) / d4 + 1
  set lo5 := p4 + 2
  have hp5_le_ub5 : p5 ≤ ub5 := by
    have hdiv := Nat.div_add_mod (3 * s4) d4
    have hmr := Nat.mod_lt (3 * s4) hd4_pos
    have h1 : d4 * (p5 - 1) < d4 * ((3 * s4) / d4 + 1) := by
      have : d4 * ((3 * s4) / d4 + 1) = d4 * ((3 * s4) / d4) + d4 := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left h1
    dsimp [ub5]; omega
  have hbf3 : Nat.blt ub5 lo5 = false := blt_false (by omega)
  rw [hbf3] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
    shiftLeft_one_eq] at hchk
  set startB := (lo5 / 30) * 30
  set cnt := (ub5 - startB) / 30 + 1
  set dep := ilog2 cnt + 1
  have hstart_le : startB ≤ p5 := by
    have := Nat.div_add_mod lo5 30
    dsimp [startB]; omega
  set j := (p5 - startB) / 30
  set r := (p5 - startB) % 30
  have hdiv_j : startB + 30 * j + r = p5 := by
    have := Nat.div_add_mod (p5 - startB) 30
    dsimp [j, r]; omega
  have hj_lt : j < 2 ^ dep := by
    have : 30 * j < 30 * 2 ^ dep := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hblk := checkP5Tree_sound dep 0 hchk.2 j (Nat.zero_le j) (by simpa using hj_lt)
  have hbase_le : startB + 30 * j ≤ ub5 := by omega
  simp only [checkP5Block, blt_false hbase_le, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true] at hblk
  have hr_mod : r = p5 % 30 := by
    have h1 : p5 = 30 * (lo5 / 30 + j) + r := by dsimp [startB] at hdiv_j; linarith
    have hr_lt : r < 30 := Nat.mod_lt _ (by decide)
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hr_mem : r ∈ MOD30_ODD := by
    rw [hr_mod]
    exact mem_mod30_odd_of_nat hp5_mods.1 hp5_mods.2.1 hp5_mods.2.2.1
  have hres := hblk r hr_mem
  rw [hdiv_j] at hres
  have hnot_q : ∀ q : ℕ, q.Prime → (Nat.blt q p5 && Nat.beq (p5 % q) 0) = false := by
    intro q hq
    by_cases hlt : q < p5
    · have hne : p5 % q ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq hq hp5).mp (Nat.dvd_of_mod_eq_zero h0); omega
      rw [beq_false hne, Bool.and_false]
    · rw [blt_false (by omega), Bool.false_and]
  have hlim_p5 : w4 * p5 * (p5 + 2) * (p5 + 4) < LIMIT := by
    have hle : w4 * p5 * (p5 + 2) * (p5 + 4) ≤ w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4 (Nat.le_self_pow (by omega) p5))
        (le_trans hodd56 (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega : p5 + 4 ≤ p7) (Nat.le_self_pow (by omega) p7))
    omega
  have hf1 : (Nat.blt p5 lo5 || Nat.blt ub5 p5) = false := by
    rw [blt_false (by omega), blt_false (by omega)]; rfl
  have hf2 : Nat.beq (p5 % 7) 0 = false := beq_false hp5_mods.2.2.2.1
  have hf3 : ((Nat.blt 11 p5 && Nat.beq (p5 % 11) 0) ||
      (Nat.blt 13 p5 && Nat.beq (p5 % 13) 0) ||
      (Nat.blt 17 p5 && Nat.beq (p5 % 17) 0) ||
      (Nat.blt 19 p5 && Nat.beq (p5 % 19) 0) ||
      (Nat.blt 23 p5 && Nat.beq (p5 % 23) 0) ||
      (Nat.blt 29 p5 && Nat.beq (p5 % 29) 0) ||
      (Nat.blt 31 p5 && Nat.beq (p5 % 31) 0)) = false := by
    rw [hnot_q 11 (by decide), hnot_q 13 (by decide), hnot_q 17 (by decide),
      hnot_q 19 (by decide), hnot_q 23 (by decide), hnot_q 29 (by decide), hnot_q 31 (by decide)]
    rfl
  have hf4 : Nat.beq (s4 % p5) 0 = false := beq_false hndvd_s4
  have hf5 : Nat.ble LIMIT (w4 * p5 * (p5 + 2) * (p5 + 4)) = false := ble_false (by omega)
  have hf6 : Nat.ble (s4 * p5 * (p5 + 2) * (p5 + 4))
      (2 * w4 * (p5 - 1) * (p5 + 1) * (p5 + 3)) = false := by
    have hab3' : 2 * w4 * (p5 - 1) * (p5 + 1) * (p5 + 3) < s4 * p5 * (p5 + 2) * (p5 + 4) := by
      simpa only [show p5 + 2 - 1 = p5 + 1 by omega, show p5 + 4 - 1 = p5 + 3 by omega] using hab3
    exact ble_false hab3'
  rw [hf1] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [hf2] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [hf3] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [hf4] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [hf5] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  rw [hf6] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  have hlim_e5' : w4 * p5 ^ e5' * (p5 + 2) * (p5 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hodd56 (Nat.le_self_pow (by omega) p6)))
      (le_trans (by omega : p5 + 4 ≤ p7) (Nat.le_self_pow (by omega) p7))) hlim
  have hpow1 : checkP5Pow w4 s4 p5 20 (p5 ^ 1) (powSum p5 1) = true := by simpa [powSum] using hres
  exact checkP5Pow_sound 20 hp5.pos hpow1 e5' he5' hlim_e5' hm3 hm5

lemma checkP4Pow_sound : ∀ (fuel : ℕ) {w3 s3 p4 k : ℕ},
    1 ≤ p4 → checkP4Pow w3 s3 p4 fuel (p4 ^ k) (powSum p4 k) = true →
    ∀ e4, k ≤ e4 → w3 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT →
    powSum p4 e4 % 3 ≠ 0 → powSum p4 e4 % 5 ≠ 0 →
    checkW4 (w3 * p4 ^ e4) (s3 * powSum p4 e4) p4 = true
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by simp [checkP4Pow] at h
  | fuel + 1, w3, s3, p4, k, hp4, h, e4, hke, hlim, hm3, hm5 => by
    simp only [checkP4Pow] at h
    have hlim_k : w3 * p4 ^ k * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4 hke))))) hlim
    have hbl : Nat.ble LIMIT (w3 * p4 ^ k * (p4 + 2) * (p4 + 4) * (p4 + 6)) = false := ble_false (by omega)
    rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e4 = k
    · subst heq
      have hf : (Nat.beq (powSum p4 e4 % 3) 0 || Nat.beq (powSum p4 e4 % 5) 0) = false := by
        rw [beq_false hm3, beq_false hm5]; rfl
      have h1 := h.1; rw [hf] at h1; simpa using h1
    · have hnext : checkP4Pow w3 s3 p4 fuel (p4 ^ (k + 1)) (powSum p4 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkP4Pow_sound fuel hp4 hnext e4 (by omega) hlim hm3 hm5

lemma checkE7Loop_sound : ∀ (fuel : ℕ) {w5b s5b k : ℕ},
    checkE7Loop w5b s5b fuel (7 ^ k) (powSum 7 k) = true →
    ∀ e7, k ≤ e7 → w5b * 7 ^ e7 * 19 * 21 * 23 * 25 < LIMIT →
    powSum 7 e7 % 3 ≠ 0 → powSum 7 e7 % 5 ≠ 0 →
    checkW3 (w5b * 7 ^ e7) (s5b * powSum 7 e7)
      (if Nat.beq (7 ^ e7) 7 then PRIMES_19_73 else PRIMES_29_131) = true
  | 0, _, _, _, h, _, _, _, _, _ => by simp [checkE7Loop] at h
  | fuel + 1, w5b, s5b, k, h, e7, hke, hlim, hm3, hm5 => by
    simp only [checkE7Loop] at h
    have hlim_k : w5b * 7 ^ k * 19 * 21 * 23 * 25 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hke)))))) hlim
    have hbl : Nat.ble LIMIT (w5b * 7 ^ k * 19 * 21 * 23 * 25) = false := ble_false (by omega)
    rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : e7 = k
    · subst heq
      have hf : (Nat.beq (powSum 7 e7 % 3) 0 || Nat.beq (powSum 7 e7 % 5) 0) = false := by
        rw [beq_false hm3, beq_false hm5]; rfl
      have h1 := h.1; rw [hf] at h1; simpa using h1
    · have hnext : checkE7Loop w5b s5b fuel (7 ^ (k + 1)) (powSum 7 (k + 1)) = true := by
        rw [pow_succ, powSum]; exact h.2
      exact checkE7Loop_sound fuel hnext e7 (by omega) hlim hm3 hm5

lemma checkE5Loop_sound : ∀ (fuel : ℕ) {k : ℕ},
    checkE5Loop fuel (5 ^ (2 * k)) (powSum 5 (2 * k)) = true →
    ∀ m, k ≤ m → 3 * 5 ^ (2 * m) * 7 * 19 * 21 * 23 * 25 < LIMIT →
    powSum 5 (2 * m) % 3 ≠ 0 → powSum 5 (2 * m) % 5 ≠ 0 →
    checkE7Loop (3 * 5 ^ (2 * m)) (4 * powSum 5 (2 * m)) 25 (7 ^ 1) (powSum 7 1) = true
  | 0, _, h, _, _, _, _, _ => by simp [checkE5Loop] at h
  | fuel + 1, k, h, m, hkm, hlim, hm3, hm5 => by
    simp only [checkE5Loop] at h
    have hlim_k : 3 * 5 ^ (2 * k) * 7 * 19 * 21 * 23 * 25 < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by omega : 2 * k ≤ 2 * m)))))))) hlim
    have hbl : Nat.ble LIMIT (3 * 5 ^ (2 * k) * 7 * 19 * 21 * 23 * 25) = false := ble_false (by omega)
    rw [hbl] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : m = k
    · subst heq
      have hf : (Nat.beq (powSum 5 (2 * m) % 3) 0 || Nat.beq (powSum 5 (2 * m) % 5) 0) = false := by
        rw [beq_false hm3, beq_false hm5]; rfl
      have h1 := h.1; rw [hf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [show (7 ^ 1 : ℕ) = 7 by decide, show powSum 7 1 = 8 by decide]
      exact h1
    · have hnext : checkE5Loop fuel (5 ^ (2 * (k + 1))) (powSum 5 (2 * (k + 1))) = true := by
        have h1 : 5 ^ (2 * (k + 1)) = 5 ^ (2 * k) * 25 := by
          have : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [this, pow_add]; norm_num
        have h2 : powSum 5 (2 * (k + 1)) = powSum 5 (2 * k) * 25 + 6 := by
          have : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [this, powSum_5_step2]
        rw [h1, h2]; exact h.2
      exact checkE5Loop_sound fuel hnext m (by omega) hlim hm3 hm5

lemma h2_no_E_2_14 {e5 e7 p4 e4 p5 e5' p6 e6 p7 e7' : ℕ}
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hhi : p4 ≤ 131) (h7_1 : e7 = 1 → p4 ≤ 73)
    (h5_2 : 2 ≤ e5 → 19 ≤ p4) (h57_2 : 2 ≤ e5 → 2 ≤ e7 → 29 ≤ p4)
    (hlim : 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' < LIMIT)
    (hab : 2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') <
      4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hdef4 : 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 < 2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4))
    (hdef5 : 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' <
      2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5'))
    (hdef6 : 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 <
      2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6))
    (hdef_prev7 : ∀ j, j < e7' →
      4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 j <
      2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ j))
    (hE_eq : 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7' -
      2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') = 2 ∨
      4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7' -
      2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') = 14) : False := by
  set n := 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7'
  set sn := 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7'
  set E := sn - 2 * n
  have hnot_dvd_sn : ∀ q : ℕ, q ∣ n → ¬ q ∣ E → ¬ q ∣ sn := by
    intro q hqn hqE hqsn
    apply hqE
    have h2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
    exact Nat.dvd_sub hqsn h2n
  have h3_nd : ¬ 3 ∣ sn := hnot_dvd_sn 3
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _) _) _) _)
    (by rcases hE_eq with h | h <;> (rw [h]; decide))
  have h5_nd : ¬ 5 ∣ sn := hnot_dvd_sn 5
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 3) _) _) _) _) _)
    (by rcases hE_eq with h | h <;> (rw [h]; decide))
  have hnd3_factor : ∀ a b, ¬ 3 ∣ a * b → ¬ 3 ∣ a ∧ ¬ 3 ∣ b := fun a b h =>
    ⟨fun ha => h (dvd_mul_of_dvd_left ha b), fun hb => h (dvd_mul_of_dvd_right hb a)⟩
  have hnd5_factor : ∀ a b, ¬ 5 ∣ a * b → ¬ 5 ∣ a ∧ ¬ 5 ∣ b := fun a b h =>
    ⟨fun ha => h (dvd_mul_of_dvd_left ha b), fun hb => h (dvd_mul_of_dvd_right hb a)⟩
  have h3_6 := (hnd3_factor _ _ h3_nd).1
  have h3_5 := (hnd3_factor _ _ h3_6).1; have hm3_6 : powSum p6 e6 % 3 ≠ 0 :=
    fun h => (hnd3_factor _ _ h3_6).2 (Nat.dvd_of_mod_eq_zero h)
  have h3_4 := (hnd3_factor _ _ h3_5).1; have hm3_5' : powSum p5 e5' % 3 ≠ 0 :=
    fun h => (hnd3_factor _ _ h3_5).2 (Nat.dvd_of_mod_eq_zero h)
  have h3_3 := (hnd3_factor _ _ h3_4).1; have hm3_4 : powSum p4 e4 % 3 ≠ 0 :=
    fun h => (hnd3_factor _ _ h3_4).2 (Nat.dvd_of_mod_eq_zero h)
  have h3_2 := (hnd3_factor _ _ h3_3).1; have hm3_7 : powSum 7 e7 % 3 ≠ 0 :=
    fun h => (hnd3_factor _ _ h3_3).2 (Nat.dvd_of_mod_eq_zero h)
  have hm3_5 : powSum 5 e5 % 3 ≠ 0 :=
    fun h => (hnd3_factor _ _ h3_2).2 (Nat.dvd_of_mod_eq_zero h)
  have hd5_6 := (hnd5_factor _ _ h5_nd).1
  have hd5_5 := (hnd5_factor _ _ hd5_6).1; have hm5_6 : powSum p6 e6 % 5 ≠ 0 :=
    fun h => (hnd5_factor _ _ hd5_6).2 (Nat.dvd_of_mod_eq_zero h)
  have hd5_4 := (hnd5_factor _ _ hd5_5).1; have hm5_5' : powSum p5 e5' % 5 ≠ 0 :=
    fun h => (hnd5_factor _ _ hd5_5).2 (Nat.dvd_of_mod_eq_zero h)
  have hd5_3 := (hnd5_factor _ _ hd5_4).1; have hm5_4 : powSum p4 e4 % 5 ≠ 0 :=
    fun h => (hnd5_factor _ _ hd5_4).2 (Nat.dvd_of_mod_eq_zero h)
  have hd5_2 := (hnd5_factor _ _ hd5_3).1; have hm5_7 : powSum 7 e7 % 5 ≠ 0 :=
    fun h => (hnd5_factor _ _ hd5_3).2 (Nat.dvd_of_mod_eq_zero h)
  have hm5_5 : powSum 5 e5 % 5 ≠ 0 :=
    fun h => (hnd5_factor _ _ hd5_2).2 (Nat.dvd_of_mod_eq_zero h)
  -- e5 must be even and >= 2
  have he5_even : e5 % 2 = 0 := by
    by_contra hodd
    have h1 : e5 = 2 * (e5 / 2) + 1 := by omega
    rw [h1] at hm3_5
    exact hm3_5 (powSum_5_odd_mod3 (e5 / 2))
  have he5_ge2 : 2 ≤ e5 := by omega
  have hp4_19 : 19 ≤ p4 := h5_2 he5_ge2
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  -- p4 does not divide s3 and p5 does not divide s4 (else p4 | E or p5 | E, impossible since >= 19 > 14!)
  have hp4_nd_s3 : (4 * powSum 5 e5 * powSum 7 e7) % p4 ≠ 0 := by
    intro h0
    have hd_s3 : p4 ∣ 4 * powSum 5 e5 * powSum 7 e7 := Nat.dvd_of_mod_eq_zero h0
    have hd_sn : p4 ∣ sn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd_s3 _) _) _) _
    have hd_n : p4 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self p4 (by omega)) _) _) _) _
    have hd_E : p4 ∣ E := Nat.dvd_sub hd_sn (dvd_mul_of_dvd_right hd_n 2)
    have hle : p4 ≤ E := Nat.le_of_dvd (by rcases hE_eq with h | h <;> omega) hd_E
    rcases hE_eq with h | h <;> (change E = _ at h; omega)
  have hp5_nd_s4 : (4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4) % p5 ≠ 0 := by
    intro h0
    have hd_s4 : p5 ∣ 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 := Nat.dvd_of_mod_eq_zero h0
    have hd_sn : p5 ∣ sn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd_s4 _) _) _
    have hd_n : p5 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self p5 (by omega)) _) _) _
    have hd_E : p5 ∣ E := Nat.dvd_sub hd_sn (dvd_mul_of_dvd_right hd_n 2)
    have hle : p5 ≤ E := Nat.le_of_dvd (by rcases hE_eq with h | h <;> omega) hd_E
    rcases hE_eq with h | h <;> (change E = _ at h; omega)
  -- Obtain checkW3 for (e5, e7) from our 9 partitioned kernel theorems
  have hlim_e7 : 3 * 5 ^ e5 * 7 ^ e7 * 19 * 21 * 23 * 25 < LIMIT := by
    have hle : 3 * 5 ^ e5 * 7 ^ e7 * 19 * 21 * 23 * 25 ≤ n := by
      dsimp [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (le_trans hp4_19 (Nat.le_self_pow (by omega) p4)))
        (le_trans (by omega : 21 ≤ p5) (Nat.le_self_pow (by omega) p5)))
        (le_trans (by omega : 23 ≤ p6) (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega : 25 ≤ p7) (Nat.le_self_pow (by omega) p7))
    omega
  have hlim_e5 : 3 * 5 ^ e5 * 7 * 19 * 21 * 23 * 25 < LIMIT := by
    have h7p : 7 ≤ 7 ^ e7 := Nat.le_self_pow (by omega) 7
    have hle : 3 * 5 ^ e5 * 7 * 19 * 21 * 23 * 25 ≤ 3 * 5 ^ e5 * 7 ^ e7 * 19 * 21 * 23 * 25 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h7p))))
    omega
  set ps := if Nat.beq (7 ^ e7) 7 then PRIMES_19_73 else PRIMES_29_131
  have hokW3 : checkW3 (3 * 5 ^ e5 * 7 ^ e7) (4 * powSum 5 e5 * powSum 7 e7) ps = true := by
    have h_e7_ne2 : e7 ≠ 2 := fun h => by subst h; exact hm3_7 (by decide)
    have h_e7_ne3 : e7 ≠ 3 := fun h => by subst h; exact hm5_7 (by decide)
    have hp52 : powSum 5 2 = 31 := by decide
    have hp54 : powSum 5 4 = 781 := by decide
    have hp71 : powSum 7 1 = 8 := by decide
    have hp74 : powSum 7 4 = 2801 := by decide
    rcases (show e5 = 2 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 8 ∨ 10 ≤ e5 by omega) with rfl | rfl | rfl | rfl | he5_10
    · rcases (show e7 = 1 ∨ e7 = 4 ∨ 5 ≤ e7 by omega) with rfl | rfl | he7_5
      · have hps_eq : ps = PRIMES_19_73 := by decide
        rw [hps_eq, pow_one, hp52, hp71]; exact ok_h2_e214_5_2_7_1
      · have hps_eq : ps = PRIMES_29_131 := by decide
        rw [hps_eq, hp52, hp74]; exact ok_h2_e214_5_2_7_4
      · dsimp [ps]; rw [hp52]
        exact checkE7Loop_sound 21 ok_h2_e214_5_2_7_ge5 e7 he7_5 hlim_e7 hm3_7 hm5_7
    · rcases (show e7 = 1 ∨ e7 = 4 ∨ 5 ≤ e7 by omega) with rfl | rfl | he7_5
      · have hps_eq : ps = PRIMES_19_73 := by decide
        rw [hps_eq, pow_one, hp54, hp71]; exact ok_h2_e214_5_4_7_1
      · have hps_eq : ps = PRIMES_29_131 := by decide
        rw [hps_eq, hp54, hp74]; exact ok_h2_e214_5_4_7_4
      · dsimp [ps]; rw [hp54]
        exact checkE7Loop_sound 21 ok_h2_e214_5_4_7_ge5 e7 he7_5 hlim_e7 hm3_7 hm5_7
    · exact checkE7Loop_sound 25 ok_h2_e214_5_6 e7 he7 hlim_e7 hm3_7 hm5_7
    · exact checkE7Loop_sound 25 ok_h2_e214_5_8 e7 he7 hlim_e7 hm3_7 hm5_7
    · obtain ⟨m, rfl⟩ : ∃ m, e5 = 2 * m := ⟨e5 / 2, by omega⟩
      have hok_e7 := checkE5Loop_sound 11 (k := 5) ok_h2_e214_5_ge10 m (by omega) hlim_e5 hm3_5 hm5_5
      exact checkE7Loop_sound 25 hok_e7 e7 he7 hlim_e7 hm3_7 hm5_7
  have hp4_mem : p4 ∈ ps := by
    dsimp [ps]
    by_cases h7 : e7 = 1
    · have h7q : Nat.beq (7 ^ e7) 7 = true := by rw [h7]; decide
      rw [h7q]; simp only [↓reduceIte]
      exact (prime_mem_list hp4).2.2.1 hp4_19 (h7_1 h7)
    · have h7ge : 2 ≤ e7 := by omega
      have h7q : Nat.beq (7 ^ e7) 7 = false :=
        beq_false (ne_of_gt (lt_of_lt_of_le (by decide : 7 < 7 ^ 2)
          (Nat.pow_le_pow_right (by decide) h7ge)))
      rw [h7q]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (prime_mem_list hp4).2.2.2 (h57_2 he5_ge2 h7ge) hhi
  have hok_p4_raw := List.all_eq_true.mp hokW3 p4 hp4_mem
  have hf_s3 : Nat.beq ((4 * powSum 5 e5 * powSum 7 e7) % p4) 0 = false := beq_false hp4_nd_s3
  rw [hf_s3] at hok_p4_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hok_p4_raw
  have hok_p4 : checkP4Pow (3 * 5 ^ e5 * 7 ^ e7) (4 * powSum 5 e5 * powSum 7 e7) p4 20
      (p4 ^ 1) (powSum p4 1) = true := by simpa [powSum] using hok_p4_raw
  have hlim4 : 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT := by
    have hle : 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤ n := by
      dsimp [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (le_trans (by omega : p4 + 2 ≤ p5) (Nat.le_self_pow (by omega) p5)))
        (le_trans (by omega : p4 + 4 ≤ p6) (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega : p4 + 6 ≤ p7) (Nat.le_self_pow (by omega) p7))
    omega
  have hokW4 := checkP4Pow_sound 20 hp4.pos hok_p4 e4 he4 hlim4 hm3_4 hm5_4
  have hokW5 := checkW4_sound hp4 hp4_19 hp5 hp6 hp7 hp45 hp56 hp67 he5' he6 he7'
    hdef4 hlim hab hp5_nd_s4 hm3_5' hm5_5' hokW4
  have hp5_ge23 : 23 ≤ p5 := by
    have hne21 : p5 ≠ 21 := fun h => by subst h; norm_num at hp5
    omega
  have hokW6 := checkW5_sound hp5 hp5_ge23 hp6 hp7 hp56 hp67 he6 he7'
    hdef5 hdef6 hlim hab hm3_6 hm5_6 hokW5
  have hs6_ge14 : 14 ≤ 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 := by
    have h2 : 1 ≤ powSum 7 e7 := by cases e7 <;> simp [powSum]
    have h3 : 1 ≤ powSum p4 e4 := by cases e4 <;> simp [powSum]
    have h4 : 1 ≤ powSum p5 e5' := by cases e5' <;> simp [powSum]
    have h5 : 1 ≤ powSum p6 e6 := by cases e6 <;> simp [powSum]
    have h6 : 4 ≤ powSum 5 e5 := by
      have h1 := powSum_one_le_ratio (p := 5) (e := e5) he5
      have hp1 : 1 ≤ 5 ^ (e5 - 1) := Nat.one_le_pow _ 5 (by decide)
      nlinarith
    have h16 : 16 ≤ 4 * powSum 5 e5 := by omega
    have h16_2 : 16 ≤ 4 * powSum 5 e5 * powSum 7 e7 :=
      le_trans h16 (Nat.le_mul_of_pos_right _ h2)
    have h16_3 : 16 ≤ 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 :=
      le_trans h16_2 (Nat.le_mul_of_pos_right _ h3)
    have h16_4 : 16 ≤ 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' :=
      le_trans h16_3 (Nat.le_mul_of_pos_right _ h4)
    have h16_5 : 16 ≤ 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 :=
      le_trans h16_4 (Nat.le_mul_of_pos_right _ h5)
    omega
  have hne := checkW6_sound hp7 hp67 he7' hs6_ge14 hdef6 hlim hab hdef_prev7 hokW6
  rcases hE_eq with h2 | h14
  · exact hne.1 h2
  · exact hne.2 h14

/- ## Section 5: Main assembly for `H2` -/

lemma cov18_base_w5_all {e5 e7 p4 e4 p5 e5' p6 e6 p7 e7' : ℕ}
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (_he6 : 1 ≤ e6) (_he7' : 1 ≤ e7')
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h11 : 11 ≤ p4) (hhi : p4 ≤ 131) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (h5_1 : e5 = 1 → p4 ≤ 47) (h7_1 : e7 = 1 → p4 ≤ 73) (h57_1 : e5 = 1 → e7 = 1 → p4 ≤ 37)
    (h5_2 : 2 ≤ e5 → 19 ≤ p4) (h7_2 : 2 ≤ e7 → 17 ≤ p4) (h57_2 : 2 ≤ e5 → 2 ≤ e7 → 29 ≤ p4)
    (hlim : 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' < LIMIT)
    (hdef4 : 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 < 2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4))
    (hab : 2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') <
      4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4 * powSum p5 e5' * powSum p6 e6 * powSum p7 e7')
    (hD4_ge18 : 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 ≠ 1155 →
      18 ≤ 2 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4) - 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4) :
    ∃ U5, Cov18 (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5') U5 ∧
      85 * (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5') ≤ 100 * U5 := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hodd45 : p4 + 2 ≤ p5 := by omega
  have hodd56 : p5 + 2 ≤ p6 := by omega
  have hodd67 : p6 + 2 ≤ p7 := by omega
  set w3 := 3 * 5 ^ e5 * 7 ^ e7
  set w4 := w3 * p4 ^ e4
  set s4 := 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e5))
    (pow_pos (by decide) e7)) (pow_pos hp4.pos e4)
  have hcop_w3_p4 : Nat.Coprime w3 p4 :=
    (((Nat.coprime_primes Nat.prime_three hp4).mpr (by omega)).mul_left
      (coprime_pow_prime_of_lt Nat.prime_five hp4 (by omega))).mul_left
      (coprime_pow_prime_of_lt (by decide : Nat.Prime 7) hp4 (by omega))
  have hcop_w4_p5 : Nat.Coprime w4 p5 :=
    ((((Nat.coprime_primes Nat.prime_three hp5).mpr (by omega)).mul_left
      (coprime_pow_prime_of_lt Nat.prime_five hp5 (by omega))).mul_left
      (coprime_pow_prime_of_lt (by decide : Nat.Prime 7) hp5 (by omega))).mul_left
      (coprime_pow_prime_of_lt hp4 hp5 hp45)
  -- Helper: from Cov18 w4 U4 with 85*w4 <= 100*U4, lift to w5!
  have lift_w4_to_w5 : ∀ U4, Cov18 w4 U4 → 85 * w4 ≤ 100 * U4 →
      (w4 = 1155 → 1146 ≤ U4) →
      ∃ U5, Cov18 (w4 * p5 ^ e5') U5 ∧ 85 * (w4 * p5 ^ e5') ≤ 100 * U5 := by
    intro U4 hcov4 hrat4 h1155_U
    by_cases hstep5 : 2 * p5 + 17 ≤ U4
    · refine ⟨p5 ^ e5' * U4, cov18_lift_new_prime_pow hp5 hw4_pos hcop_w4_p5 hcov4 hstep5 e5', ?_⟩
      have := Nat.mul_le_mul_left (p5 ^ e5') hrat4
      linarith only [this, show p5 ^ e5' * (85 * w4) = 85 * (w4 * p5 ^ e5') by ring,
        show p5 ^ e5' * (100 * U4) = 100 * (p5 ^ e5' * U4) by ring]
    · -- Must have w4 = 1155!
      have hw4_1155 : w4 = 1155 := by
        by_contra hne
        have hd4_18 : 18 ≤ 2 * w4 - s4 := hD4_ge18 hne
        have hab3 := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt
          (by omega : 1 < p5) (by omega : 1 < p5 + 2) (by omega : 1 < p5 + 4)
          le_rfl hodd56 (by omega) hab
        have hd4_ub := d_bound_tail3 hdef4 (by omega : 3 ≤ p5) hab3
        have hw4_ge : 1155 ≤ w4 := by
          have h1 : 3 * 5 * 7 * 11 ≤ w4 := by
            dsimp [w4, w3]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3
              (Nat.le_self_pow (by omega) 5)) (Nat.le_self_pow (by omega) 7))
              (le_trans h11 (Nat.le_self_pow (by omega) p4))
          omega
        have h18p : 18 * (p5 - 1) ≤ (2 * w4 - s4) * (p5 - 1) := Nat.mul_le_mul_right _ hd4_18
        omega
      -- Since w4 = 1155, deduce e5=1, e7=1, p4=11, e4=1, s4 = 2304, and 565 <= p5 <= 1143!
      have hU4_1146 : 1146 ≤ U4 := h1155_U hw4_1155
      have hp5_lo : 565 ≤ p5 := by omega
      have hs4_2304 : s4 = 2304 := by
        have he5_eq1 : e5 = 1 := by
          by_contra hne; have : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : 3 * 25 * 7 * 11 ≤ w4 := by
            dsimp [w4, w3]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 this)
              (Nat.le_self_pow (by omega) 7)) (le_trans h11 (Nat.le_self_pow (by omega) p4))
          omega
        have he7_eq1 : e7 = 1 := by
          by_contra hne; have : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : 3 * 5 * 49 * 11 ≤ w4 := by
            dsimp [w4, w3]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3
              (Nat.le_self_pow (by omega) 5)) this) (le_trans h11 (Nat.le_self_pow (by omega) p4))
          omega
        have he4_eq1 : e4 = 1 := by
          by_contra hne; have : 11 ^ 2 ≤ p4 ^ e4 :=
            le_trans (Nat.pow_le_pow_left h11 2) (Nat.pow_le_pow_right hp4.pos (by omega))
          have h1 : 3 * 5 * 7 * 121 ≤ w4 := by
            dsimp [w4, w3]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3
              (Nat.le_self_pow (by omega) 5)) (Nat.le_self_pow (by omega) 7)) this
          omega
        have hp4_eq11 : p4 = 11 := by
          dsimp [w4, w3] at hw4_1155
          rw [he5_eq1, he7_eq1, he4_eq1] at hw4_1155
          simp only [pow_one] at hw4_1155; omega
        dsimp [s4]; rw [he5_eq1, he7_eq1, he4_eq1, hp4_eq11]; decide
      have hp5_le1143 : p5 ≤ 1143 := by
        by_contra hgt; push Not at hgt
        have hp5_ge1151 : 1151 ≤ p5 := by
          by_contra hlt; push Not at hlt
          interval_cases p5 <;> norm_num at hp5
        by_cases hp5_1151 : p5 = 1151
        · have hp7_ge1163 : 1163 ≤ p7 := by
            have hp7_lo : 1155 ≤ p7 := by omega
            by_contra hlt; push Not at hlt
            interval_cases p7 <;> norm_num at hp7
          have hlt := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt
            (by omega : 1 < 1151) (by omega : 1 < 1153) (by omega : 1 < 1163)
            (by omega) (by omega) hp7_ge1163 (by rw [hw4_1155, hs4_2304] at hab; exact hab)
          have hbad : ¬ (2 * 1155 * (1151 - 1) * (1153 - 1) * (1163 - 1) <
              2304 * 1151 * 1153 * 1163) := by decide
          exact hbad hlt
        · have hp5_ge1153 : 1153 ≤ p5 := by omega
          have hlt := ab_tail3 hp5.one_lt hp6.one_lt hp7.one_lt
            (by omega : 1 < 1153) (by omega : 1 < 1155) (by omega : 1 < 1157)
            hp5_ge1153 (by omega) (by omega) (by rw [hw4_1155, hs4_2304] at hab; exact hab)
          have hbad : ¬ (2 * 1155 * (1153 - 1) * (1155 - 1) * (1157 - 1) <
              2304 * 1153 * 1155 * 1157) := by decide
          exact hbad hlt
      refine ⟨1146 * p5 ^ e5', ?_, ?_⟩
      · rw [hw4_1155]
        exact cov18_of_cov3 (cov3_1155_pow hp5 hp5_lo hp5_le1143 e5')
      · rw [hw4_1155]
        have : 85 * 1155 ≤ 100 * 1146 := by decide
        have := Nat.mul_le_mul_right (p5 ^ e5') this
        linarith only [this, show 85 * 1155 * p5 ^ e5' = 85 * (1155 * p5 ^ e5') by ring,
          show 100 * 1146 * p5 ^ e5' = 100 * (1146 * p5 ^ e5') by ring]
  -- Now split into the 4 (e5, e7) branches!
  by_cases h5 : e5 = 1
  · by_cases h7 : e7 = 1
    · -- Branch (e5=1, e7=1): 11 <= p4 <= 37
      have hp4_le37 : p4 ≤ 37 := h57_1 h5 h7
      have hw3_105 : w3 = 105 := by dsimp [w3]; rw [h5, h7]; decide
      by_cases hp4_37 : p4 = 37
      · -- Subbranch p4 = 37 => p5 in {41, 43} ONLY!
        have hp5_le43 : p5 ≤ 43 := by
          by_contra hgt; push Not at hgt
          have hp5_47 : 47 ≤ p5 := by
            by_contra hlt; push Not at hlt
            interval_cases p5 <;> first | omega | norm_num at hp5
          have hab4 := ab_tail4 hp4.one_lt hp5.one_lt hp6.one_lt hp7.one_lt
            (by omega : 1 < 37) (by omega : 1 < 47) (by omega : 1 < 49) (by omega : 1 < 51)
            (by omega) hp5_47 (by omega) (by omega) (by
              dsimp only [w4, s4] at hab
              rw [hw3_105, show 4 * powSum 5 e5 * powSum 7 e7 = 192 by rw [h5, h7]; decide] at hab
              exact hab)
          have hbad : ¬ (2 * 105 * (37 - 1) * (47 - 1) * (49 - 1) * (51 - 1) <
              192 * 37 * 47 * 49 * 51) := by decide
          exact hbad hab4
        have hp5_cases : p5 = 41 ∨ p5 = 43 := by
          have hp5_lo38 : 38 ≤ p5 := by omega
          interval_cases p5 <;> first | (simp; done) | (exfalso; norm_num at hp5)
        have hbase_37 : ∃ U0, Cov18 (105 * 37 * p5) U0 ∧ 147129 ≤ U0 ∧ 85 * (105 * 37 * p5) ≤ 100 * U0 := by
          rcases hp5_cases with rfl | rfl
          · exact ⟨147129, cov18_of_check ok_cov18_105_37_41, by decide, by decide⟩
          · exact ⟨153951, cov18_of_check ok_cov18_105_37_43, by decide, by decide⟩
        obtain ⟨U0, hcov0, hU0_ge, hrat0⟩ := hbase_37
        have hcov1 := cov18_lift_same_prime_pow (m := 105 * 37 * p5) (p := 37) (U := U0) (MB := 64) (BF := PD105)
          (by decide) (by nlinarith [hp5.pos]) hcov0
          (fun b hb => pd105_dvd_notp hb (dvd_mul_of_dvd_left (dvd_mul_right 105 37) p5) (by decide) (by decide))
          (pd105_mod_cover (by decide) (by decide)) (by omega) (e4 - 1)
        have hcov2 := cov18_lift_same_prime_pow (m := 105 * 37 * p5 * 37 ^ (e4 - 1)) (p := p5)
          (U := 37 ^ (e4 - 1) * U0) (MB := 64) (BF := PD105)
          hp5 (Nat.mul_pos (by nlinarith [hp5.pos]) (pow_pos (by decide) _)) hcov1
          (fun b hb => pd105_dvd_notp hb
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 105 37) p5) _) hp5 (by omega))
          (pd105_mod_cover hp5.pos (by omega))
          (by have : U0 ≤ 37 ^ (e4 - 1) * U0 := Nat.le_mul_of_pos_left U0 (pow_pos (by decide) _); omega)
          (e5' - 1)
        have hmeq : 105 * 37 * p5 * 37 ^ (e4 - 1) * p5 ^ (e5' - 1) =
            3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' := by
          have h4p : 37 * 37 ^ (e4 - 1) = 37 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
          have h5p : p5 * p5 ^ (e5' - 1) = p5 ^ e5' := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he5']
          rw [show 3 * 5 ^ e5 * 7 ^ e7 = 105 from hw3_105, hp4_37]
          calc 105 * 37 * p5 * 37 ^ (e4 - 1) * p5 ^ (e5' - 1)
              = 105 * (37 * 37 ^ (e4 - 1)) * (p5 * p5 ^ (e5' - 1)) := by ring
            _ = 105 * 37 ^ e4 * p5 ^ e5' := by rw [h4p, h5p]
        rw [hmeq] at hcov2
        refine ⟨p5 ^ (e5' - 1) * (37 ^ (e4 - 1) * U0), hcov2, ?_⟩
        rw [← hmeq]
        have hmul := Nat.mul_le_mul_left (p5 ^ (e5' - 1) * 37 ^ (e4 - 1)) hrat0
        linarith only [hmul,
          show p5 ^ (e5' - 1) * 37 ^ (e4 - 1) * (85 * (105 * 37 * p5)) =
            85 * (105 * 37 * p5 * 37 ^ (e4 - 1) * p5 ^ (e5' - 1)) by ring,
          show p5 ^ (e5' - 1) * 37 ^ (e4 - 1) * (100 * U0) =
            100 * (p5 ^ (e5' - 1) * (37 ^ (e4 - 1) * U0)) by ring]
      · -- Subbranch 11 <= p4 <= 31
        have hp4_cases : p4 = 11 ∨ p4 = 13 ∨ p4 = 17 ∨ p4 = 19 ∨ p4 = 23 ∨ p4 = 29 ∨ p4 = 31 := by
          interval_cases p4 <;> first | (simp; done) | omega | (exfalso; norm_num at hp4)
        have hbase : ∃ U0, Cov18 (105 * p4) U0 ∧ 1146 ≤ U0 ∧ 85 * (105 * p4) ≤ 100 * U0 := by
          rcases hp4_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨1146, cov18_of_cov3 cov3_1155, by decide, by decide⟩
          · exact ⟨1320, cov18_of_check ok_cov18_105_13, by decide, by decide⟩
          · exact ⟨1656, cov18_of_check ok_cov18_105_17, by decide, by decide⟩
          · exact ⟨1827, cov18_of_check ok_cov18_105_19, by decide, by decide⟩
          · exact ⟨2175, cov18_of_check ok_cov18_105_23, by decide, by decide⟩
          · exact ⟨2697, cov18_of_check ok_cov18_105_29, by decide, by decide⟩
          · exact ⟨2871, cov18_of_check ok_cov18_105_31, by decide, by decide⟩
        obtain ⟨U0, hcov0, hU0_ge, hrat0⟩ := hbase
        have hcov4 := cov18_lift_same_prime_pow (m := 105 * p4) (p := p4) (U := U0) (MB := 64) (BF := PD105)
          hp4 (Nat.mul_pos (by decide) hp4.pos) hcov0
          (fun b hb => pd105_dvd_notp hb (dvd_mul_right 105 p4) hp4 (by omega))
          (pd105_mod_cover hp4.pos (by omega)) (by omega) (e4 - 1)
        have hmeq : 105 * p4 * p4 ^ (e4 - 1) = w4 := by
          have h4p : p4 * p4 ^ (e4 - 1) = p4 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
          dsimp [w4]; rw [hw3_105, mul_assoc, h4p]
        rw [hmeq] at hcov4
        refine lift_w4_to_w5 (p4 ^ (e4 - 1) * U0) hcov4 ?_ ?_
        · rw [← hmeq]
          have hmul := Nat.mul_le_mul_left (p4 ^ (e4 - 1)) hrat0
          linarith only [hmul,
            show p4 ^ (e4 - 1) * (85 * (105 * p4)) = 85 * (105 * p4 * p4 ^ (e4 - 1)) by ring,
            show p4 ^ (e4 - 1) * (100 * U0) = 100 * (p4 ^ (e4 - 1) * U0) by ring]
        · intro _; exact le_trans hU0_ge (Nat.le_mul_of_pos_left U0 (pow_pos hp4.pos _))
    · -- Branch (e5=1, e7>=2): 17 <= p4 <= 47
      have he7_ge2 : 2 ≤ e7 := by omega
      have hp4_lo : 17 ≤ p4 := h7_2 he7_ge2
      have hp4_hi : p4 ≤ 47 := h5_1 h5
      have hp4_cases : p4 = 17 ∨ p4 = 19 ∨ p4 = 23 ∨ p4 = 29 ∨ p4 = 31 ∨ p4 = 37 ∨
          p4 = 41 ∨ p4 = 43 ∨ p4 = 47 := by
        interval_cases p4 <;> first | (simp; done) | (exfalso; norm_num at hp4)
      have hbase : ∃ U0, Cov18 (735 * p4) U0 ∧ 12114 ≤ U0 ∧ 85 * (735 * p4) ≤ 100 * U0 := by
        rcases hp4_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨12114, cov18_of_check ok_cov18_735_17, by decide, by decide⟩
        · exact ⟨13377, cov18_of_check ok_cov18_735_19, by decide, by decide⟩
        · exact ⟨15909, cov18_of_check ok_cov18_735_23, by decide, by decide⟩
        · exact ⟨19707, cov18_of_check ok_cov18_735_29, by decide, by decide⟩
        · exact ⟨20973, cov18_of_check ok_cov18_735_31, by decide, by decide⟩
        · exact ⟨24771, cov18_of_check ok_cov18_735_37, by decide, by decide⟩
        · exact ⟨27303, cov18_of_check ok_cov18_735_41, by decide, by decide⟩
        · exact ⟨28569, cov18_of_check ok_cov18_735_43, by decide, by decide⟩
        · exact ⟨31101, cov18_of_check ok_cov18_735_47, by decide, by decide⟩
      obtain ⟨U0, hcov0, hU0_ge, hrat0⟩ := hbase
      have hcov1 := cov18_lift_same_prime_pow (m := 735 * p4) (p := 7) (U := U0) (MB := 9) (BF := B7)
        (by decide) (Nat.mul_pos (by decide) hp4.pos) hcov0
        (fun b hb => b7_dvd_not7 hb (dvd_mul_of_dvd_left (by decide : 15 ∣ 735) p4))
        b7_mod_cover (by omega) (e7 - 2)
      have hcov4 := cov18_lift_same_prime_pow (m := 735 * p4 * 7 ^ (e7 - 2)) (p := p4)
        (U := 7 ^ (e7 - 2) * U0) (MB := 64) (BF := PD105)
        hp4 (Nat.mul_pos (Nat.mul_pos (by decide) hp4.pos) (pow_pos (by decide) _)) hcov1
        (fun b hb => pd105_dvd_notp hb
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 105 ∣ 735) p4) _) hp4 (by omega))
        (pd105_mod_cover hp4.pos hp4_hi)
        (by have : U0 ≤ 7 ^ (e7 - 2) * U0 := Nat.le_mul_of_pos_left U0 (pow_pos (by decide) _); omega)
        (e4 - 1)
      have hmeq : 735 * p4 * 7 ^ (e7 - 2) * p4 ^ (e4 - 1) = w4 := by
        have h7p : 7 ^ 2 * 7 ^ (e7 - 2) = 7 ^ e7 := by rw [← pow_add, Nat.add_sub_cancel' he7_ge2]
        have h4p : p4 * p4 ^ (e4 - 1) = p4 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
        dsimp [w4, w3]; rw [h5, pow_one]
        calc 735 * p4 * 7 ^ (e7 - 2) * p4 ^ (e4 - 1)
            = 3 * 5 * (7 ^ 2 * 7 ^ (e7 - 2)) * (p4 * p4 ^ (e4 - 1)) := by ring
          _ = 3 * 5 * 7 ^ e7 * p4 ^ e4 := by rw [h7p, h4p]
      rw [hmeq] at hcov4
      refine lift_w4_to_w5 (p4 ^ (e4 - 1) * (7 ^ (e7 - 2) * U0)) hcov4 ?_ ?_
      · rw [← hmeq]
        have hmul := Nat.mul_le_mul_left (p4 ^ (e4 - 1) * 7 ^ (e7 - 2)) hrat0
        linarith only [hmul,
          show p4 ^ (e4 - 1) * 7 ^ (e7 - 2) * (85 * (735 * p4)) =
            85 * (735 * p4 * 7 ^ (e7 - 2) * p4 ^ (e4 - 1)) by ring,
          show p4 ^ (e4 - 1) * 7 ^ (e7 - 2) * (100 * U0) =
            100 * (p4 ^ (e4 - 1) * (7 ^ (e7 - 2) * U0)) by ring]
      · intro _; exact le_trans (by omega : 1146 ≤ U0)
          (le_trans (Nat.le_mul_of_pos_left U0 (pow_pos (by decide) _))
            (Nat.le_mul_of_pos_left _ (pow_pos hp4.pos _)))
  · have he5_ge2 : 2 ≤ e5 := by omega
    by_cases h7 : e7 = 1
    · -- Branch (e5>=2, e7=1): 19 <= p4 <= 73
      have hp4_hi : p4 ≤ 73 := h7_1 h7
      have hcov3 := cov18_lift_same_prime_pow (m := 525) (p := 5) (U := 449) (MB := 7) (BF := B5)
        Nat.prime_five (by decide) cov18_525
        (fun b hb => b5_dvd_not5 hb (by decide : 21 ∣ 525))
        b5_mod_cover (by decide) (e5 - 2)
      have hw3_eq : 525 * 5 ^ (e5 - 2) = w3 := by
        have h5p : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_cancel' he5_ge2]
        dsimp [w3]; rw [h7, pow_one]
        calc 525 * 5 ^ (e5 - 2) = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * 7 := by ring
          _ = 3 * 5 ^ e5 * 7 := by rw [h5p]
      rw [hw3_eq] at hcov3
      have hU3_ge : 449 ≤ 5 ^ (e5 - 2) * 449 := Nat.le_mul_of_pos_left 449 (pow_pos (by decide) _)
      have hcov4 := cov18_lift_new_prime_pow hp4 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e5))
        (pow_pos (by decide) e7)) hcop_w3_p4 hcov3 (by omega) e4
      refine lift_w4_to_w5 (p4 ^ e4 * (5 ^ (e5 - 2) * 449)) hcov4 ?_ ?_
      · have hrat0 : 85 * 525 ≤ 100 * 449 := by decide
        have hmul := Nat.mul_le_mul_left (p4 ^ e4 * 5 ^ (e5 - 2)) hrat0
        dsimp [w4]; rw [← hw3_eq]
        linarith only [hmul,
          show p4 ^ e4 * 5 ^ (e5 - 2) * (85 * 525) = 85 * (525 * 5 ^ (e5 - 2) * p4 ^ e4) by ring,
          show p4 ^ e4 * 5 ^ (e5 - 2) * (100 * 449) = 100 * (p4 ^ e4 * (5 ^ (e5 - 2) * 449)) by ring]
      · intro hw4_1155
        exfalso
        have h1 : 525 * 11 ≤ w4 := by
          dsimp [w4]; rw [← hw3_eq]
          exact Nat.mul_le_mul (Nat.le_mul_of_pos_right 525 (pow_pos (by decide) _))
            (le_trans h11 (Nat.le_self_pow (by omega) p4))
        omega
    · -- Branch (e5>=2, e7>=2): 29 <= p4 <= 131
      have he7_ge2 : 2 ≤ e7 := by omega
      have hcov1 := cov18_lift_same_prime_pow (m := 3675) (p := 5) (U := 3375) (MB := 7) (BF := B5)
        Nat.prime_five (by decide) cov18_3675
        (fun b hb => b5_dvd_not5 hb (by decide : 21 ∣ 3675))
        b5_mod_cover (by decide) (e5 - 2)
      have hcov3 := cov18_lift_same_prime_pow (m := 3675 * 5 ^ (e5 - 2)) (p := 7)
        (U := 5 ^ (e5 - 2) * 3375) (MB := 9) (BF := B7)
        (by decide) (Nat.mul_pos (by decide) (pow_pos (by decide) _)) hcov1
        (fun b hb => b7_dvd_not7 hb (dvd_mul_of_dvd_left (by decide : 15 ∣ 3675) _))
        b7_mod_cover (by have : 3375 ≤ 5 ^ (e5 - 2) * 3375 := Nat.le_mul_of_pos_left 3375 (pow_pos (by decide) _); omega)
        (e7 - 2)
      have hw3_eq : 3675 * 5 ^ (e5 - 2) * 7 ^ (e7 - 2) = w3 := by
        have h5p : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_cancel' he5_ge2]
        have h7p : 7 ^ 2 * 7 ^ (e7 - 2) = 7 ^ e7 := by rw [← pow_add, Nat.add_sub_cancel' he7_ge2]
        dsimp [w3]
        calc 3675 * 5 ^ (e5 - 2) * 7 ^ (e7 - 2)
            = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (7 ^ 2 * 7 ^ (e7 - 2)) := by ring
          _ = 3 * 5 ^ e5 * 7 ^ e7 := by rw [h5p, h7p]
      rw [hw3_eq] at hcov3
      have hU3_ge : 3375 ≤ 7 ^ (e7 - 2) * (5 ^ (e5 - 2) * 3375) :=
        le_trans (Nat.le_mul_of_pos_left 3375 (pow_pos (by decide) _))
          (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
      have hcov4 := cov18_lift_new_prime_pow hp4 (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e5))
        (pow_pos (by decide) e7)) hcop_w3_p4 hcov3 (by omega) e4
      refine lift_w4_to_w5 (p4 ^ e4 * (7 ^ (e7 - 2) * (5 ^ (e5 - 2) * 3375))) hcov4 ?_ ?_
      · have hrat0 : 85 * 3675 ≤ 100 * 3375 := by decide
        have hmul := Nat.mul_le_mul_left (p4 ^ e4 * 7 ^ (e7 - 2) * 5 ^ (e5 - 2)) hrat0
        dsimp [w4]; rw [← hw3_eq]
        linarith only [hmul,
          show p4 ^ e4 * 7 ^ (e7 - 2) * 5 ^ (e5 - 2) * (85 * 3675) =
            85 * (3675 * 5 ^ (e5 - 2) * 7 ^ (e7 - 2) * p4 ^ e4) by ring,
          show p4 ^ e4 * 7 ^ (e7 - 2) * 5 ^ (e5 - 2) * (100 * 3375) =
            100 * (p4 ^ e4 * (7 ^ (e7 - 2) * (5 ^ (e5 - 2) * 3375))) by ring]
      · intro _; exact le_trans (by omega : 1146 ≤ 3375)
          (le_trans hU3_ge (Nat.le_mul_of_pos_left _ (pow_pos hp4.pos _)))

lemma mod4_sub_of_dvd4_odd {s w : ℕ} (h4 : 4 ∣ s) (hodd : Odd w) :
    (2 * w < s → (s - 2 * w) % 4 = 2) ∧ (s < 2 * w → (2 * w - s) % 4 = 2) := by
  obtain ⟨m, rfl⟩ := h4; obtain ⟨k, rfl⟩ := hodd; constructor <;> intro h <;> omega

lemma close_w6_p7 {n w6 s6 U6 p7 e7' : ℕ}
    (hab_n : n.Abundant) (hp7 : p7.Prime) (hp7_19 : 19 ≤ p7) (he7' : 1 ≤ e7')
    (hw6_pos : 0 < w6) (hw6_ge : 255255 ≤ w6)
    (hcop_w6_p7 : Nat.Coprime w6 (p7 ^ e7')) (hcop_w6_p7p : Nat.Coprime w6 p7)
    (hn_eq : n = w6 * p7 ^ e7') (hsig_w6 : sigma 1 w6 = s6) (hsig_n : sigma 1 n = s6 * powSum p7 e7')
    (hdef_w6 : s6 < 2 * w6) (hD6_mod4 : (2 * w6 - s6) % 4 = 2)
    (hdef_prev7 : ∀ j, j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j))
    (hab_raw : 2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7')
    (hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2)
    (hE_ne_2_14 : sigma 1 n - 2 * n ≠ 2 ∧ sigma 1 n - 2 * n ≠ 14)
    (hcov6 : Cov18 w6 U6) (hrat6 : 85 * w6 ≤ 100 * U6) :
    n.Pseudoperfect := by
  set E := sigma 1 n - 2 * n
  have h9E : 9 * E < n := by
    have := excess_lt_div9 hp7 hp7_19 he7' (by rwa [hsig_w6]) hcop_w6_p7
    rwa [← hn_eq] at this
  by_cases hstep7 : 2 * p7 + 17 ≤ U6
  · have hcov_n := cov18_lift_new_prime_pow hp7 hw6_pos hcop_w6_p7p hcov6 hstep7 e7'
    rw [← hn_eq] at hcov_n
    have hrat_n : 85 * n ≤ 100 * (p7 ^ e7' * U6) := by
      have := Nat.mul_le_mul_left (p7 ^ e7') hrat6
      rw [hn_eq]
      linarith only [this, show p7 ^ e7' * (85 * w6) = 85 * (w6 * p7 ^ e7') by ring,
        show p7 ^ e7' * (100 * U6) = 100 * (p7 ^ e7' * U6) by ring]
    have hE_le : E ≤ p7 ^ e7' * U6 := by omega
    obtain ⟨T, hT, hTs⟩ := hcov_n E ⟨hE_le, hE_ne_2_14.1, hE_ne_2_14.2, by omega⟩
    exact pseudoperfect_of_excess_subset hab_n hT hTs
  · have hD6_eq2 : 2 * w6 - s6 = 2 := by
      have hab_p7 := ab_tail1 hp7.one_lt hp7.one_lt le_rfl hab_raw
      have hd6_ub := d_bound_tail1 hdef_w6 hp7.two_le hab_p7
      by_contra hne
      have hd6_ge6 : 6 ≤ 2 * w6 - s6 := by omega
      have h6p : 6 * (p7 - 1) ≤ (2 * w6 - s6) * (p7 - 1) := Nat.mul_le_mul_right _ hd6_ge6
      omega
    have he7'_eq1 : e7' = 1 := by
      by_contra hne
      have huq := unique_q_bounds hp7 (by omega) hdef_w6 hab_raw (hdef_prev7 (e7' - 1) (by omega))
      rw [hD6_eq2] at huq
      omega
    have hE_val : E = 2 * w6 - 2 - 2 * p7 := by
      dsimp [E]; rw [hsig_n, hn_eq, he7'_eq1, pow_one, show powSum p7 1 = p7 + 1 by simp [powSum]]
      have hw6_eq : 2 * w6 = s6 + 2 := by omega
      have hmul : s6 * (p7 + 1) = s6 * p7 + s6 := by ring
      have h2n : 2 * (w6 * p7) = s6 * p7 + 2 * p7 := by nlinarith
      omega
    by_cases hE_le : E ≤ U6
    · obtain ⟨T, hT, hTs⟩ := hcov6 E ⟨hE_le, hE_ne_2_14.1, hE_ne_2_14.2, by omega⟩
      have hsub : w6.properDivisors ⊆ n.properDivisors := by
        rw [hn_eq]; exact properDivisors_subset_mul hw6_pos (pow_pos hp7.pos e7')
      exact pseudoperfect_of_excess_subset hab_n (hT.trans hsub) hTs
    · have hp7_hi : 2 * p7 < 2 * w6 - U6 := by omega
      have hEp7_lo : 18 ≤ E - p7 := by omega
      have hEp7_hi : E - p7 ≤ U6 := by omega
      obtain ⟨T, hT, hTs⟩ := hcov6 (E - p7) ⟨hEp7_hi, by omega, by omega, by omega⟩
      have hp7_not_T : p7 ∉ T := by
        intro hm
        have hdw := (Nat.mem_properDivisors.mp (hT hm)).1
        have h1 : p7 ∣ Nat.gcd w6 p7 := Nat.dvd_gcd hdw dvd_rfl
        rw [hcop_w6_p7p.gcd_eq_one] at h1
        exact hp7.not_dvd_one h1
      have hp7_mem_n : p7 ∈ n.properDivisors := by
        rw [hn_eq, he7'_eq1, pow_one]
        refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left p7 w6, ?_⟩
        calc p7 = 1 * p7 := (one_mul p7).symm
          _ < w6 * p7 := Nat.mul_lt_mul_of_pos_right (by omega) hp7.pos
      have hsub : w6.properDivisors ⊆ n.properDivisors := by
        rw [hn_eq]; exact properDivisors_subset_mul hw6_pos (pow_pos hp7.pos e7')
      refine pseudoperfect_of_excess_subset hab_n (Finset.insert_subset hp7_mem_n (hT.trans hsub)) ?_
      rw [Finset.sum_insert hp7_not_T, hTs]; simp only [id_eq]; omega

lemma main_factored {n e5 e7 p4 e4 p5 e5' p6 e6 p7 e7' : ℕ}
    (hsize : n < LIMIT) (hodd : Odd n) (hab_n : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he4 : 1 ≤ e4) (he5' : 1 ≤ e5') (he6 : 1 ≤ e6) (he7' : 1 ≤ e7')
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_11 : 11 ≤ p4) (hp4_131 : p4 ≤ 131) (hp45 : p4 < p5) (hp56 : p5 < p6) (hp67 : p6 < p7)
    (hp4_5_1 : e5 = 1 → p4 ≤ 47) (hp4_7_1 : e7 = 1 → p4 ≤ 73) (hp4_57_1 : e5 = 1 → e7 = 1 → p4 ≤ 37)
    (hp4_5_2 : 2 ≤ e5 → 19 ≤ p4) (hp4_7_2 : 2 ≤ e7 → 17 ≤ p4) (hp4_57_2 : 2 ≤ e5 → 2 ≤ e7 → 29 ≤ p4)
    (hn_eq : n = 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7') :
    n.Pseudoperfect := by
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  -- Coprimality and sigma formulas for prefixes w4, w5, w6, n
  have hcop_35 : Nat.Coprime 3 (5 ^ e5) := (by decide : Nat.Coprime 3 5).pow_right e5
  have hcop_35_7 : Nat.Coprime (3 * 5 ^ e5) (7 ^ e7) :=
    ((by decide : Nat.Coprime 3 7).pow_right e7).mul_left ((by decide : Nat.Coprime 5 7).pow e5 e7)
  have hcop_w3_p4 : Nat.Coprime (3 * 5 ^ e5 * 7 ^ e7) (p4 ^ e4) :=
    ((((Nat.coprime_primes Nat.prime_three hp4).mpr (by omega)).pow_right e4).mul_left
      (coprime_pow_of_lt Nat.prime_five hp4 (by omega))).mul_left
      (coprime_pow_of_lt (by decide : Nat.Prime 7) hp4 (by omega))
  have hcop_w4_p5 : Nat.Coprime (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4) (p5 ^ e5') :=
    (((((Nat.coprime_primes Nat.prime_three hp5).mpr (by omega)).pow_right e5').mul_left
      (coprime_pow_of_lt Nat.prime_five hp5 (by omega))).mul_left
      (coprime_pow_of_lt (by decide : Nat.Prime 7) hp5 (by omega))).mul_left
      (coprime_pow_of_lt hp4 hp5 hp45)
  have hcop_w5_p6 : Nat.Coprime (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5') (p6 ^ e6) :=
    ((((((Nat.coprime_primes Nat.prime_three hp6).mpr (by omega)).pow_right e6).mul_left
      (coprime_pow_of_lt Nat.prime_five hp6 (by omega))).mul_left
      (coprime_pow_of_lt (by decide : Nat.Prime 7) hp6 (by omega))).mul_left
      (coprime_pow_of_lt hp4 hp6 (by omega))).mul_left
      (coprime_pow_of_lt hp5 hp6 hp56)
  have hcop_w6_p7 : Nat.Coprime (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) (p7 ^ e7') :=
    (((((((Nat.coprime_primes Nat.prime_three hp7).mpr (by omega)).pow_right e7').mul_left
      (coprime_pow_of_lt Nat.prime_five hp7 (by omega))).mul_left
      (coprime_pow_of_lt (by decide : Nat.Prime 7) hp7 (by omega))).mul_left
      (coprime_pow_of_lt hp4 hp7 (by omega))).mul_left
      (coprime_pow_of_lt hp5 hp7 (by omega))).mul_left
      (coprime_pow_of_lt hp6 hp7 hp67)
  have hcop_w5_p6p : Nat.Coprime (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5') p6 :=
    (((((Nat.coprime_primes Nat.prime_three hp6).mpr (by omega)).mul_left
      (coprime_pow_prime_of_lt Nat.prime_five hp6 (by omega))).mul_left
      (coprime_pow_prime_of_lt (by decide : Nat.Prime 7) hp6 (by omega))).mul_left
      (coprime_pow_prime_of_lt hp4 hp6 (by omega))).mul_left
      (coprime_pow_prime_of_lt hp5 hp6 hp56)
  have hcop_w6_p7p : Nat.Coprime (3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6) p7 :=
    ((((((Nat.coprime_primes Nat.prime_three hp7).mpr (by omega)).mul_left
      (coprime_pow_prime_of_lt Nat.prime_five hp7 (by omega))).mul_left
      (coprime_pow_prime_of_lt (by decide : Nat.Prime 7) hp7 (by omega))).mul_left
      (coprime_pow_prime_of_lt hp4 hp7 (by omega))).mul_left
      (coprime_pow_prime_of_lt hp5 hp7 (by omega))).mul_left
      (coprime_pow_prime_of_lt hp6 hp7 hp67)
  set w4 := 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4
  set w5 := w4 * p5 ^ e5'
  set w6 := w5 * p6 ^ e6
  set s4 := 4 * powSum 5 e5 * powSum 7 e7 * powSum p4 e4
  set s5 := s4 * powSum p5 e5'
  set s6 := s5 * powSum p6 e6
  have hsig3 : sigma 1 3 = 4 := by
    have : (3 : ℕ) = 3 ^ 1 := by decide
    rw [this, ← powSum_eq_sigma Nat.prime_three]; decide
  have hsig_w4 : sigma 1 w4 = s4 := by
    dsimp [w4, s4]
    rw [sigma_mul_coprime hcop_w3_p4, sigma_mul_coprime hcop_35_7, sigma_mul_coprime hcop_35,
      hsig3, ← powSum_eq_sigma Nat.prime_five, ← powSum_eq_sigma (by decide : Nat.Prime 7),
      ← powSum_eq_sigma hp4]
  have hsig_w5 : sigma 1 w5 = s5 := by
    dsimp [w5, s5]; rw [sigma_mul_coprime hcop_w4_p5, hsig_w4, ← powSum_eq_sigma hp5]
  have hsig_w6 : sigma 1 w6 = s6 := by
    dsimp [w6, s6]; rw [sigma_mul_coprime hcop_w5_p6, hsig_w5, ← powSum_eq_sigma hp6]
  have hsig_n : sigma 1 n = s6 * powSum p7 e7' := by
    rw [hn_eq, sigma_mul_coprime hcop_w6_p7, hsig_w6, ← powSum_eq_sigma hp7]
  have hw4_pos : 0 < w4 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e5))
    (pow_pos (by decide) e7)) (pow_pos hp4.pos e4)
  have hw5_pos : 0 < w5 := Nat.mul_pos hw4_pos (pow_pos hp5.pos e5')
  have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
  have hdef_w4 : s4 < 2 * w4 := by
    have hdvd : w4 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right w4 _) _) _
    have hlt : w4 < n := by
      have hrem : 1 < p5 ^ e5' * p6 ^ e6 * p7 ^ e7' := by
        calc 1 < p5 ^ e5' := one_lt_pow₀ hp5.one_lt (by omega)
          _ ≤ p5 ^ e5' * p6 ^ e6 := Nat.le_mul_of_pos_right _ (pow_pos hp6.pos e6)
          _ ≤ p5 ^ e5' * p6 ^ e6 * p7 ^ e7' := Nat.le_mul_of_pos_right _ (pow_pos hp7.pos e7')
      rw [hn_eq]
      calc w4 = w4 * 1 := (mul_one w4).symm
        _ < w4 * (p5 ^ e5' * p6 ^ e6 * p7 ^ e7') := Nat.mul_lt_mul_of_pos_left hrem hw4_pos
        _ = w4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' := by ring
    have := deficient_sigma_lt (hprim w4 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    rwa [hsig_w4] at this
  have hdef_w5 : s5 < 2 * w5 := by
    have hdvd : w5 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right w5 _) _
    have hlt : w5 < n := by
      have hrem : 1 < p6 ^ e6 * p7 ^ e7' := by
        calc 1 < p6 ^ e6 := one_lt_pow₀ hp6.one_lt (by omega)
          _ ≤ p6 ^ e6 * p7 ^ e7' := Nat.le_mul_of_pos_right _ (pow_pos hp7.pos e7')
      rw [hn_eq]
      calc w5 = w5 * 1 := (mul_one w5).symm
        _ < w5 * (p6 ^ e6 * p7 ^ e7') := Nat.mul_lt_mul_of_pos_left hrem hw5_pos
        _ = w5 * p6 ^ e6 * p7 ^ e7' := by ring
    have := deficient_sigma_lt (hprim w5 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    rwa [hsig_w5] at this
  have hdef_w6 : s6 < 2 * w6 := by
    have hdvd : w6 ∣ n := by rw [hn_eq]; exact dvd_mul_right w6 _
    have hlt : w6 < n := by
      rw [hn_eq]
      calc w6 = w6 * 1 := (mul_one w6).symm
        _ < w6 * p7 ^ e7' := Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hp7.one_lt (by omega)) hw6_pos
    have := deficient_sigma_lt (hprim w6 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    rwa [hsig_w6] at this
  have hdef_prev7 : ∀ j, j < e7' → s6 * powSum p7 j < 2 * (w6 * p7 ^ j) := by
    intro j hj
    have hdvd : w6 * p7 ^ j ∣ n := by
      rw [hn_eq]; exact mul_dvd_mul_left w6 (Nat.pow_dvd_pow p7 (le_of_lt hj))
    have hlt : w6 * p7 ^ j < n := by
      rw [hn_eq]
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp7.one_lt hj) hw6_pos
    have hcop_j : Nat.Coprime w6 (p7 ^ j) := hcop_w6_p7p.pow_right j
    have hsig_j : sigma 1 (w6 * p7 ^ j) = s6 * powSum p7 j := by
      rw [sigma_mul_coprime hcop_j, hsig_w6, ← powSum_eq_sigma hp7]
    have := deficient_sigma_lt (hprim (w6 * p7 ^ j) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    rwa [hsig_j] at this
  have hab1 : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab_n
  have hab_raw : 2 * (w6 * p7 ^ e7') < s6 * powSum p7 e7' := by rw [hsig_n, hn_eq] at hab1; exact hab1
  have hodd_w5 : Odd w5 := by
    have o5 : Odd (5 ^ e5) := (by decide : Odd 5).pow
    have o7 : Odd (7 ^ e7) := (by decide : Odd 7).pow
    have o4 : Odd (p4 ^ e4) := (Nat.odd_iff.mpr hp4_odd).pow
    have o5' : Odd (p5 ^ e5') := (Nat.odd_iff.mpr hp5_odd).pow
    exact ((((by decide : Odd 3).mul o5).mul o7).mul o4).mul o5'
  have hodd_w6 : Odd w6 := hodd_w5.mul (Nat.odd_iff.mpr hp6_odd).pow
  have h4_s5 : 4 ∣ s5 := by
    dsimp [s5, s4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 4 _) _) _) _
  have h4_s6 : 4 ∣ s6 := dvd_mul_of_dvd_left h4_s5 _
  have h4_sn : 4 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left h4_s6 _
  have hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2 := (mod4_sub_of_dvd4_odd h4_sn hodd).1 hab1
  have hD5_mod4 : (2 * w5 - s5) % 4 = 2 := (mod4_sub_of_dvd4_odd h4_s5 hodd_w5).2 hdef_w5
  have hD6_mod4 : (2 * w6 - s6) % 4 = 2 := (mod4_sub_of_dvd4_odd h4_s6 hodd_w6).2 hdef_w6
  set E := sigma 1 n - 2 * n
  have hE_ne_2_14 : E ≠ 2 ∧ E ≠ 14 := by
    refine ⟨fun h2 => ?_, fun h14 => ?_⟩
    · exact h2_no_E_2_14 he5 he7 he4 he5' he6 he7' hp4 hp5 hp6 hp7 hp45 hp56 hp67
        hp4_131 hp4_7_1 hp4_5_2 hp4_57_2 (by rw [← hn_eq]; exact hsize) hab_raw
        hdef_w4 hdef_w5 hdef_w6 hdef_prev7 (Or.inl (by dsimp [E] at h2; rw [hsig_n, hn_eq] at h2; exact h2))
    · exact h2_no_E_2_14 he5 he7 he4 he5' he6 he7' hp4 hp5 hp6 hp7 hp45 hp56 hp67
        hp4_131 hp4_7_1 hp4_5_2 hp4_57_2 (by rw [← hn_eq]; exact hsize) hab_raw
        hdef_w4 hdef_w5 hdef_w6 hdef_prev7 (Or.inr (by dsimp [E] at h14; rw [hsig_n, hn_eq] at h14; exact h14))
  have hlim4 : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) < LIMIT := by
    have hle : w4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left w4
        (le_trans (by omega : p4 + 2 ≤ p5) (Nat.le_self_pow (by omega) p5)))
        (le_trans (by omega : p4 + 4 ≤ p6) (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega : p4 + 6 ≤ p7) (Nat.le_self_pow (by omega) p7))
    exact lt_of_le_of_lt hle hsize
  have hlim5 : w5 * (p5 + 2) * (p5 + 4) < LIMIT := by
    have hle : w5 * (p5 + 2) * (p5 + 4) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left w5
        (le_trans (by omega : p5 + 2 ≤ p6) (Nat.le_self_pow (by omega) p6)))
        (le_trans (by omega : p5 + 4 ≤ p7) (Nat.le_self_pow (by omega) p7))
    exact lt_of_le_of_lt hle hsize
  obtain ⟨hD4_ge18, hD5_all⟩ := h2_d4_d5_bounds he5 he7 hp4 he4 hp4_11 hp4_131
    hp4_5_1 hp4_7_1 hp4_57_1 hp4_5_2 hp4_7_2 hp4_57_2 hlim4 hdef_w4
  have hD5_ge10 : 10 ≤ 2 * w5 - s5 :=
    hD5_all p5 e5' hp5 hp45 (by omega) he5' hlim5 hdef_w5 hD5_mod4
  obtain ⟨U5, hcov5, hrat5⟩ := cov18_base_w5_all he5 he7 he4 he5' he6 he7' hp4 hp5 hp6 hp7
    hp4_11 hp4_131 hp45 hp56 hp67 hp4_5_1 hp4_7_1 hp4_57_1 hp4_5_2 hp4_7_2 hp4_57_2
    (by rw [← hn_eq]; exact hsize) hdef_w4 hab_raw hD4_ge18
  change Cov18 w5 U5 at hcov5
  change 85 * w5 ≤ 100 * U5 at hrat5
  have hstep6 : 2 * p6 + 17 ≤ U5 := by
    have hab2 := ab_tail2 hp6.one_lt hp7.one_lt (by omega : 1 < p6) (by omega : 1 < p6 + 2)
      le_rfl (by omega) hab_raw
    have hd5_ub := d_bound_tail2 hdef_w5 (by omega : 3 ≤ p6) hab2
    have hw5_ge : 15015 ≤ w5 := by
      have h1 : 3 * 5 * 7 * 11 * 13 ≤ w5 := by
        dsimp [w5, w4]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3
          (Nat.le_self_pow (by omega) 5)) (Nat.le_self_pow (by omega) 7))
          (le_trans hp4_11 (Nat.le_self_pow (by omega) p4)))
          (le_trans (by omega : 13 ≤ p5) (Nat.le_self_pow (by omega) p5))
      omega
    have h10p : 10 * (p6 - 1) ≤ (2 * w5 - s5) * (p6 - 1) := Nat.mul_le_mul_right _ hD5_ge10
    omega
  have hcov6 := cov18_lift_new_prime_pow hp6 hw5_pos hcop_w5_p6p hcov5 hstep6 e6
  set U6 := p6 ^ e6 * U5
  have hrat6 : 85 * w6 ≤ 100 * U6 := by
    have := Nat.mul_le_mul_left (p6 ^ e6) hrat5
    change 85 * (w5 * p6 ^ e6) ≤ 100 * (p6 ^ e6 * U5)
    linarith only [this, show p6 ^ e6 * (85 * w5) = 85 * (w5 * p6 ^ e6) by ring,
      show p6 ^ e6 * (100 * U5) = 100 * (p6 ^ e6 * U5) by ring]
  have hp6_17 : 17 ≤ p6 := by
    by_contra h
    have h15 : p6 = 15 := by omega
    subst h15; exact absurd hp6 (by decide)
  have hw6_ge : 255255 ≤ w6 := by
    have h1 : 3 * 5 * 7 * 11 * 13 * 17 ≤ w6 := by
      dsimp [w6, w5, w4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3
        (Nat.le_self_pow (by omega) 5)) (Nat.le_self_pow (by omega) 7))
        (le_trans hp4_11 (Nat.le_self_pow (by omega) p4)))
        (le_trans (by omega : 13 ≤ p5) (Nat.le_self_pow (by omega) p5)))
        (le_trans hp6_17 (Nat.le_self_pow (by omega) p6))
    omega
  exact close_w6_p7 hab_n hp7 (by omega) he7' hw6_pos hw6_ge hcop_w6_p7 hcop_w6_p7p
    hn_eq hsig_w6 hsig_n hdef_w6 hD6_mod4 hdef_prev7 hab_raw hE_mod4 hE_ne_2_14 hcov6 hrat6

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro n hsize hodd hab_n hprim hcard hf3 h5dvd h7dvd hex_p hall_p _hcof
  clear _hcof
  have hn_pos : 0 < n := hab_n.pos
  have hn_ne0 : n ≠ 0 := hn_pos.ne'
  set e5 := n.factorization 5
  set e7 := n.factorization 7
  have he5 : 1 ≤ e5 := Nat.prime_five.factorization_pos_of_dvd hn_ne0 h5dvd
  have he7 : 1 ≤ e7 := (by decide : Nat.Prime 7).factorization_pos_of_dvd hn_ne0 h7dvd
  have h3dvd : 3 ∣ n := (Nat.prime_three.dvd_iff_one_le_factorization hn_ne0).mpr (by omega)
  have hlen : n.primeFactors.sort.length = 7 := by rw [Finset.length_sort, hcard]
  rcases hsort : n.primeFactors.sort with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · simp [hsort] at hlen
  · have hpw : ([q1, q2, q3, p4, p5, p6, p7] : List ℕ).Pairwise (· < ·) := by
      rw [← hsort]; exact n.primeFactors.sortedLT_sort.pairwise
    have hmem_pf : ∀ x ∈ ([q1, q2, q3, p4, p5, p6, p7] : List ℕ), x ∈ n.primeFactors := by
      intro x hx; rw [← hsort] at hx
      exact (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hmem_of_pf : ∀ x ∈ n.primeFactors, x ∈ ([q1, q2, q3, p4, p5, p6, p7] : List ℕ) := by
      intro x hx; rw [← hsort]
      exact (Finset.mem_sort (r := (· ≤ ·))).mpr hx
    have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn_ne0⟩
    have h5_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5dvd, hn_ne0⟩
    have h7_mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7dvd, hn_ne0⟩
    have hpw1 := (List.pairwise_cons.mp hpw).2
    have hpw2 := (List.pairwise_cons.mp hpw1).2
    have hpw3 := (List.pairwise_cons.mp hpw2).2
    have hpw4 := (List.pairwise_cons.mp hpw3).2
    have hpw5 := (List.pairwise_cons.mp hpw4).2
    have hq12 : q1 < q2 := (List.pairwise_cons.mp hpw).1 q2 (by simp)
    have hq23 : q2 < q3 := (List.pairwise_cons.mp hpw1).1 q3 (by simp)
    have hq34 : q3 < p4 := (List.pairwise_cons.mp hpw2).1 p4 (by simp)
    have hp45 : p4 < p5 := (List.pairwise_cons.mp hpw3).1 p5 (by simp)
    have hp56 : p5 < p6 := (List.pairwise_cons.mp hpw4).1 p6 (by simp)
    have hp67 : p6 < p7 := (List.pairwise_cons.mp hpw5).1 p7 (by simp)
    have hq1_ge3 : 3 ≤ q1 := by
      have hq1p : q1.Prime := Nat.prime_of_mem_primeFactors (hmem_pf q1 (by simp))
      have hq1_ne2 : q1 ≠ 2 := by
        intro h2; subst h2
        have hdvd2 := Nat.dvd_of_mem_primeFactors (hmem_pf 2 (by simp))
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd2)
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
    have hq3_eq : q3 = 7 := by
      have h7i := hmem_of_pf 7 h7_mem
      have hq3p : q3.Prime := Nat.prime_of_mem_primeFactors (hmem_pf q3 (by simp))
      have hq3_ne6 : q3 ≠ 6 := fun h => by subst h; norm_num at hq3p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h7i
      rcases h7i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hq1_eq; subst hq2_eq; subst hq3_eq
    have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p4 (by simp))
    have hp5 : p5.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p5 (by simp))
    have hp6 : p6.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p6 (by simp))
    have hp7 : p7.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p7 (by simp))
    have hp4_11 : 11 ≤ p4 := by
      have hp4_gt7 : 8 ≤ p4 := by omega
      by_contra hlt; push Not at hlt
      interval_cases p4 <;> norm_num at hp4
    have hpf_eq : n.primeFactors = ({3, 5, 7, p4, p5, p6, p7} : Finset ℕ) := by
      have h1 : n.primeFactors = n.primeFactors.sort.toFinset := by ext x; simp
      rw [h1, hsort]; ext x; simp
    have hp4_mem_tail : p4 ∈ n.primeFactors \ ({3, 5, 7} : Finset ℕ) := by
      rw [Finset.mem_sdiff]; exact ⟨hmem_pf p4 (by simp), by simp; omega⟩
    obtain ⟨p_ex, hp_ex_mem, hp_ex_131, hp_ex_5, hp_ex_7, hp_ex_57⟩ := hex_p
    have hp4_le_ex : p4 ≤ p_ex := by
      have h1 := Finset.mem_sdiff.mp hp_ex_mem
      have h2 := hmem_of_pf p_ex h1.1
      have h3 : p_ex ≠ 3 ∧ p_ex ≠ 5 ∧ p_ex ≠ 7 := by simpa using h1.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hp4_131 : p4 ≤ 131 := le_trans hp4_le_ex hp_ex_131
    have hp4_5_1 : e5 = 1 → p4 ≤ 47 := fun h => le_trans hp4_le_ex (hp_ex_5 h)
    have hp4_7_1 : e7 = 1 → p4 ≤ 73 := fun h => le_trans hp4_le_ex (hp_ex_7 h)
    have hp4_57_1 : e5 = 1 → e7 = 1 → p4 ≤ 37 := fun h1 h2 => le_trans hp4_le_ex (hp_ex_57 h1 h2)
    have hall_p4 := hall_p p4 hp4_mem_tail
    have h25_iff : 2 ≤ e5 → 25 ∣ n := fun h =>
      dvd_trans (Nat.pow_dvd_pow 5 h) (Nat.ordProj_dvd n 5)
    have h49_iff : 2 ≤ e7 → 49 ∣ n := fun h =>
      dvd_trans (Nat.pow_dvd_pow 7 h) (Nat.ordProj_dvd n 7)
    have hp4_5_2 : 2 ≤ e5 → 19 ≤ p4 := fun h => hall_p4.1 (h25_iff h)
    have hp4_7_2 : 2 ≤ e7 → 17 ≤ p4 := fun h => hall_p4.2.1 (h49_iff h)
    have hp4_57_2 : 2 ≤ e5 → 2 ≤ e7 → 29 ≤ p4 := fun h1 h2 => hall_p4.2.2 (h25_iff h1) (h49_iff h2)
    set e4 := n.factorization p4
    set e5' := n.factorization p5
    set e6 := n.factorization p6
    set e7' := n.factorization p7
    have he4 : 1 ≤ e4 := hp4.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p4 (by simp)))
    have he5' : 1 ≤ e5' := hp5.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p5 (by simp)))
    have he6 : 1 ≤ e6 := hp6.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p6 (by simp)))
    have he7' : 1 ≤ e7' := hp7.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p7 (by simp)))
    have hn_eq : n = 3 * 5 ^ e5 * 7 ^ e7 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6 * p7 ^ e7' := by
      have hf := Nat.prod_factorization_pow_eq_self hn_ne0
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hf
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton, hf3, pow_one] at hf
      dsimp [e5, e7, e4, e5', e6, e7']
      linarith only [hf, show 3 * (5 ^ n.factorization 5 * (7 ^ n.factorization 7 *
        (p4 ^ n.factorization p4 * (p5 ^ n.factorization p5 *
          (p6 ^ n.factorization p6 * p7 ^ n.factorization p7))))) =
        3 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7 * p4 ^ n.factorization p4 *
          p5 ^ n.factorization p5 * p6 ^ n.factorization p6 * p7 ^ n.factorization p7 by ring]
    exact main_factored hsize hodd hab_n hprim he5 he7 he4 he5' he6 he7' hp4 hp5 hp6 hp7
      hp4_11 hp4_131 hp45 hp56 hp67 hp4_5_1 hp4_7_1 hp4_57_1 hp4_5_2 hp4_7_2 hp4_57_2 hn_eq
  · simp [hsort] at hlen

end OMA.OddWeirdH2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.OddWeirdH2.main

