import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H1.R1.H1`

Proves that every odd primitive abundant number `n < 10^21` with exactly 7 distinct prime
factors of the form `3^2 * 5 * 7 * p4^e4 * p5^e5 * p6^e6 * p7^e7` (`107 <= p4 <= 401`) is
pseudoperfect.

## Architecture (pure `ℕ`, default kernel limits, 100% kernel-checked)

1. **Mod-12 excess & deficiency structure:** Since `315 = 3^2 * 5 * 7` has `sigma 1 315 = 624`
   (`48 ∣ 624`), every multiple `w = 315 * m` with `Odd m` and `Nat.Coprime 315 m` satisfies
   `(sigma 1 w - 2 * w) % 12 = 6` when abundant and `(2 * w - sigma 1 w) % 12 = 6` when
   deficient. In particular, `6 <= E` and `7 * E < 2 * n`.
2. **Case `107 <= p4 <= 307`:** Proper divisors of `315 * p4^e4` cover `{0, 1} ∪ [3, U4]`
   with `U4 >= 309 * p4^e4 + 621`. Lifting `{0, 1} ∪ [3, U]` through a new prime `q^e` only
   requires `2 * q + 2 <= U`:
   - `p5 < 16695` analytically from `p4 >= 107`, giving `2 * p5 + 2 <= U4`.
   - For `w5 = 315 * p4^e4 * p5^e5`, `D5 = 2 * w5 - sigma 1 w5` satisfies `D5 % 12 = 6`.
     `D5 = 6` is ruled out by a tiny kernel check over the 36 primes in `[107, 307]`, hence
     `D5 >= 18`, giving `2 * p6 + 2 <= U5` analytically.
   - For `w6`, `D6 >= 6` gives `2 * p7 + 2 <= U6` analytically.
   - Thus `3 <= 6 <= E < (2/7) * n < U_n`, proving `n.Pseudoperfect`.
3. **Case `311 <= p4 <= 401`:** Analytically `p5 <= 481` and `p6 <= 633`.
   - For `E < 4100` (`E % 12 = 6`), explicit divisor shifts of `D315` cover every value
     except `(349, 353, 359)` at `E = 666` (ruled out by a 20-triple kernel check) and
     `(373, 379, 383)` at `E = 690` (impossible for `p7 >= 689` by abundance).
   - For `E >= 4100`, a uniform 2-prime covering lemma proves `[4100, U5]` for `315 * p4 * p5`
     with `U5 >= 309 * p4 * p5`, lifts through `p6^e6`, lifts through `p4^(e4 - 1)` and
     `p5^(e5 - 1)` via coprime interval mod-covers, and lifts through `p7^e7` analytically.
-/

namespace OMA.OddWeird315H1

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

/- ## Section 1: Pure `ℕ` divisor-sum and abundance helpers -/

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

lemma powSum_succ_split (p : ℕ) : ∀ e, powSum p (e + 1) = p ^ (e + 1) + powSum p e
  | 0 => by simp [powSum]
  | e + 1 => by
    conv_lhs => rw [powSum, powSum_succ_split p e, add_mul, ← pow_succ, add_assoc]
    rfl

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

lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

lemma pow_le_powSum (p : ℕ) : ∀ e, p ^ e ≤ powSum p e
  | 0 => by simp [powSum]
  | e + 1 => by
    rw [pow_succ, powSum]
    have ih := pow_le_powSum p e
    exact le_trans (Nat.mul_le_mul_right p ih) (Nat.le_succ _)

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
      have hp1 : p ^ (e + 1) = p ^ e * p := pow_succ p e
      rw [hp1]
      have hineq : p * (a - 1) ≤ a * (p - 1) := by
        zify [show 1 ≤ a by omega, show 1 ≤ p by omega]; nlinarith
      calc p ^ e * p * (a - 1) = p ^ e * (p * (a - 1)) := by ring
        _ ≤ p ^ e * (a * (p - 1)) := Nat.mul_le_mul_left _ hineq
        _ = p ^ e * a * (p - 1) := by ring
    exact lt_of_lt_of_le hlt2 hle2
  exact Nat.lt_of_mul_lt_mul_right hmul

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

lemma coprime_315_of_gt7 {p : ℕ} (hp : p.Prime) (hgt : 7 < p) : Nat.Coprime 315 p := by
  have h315 : (315 : ℕ) = 3 ^ 2 * 5 * 7 := by decide
  rw [h315]
  exact ((coprime_pow_prime_of_lt Nat.prime_three hp (by omega)).mul_left
    ((Nat.coprime_primes Nat.prime_five hp).mpr (by omega))).mul_left
    ((Nat.coprime_primes (by decide) hp).mpr (by omega))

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

lemma sigma_315 : sigma 1 315 = 624 := by
  have h : (315 : ℕ) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 := by decide
  rw [h, sigma_mul_coprime (by decide), sigma_mul_coprime (by decide),
    ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma Nat.prime_five,
    ← powSum_eq_sigma (by decide : Nat.Prime 7)]
  decide

lemma excess_mod_12 {m : ℕ} (hodd : Odd m) (hcop : Nat.Coprime 315 m)
    (hab : 2 * (315 * m) < sigma 1 (315 * m)) :
    (sigma 1 (315 * m) - 2 * (315 * m)) % 12 = 6 ∧
    6 ≤ sigma 1 (315 * m) - 2 * (315 * m) := by
  rw [sigma_mul_coprime hcop, sigma_315] at hab ⊢
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma deficient_D_mod_12 {m : ℕ} (hodd : Odd m) (hcop : Nat.Coprime 315 m)
    (hdef : sigma 1 (315 * m) < 2 * (315 * m)) :
    (2 * (315 * m) - sigma 1 (315 * m)) % 12 = 6 ∧
    6 ≤ 2 * (315 * m) - sigma 1 (315 * m) := by
  rw [sigma_mul_coprime hcop, sigma_315] at hdef ⊢
  obtain ⟨k, rfl⟩ := hodd
  omega

lemma excess_lt_2div7 {n m7 : ℕ} (hm7_pos : 0 < m7) (hcop : Nat.Coprime 7 m7)
    (hn : n = 7 * m7) (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    7 * (sigma 1 n - 2 * n) < 2 * n := by
  have hdef : sigma 1 m7 < 2 * m7 :=
    deficient_sigma_lt (hprim m7 (Nat.mem_properDivisors.mpr ⟨by rw [hn]; exact dvd_mul_left m7 7, by omega⟩))
  have hsig7 : sigma 1 7 = 8 := by
    have : (7 : ℕ) = 7 ^ 1 := by decide
    rw [this, ← powSum_eq_sigma (by decide : Nat.Prime 7)]; decide
  have hsig : sigma 1 n = 8 * sigma 1 m7 := by
    rw [hn, sigma_mul_coprime hcop, hsig7]
  omega

/- ## Section 2: Divisor subset sums of `315` and covering-lifting lemmas -/

def D315 : Finset ℕ := {1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315}
def PD315 : Finset ℕ := {1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105}
def A6 : Finset ℕ := {1, 3, 5, 7, 9, 15}
def B3 : Finset ℕ := {1, 3, 5}

def S0 (x : ℕ) : Prop :=
  x ≤ 624 ∧ x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 310 ∧ x ≠ 311 ∧ x ≠ 312 ∧ x ≠ 313 ∧ x ≠ 314 ∧ x ≠ 317 ∧ x ≠ 622

def SP (x : ℕ) : Prop := x ≤ 309 ∧ x ≠ 2 ∧ x ≠ 307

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

def skipMask : List ℕ → ℕ
  | [] => 0
  | k :: ks => (1 <<< k) ||| skipMask ks

lemma testBit_skipMask_false : ∀ (ks : List ℕ) (x : ℕ), x ∉ ks → (skipMask ks).testBit x = false
  | [], _, _ => by simp [skipMask]
  | k :: ks, x, h => by
    have hne : x ≠ k := fun heq => h (heq ▸ List.mem_cons_self ..)
    have hns : x ∉ ks := fun hmem => h (List.mem_cons_of_mem k hmem)
    rw [skipMask, Nat.testBit_or, testBit_skipMask_false ks x hns, Bool.or_false]
    rw [Nat.testBit_shiftLeft]
    by_cases hge : k ≤ x
    · obtain ⟨m, hm⟩ : ∃ m, x - k = m + 1 := ⟨x - k - 1, by omega⟩
      rw [hm, Nat.testBit_succ]; simp
    · simp [hge]

lemma testBit_of_or_skip {m : ℕ} {ks : List ℕ} {n x : ℕ}
    (heq : m ||| skipMask ks = 2 ^ n - 1) (hx : x < n) (hns : x ∉ ks) :
    m.testBit x = true := by
  have h1 := congrArg (fun v => v.testBit x) heq
  rw [Nat.testBit_or, testBit_skipMask_false ks x hns, Bool.or_false,
    Nat.testBit_two_pow_sub_one] at h1
  simpa [hx] using h1

lemma ok_D315_bits_raw : subsetMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] |||
    skipMask [2, 307, 310, 311, 312, 313, 314, 317, 622] =
    2 ^ 200 * 2 ^ 200 * 2 ^ 200 * 2 ^ 25 - 1 := by decide

lemma ok_D315_bits : subsetMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] |||
    skipMask [2, 307, 310, 311, 312, 313, 314, 317, 622] = 2 ^ 625 - 1 := by
  rw [ok_D315_bits_raw]; simp only [← pow_add]

lemma ok_PD315_bits_raw : subsetMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105] |||
    skipMask [2, 307] = 2 ^ 200 * 2 ^ 110 - 1 := by decide

lemma ok_PD315_bits : subsetMask [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105] |||
    skipMask [2, 307] = 2 ^ 310 - 1 := by
  rw [ok_PD315_bits_raw]; simp only [← pow_add]

lemma ok_A6_bits : subsetMask [1, 3, 5, 7, 9, 15] |||
    skipMask [2, 38] = 2 ^ 41 - 1 := by decide

lemma d315_covers {x : ℕ} (hx : S0 x) : ∃ T ⊆ D315, T.sum id = x := by
  have hns : x ∉ ([2, 307, 310, 311, 312, 313, 314, 317, 622] : List ℕ) := by
    rcases hx with ⟨_, h2, h307, h310, h311, h312, h313, h314, h317, h622⟩
    simp [h2, h307, h310, h311, h312, h313, h314, h317, h622]
  have hb := testBit_of_or_skip ok_D315_bits (by have := hx.1; omega) hns
  obtain ⟨T, hT, hTs⟩ := subsetMask_sound _ x (by decide) hb
  refine ⟨T, hT.trans (by intro y hy; simp [D315] at hy ⊢; exact hy), hTs⟩

lemma pd315_covers {x : ℕ} (hx : SP x) : ∃ T ⊆ PD315, T.sum id = x := by
  have hns : x ∉ ([2, 307] : List ℕ) := by
    rcases hx with ⟨_, h2, h307⟩; simp [h2, h307]
  have hb := testBit_of_or_skip ok_PD315_bits (by have := hx.1; omega) hns
  obtain ⟨T, hT, hTs⟩ := subsetMask_sound _ x (by decide) hb
  refine ⟨T, hT.trans (by intro y hy; simp [PD315] at hy ⊢; exact hy), hTs⟩

lemma a6_covers {x : ℕ} (hx : x ≤ 40 ∧ x ≠ 2 ∧ x ≠ 38) : ∃ T ⊆ A6, T.sum id = x := by
  have hns : x ∉ ([2, 38] : List ℕ) := by simp [hx.2.1, hx.2.2]
  have hb := testBit_of_or_skip ok_A6_bits (by omega) hns
  obtain ⟨T, hT, hTs⟩ := subsetMask_sound _ x (by decide) hb
  refine ⟨T, hT.trans (by intro y hy; simp [A6] at hy ⊢; exact hy), hTs⟩

lemma b3_covers {j : ℕ} (hj : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) :
    ∃ T ⊆ B3, T.sum id = j := by
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, rfl⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide⟩

lemma d315_dvd {d : ℕ} (hd : d ∈ D315) : d ∣ 315 ∧ d ≤ 315 := by
  simp only [D315, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma pd315_dvd {d : ℕ} (hd : d ∈ PD315) : d ∣ 315 ∧ d < 315 := by
  simp only [PD315, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma pd315_sub_d315 : PD315 ⊆ D315 := by decide

lemma a6_sub_pd315 : A6 ⊆ PD315 := by decide

lemma b3_sub_pd315 : B3 ⊆ PD315 := by decide

lemma d315_not_dvd_gt7 {d p : ℕ} (hd : d ∈ D315) (hp : p.Prime) (hgt : 7 < p) : ¬ p ∣ d := by
  intro hpd
  have h1 := (d315_dvd hd).1
  have hp315 : p ∣ 315 := dvd_trans hpd h1
  have hcop := coprime_315_of_gt7 hp hgt
  have := hcop.gcd_eq_one
  have hdvd1 : p ∣ Nat.gcd 315 p := Nat.dvd_gcd hp315 dvd_rfl
  rw [this] at hdvd1
  exact hp.not_dvd_one hdvd1

lemma disjoint_image_mul_of_not_dvd {A B : Finset ℕ} {p : ℕ} (hA : ∀ a ∈ A, ¬ p ∣ a) :
    Disjoint A (B.image (· * p)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
  exact hA (b * p) ha (dvd_mul_left p b)

lemma sum_image_mul_right {T : Finset ℕ} {q : ℕ} (hq : 0 < q) :
    (T.image (· * q)).sum id = T.sum id * q := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq h)]
  simp only [id_eq, Finset.sum_mul]

/-- `{0, 1} ∪ [3, U]` covering property (for `107 <= p4 <= 307`). -/
def Cov3 (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ x, (x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ U)) → ∃ T ⊆ D, T.sum id = x

lemma cov3_of_decomp {D1 D2 : Finset ℕ} {q a r : ℕ} (hq : 0 < q) (hdisj : Disjoint D1 (D2.image (· * q)))
    (h1 : ∃ T1 ⊆ D1, T1.sum id = r) (h2 : ∃ T2 ⊆ D2, T2.sum id = a) :
    ∃ T ⊆ D1 ∪ D2.image (· * q), T.sum id = r + a * q := by
  obtain ⟨T1, hT1, hs1⟩ := h1
  obtain ⟨T2, hT2, hs2⟩ := h2
  have hsub2 : T2.image (· * q) ⊆ D2.image (· * q) := Finset.image_subset_image hT2
  refine ⟨T1 ∪ T2.image (· * q), Finset.union_subset_union hT1 hsub2, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hT1 hsub2 hdisj), hs1, sum_image_mul_right hq, hs2]

lemma cov3_base_p4 {p4 : ℕ} (hp4 : p4.Prime) (hlo : 107 ≤ p4) (hhi : p4 ≤ 307) :
    let D1 := D315 ∪ PD315.image (· * p4)
    (∀ d ∈ D1, d ∣ 315 * p4 ∧ d < 315 * p4) ∧ Cov3 D1 (309 * p4 + 621) := by
  have hp4_pos : 0 < p4 := hp4.pos
  have hne305 : p4 ≠ 305 := fun h => by subst h; exact absurd hp4 (by norm_num)
  have hne306 : p4 ≠ 306 := fun h => by subst h; exact absurd hp4 (by norm_num)
  have hne304 : p4 ≠ 304 := fun h => by subst h; exact absurd hp4 (by norm_num)
  have hdisj : Disjoint D315 (PD315.image (· * p4)) :=
    disjoint_image_mul_of_not_dvd (fun a ha => d315_not_dvd_gt7 ha hp4 (by omega))
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h1 | h2
    · obtain ⟨hd1, hd2⟩ := d315_dvd h1
      exact ⟨dvd_mul_of_dvd_left hd1 p4, by nlinarith⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨hb1, hb2⟩ := pd315_dvd hb
      exact ⟨mul_dvd_mul_right hb1 p4, Nat.mul_lt_mul_of_pos_right hb2 hp4_pos⟩
  · intro x hx
    rcases hx with rfl | rfl | ⟨hx3, hxhi⟩
    · exact ⟨∅, Finset.empty_subset _, rfl⟩
    · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide)), by decide⟩
    · by_cases h1 : x ≤ 306
      · obtain ⟨T, hT, hs⟩ := d315_covers (x := x) (by unfold S0; omega)
        exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
      · by_cases h2 : x ≤ p4 + 306
        · by_cases hx2 : x = p4 + 2
          · have hxS0 : S0 x := by unfold S0; omega
            obtain ⟨T, hT, hs⟩ := d315_covers hxS0
            exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
          · have hr : S0 (x - p4) := by unfold S0; omega
            have := cov3_of_decomp hp4_pos hdisj (d315_covers hr) (pd315_covers (x := 1) (by unfold SP; omega))
            simpa only [one_mul, Nat.sub_add_cancel (by omega : p4 ≤ x)] using this
        · by_cases h3 : x ≤ p4 + 621
          · by_cases h3a : x - p4 ≤ 317
            · by_cases h307 : x = 622
              · subst h307
                have hp4_307 : p4 = 307 := by omega
                subst hp4_307
                have := cov3_of_decomp hp4_pos hdisj (d315_covers (x := 315) (by unfold S0; omega))
                  (pd315_covers (x := 1) (by unfold SP; omega))
                simpa using this
              · have hr : S0 x := by unfold S0; omega
                obtain ⟨T, hT, hs⟩ := d315_covers hr
                exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
            · have hr : S0 (x - p4) := by unfold S0; omega
              have := cov3_of_decomp hp4_pos hdisj (d315_covers hr) (pd315_covers (x := 1) (by unfold SP; omega))
              simpa only [one_mul, Nat.sub_add_cancel (by omega : p4 ≤ x)] using this
          · by_cases h4 : x ≤ 306 * p4 + 621
            · set k := min 306 ((x - 3) / p4)
              have hdiv : ((x - 3) / p4) * p4 + (x - 3) % p4 = x - 3 := by
                rw [mul_comm]; exact Nat.div_add_mod (x - 3) p4
              have hmod := Nat.mod_lt (x - 3) hp4_pos
              have hk_ge3 : 3 ≤ k := by
                have : 3 ≤ (x - 3) / p4 := (Nat.le_div_iff_mul_le hp4_pos).mpr (by omega)
                omega
              have hk_le306 : k ≤ 306 := Nat.min_le_left _ _
              have hk_le_x3 : k * p4 ≤ x - 3 := by
                have : k * p4 ≤ ((x - 3) / p4) * p4 := Nat.mul_le_mul_right p4 (Nat.min_le_right _ _)
                omega
              set r := x - k * p4
              have hr_lo : 3 ≤ r := by dsimp [r]; omega
              have hr_hi : r ≤ 621 := by
                by_cases hle : (x - 3) / p4 ≤ 306
                · have hk_eq : k = (x - 3) / p4 := Nat.min_eq_right hle
                  have : k * p4 + (x - 3) % p4 = x - 3 := by rw [hk_eq]; exact hdiv
                  dsimp [r]; omega
                · have hk_eq : k = 306 := Nat.min_eq_left (by omega)
                  dsimp [r]; rw [hk_eq]; omega
              by_cases hr_good : S0 r
              · have := cov3_of_decomp hp4_pos hdisj (d315_covers hr_good) (pd315_covers (x := k) ⟨by omega, by omega, by omega⟩)
                dsimp [r] at this
                simpa only [Nat.sub_add_cancel (by omega : k * p4 ≤ x)] using this
              · have hr_bad : r = 307 ∨ (310 ≤ r ∧ r ≤ 314) ∨ r = 317 := by unfold S0 at hr_good; omega
                by_cases hk306 : k = 306
                · have h306_le : 306 * p4 ≤ x - 3 := by rw [hk306] at hk_le_x3; exact hk_le_x3
                  have hr_eq : r = x - 306 * p4 := by dsimp [r]; rw [hk306]
                  have hr2 : S0 (x - 305 * p4) := by
                    have : x - 305 * p4 = r + p4 := by omega
                    unfold S0; omega
                  have := cov3_of_decomp hp4_pos hdisj (d315_covers hr2) (pd315_covers (x := 305) (by unfold SP; omega))
                  simpa only [Nat.sub_add_cancel (by omega : 305 * p4 ≤ x)] using this
                · have hk_eq : k = (x - 3) / p4 := by
                    by_contra hne
                    have : k = 306 := Nat.min_eq_left (by omega)
                    exact hk306 this
                  have hr_le_p4 : r ≤ p4 + 2 := by
                    have : k * p4 + (x - 3) % p4 = x - 3 := by rw [hk_eq]; exact hdiv
                    dsimp [r]; omega
                  have hp4_307 : p4 = 307 := by omega
                  have hr_307 : r = 307 := by omega
                  have hx_eq : x = (k + 1) * p4 := by
                    have : x = k * p4 + p4 := by dsimp [r] at hr_307; omega
                    linarith only [this, show (k + 1) * p4 = k * p4 + p4 by ring]
                  have := cov3_of_decomp hp4_pos hdisj (d315_covers (x := 0) (by unfold S0; omega))
                    (pd315_covers (x := k + 1) ⟨by omega, by omega, by omega⟩)
                  simpa only [zero_add, ← hx_eq] using this
            · -- x in [306 * p4 + 622, 309 * p4 + 621]
              by_cases h5 : x ≤ 308 * p4 + 306
              · have hr : S0 (x - 308 * p4) := by unfold S0; omega
                have := cov3_of_decomp hp4_pos hdisj (d315_covers hr) (pd315_covers (x := 308) (by unfold SP; omega))
                simpa only [Nat.sub_add_cancel (by omega : 308 * p4 ≤ x)] using this
              · by_cases h6 : x ≤ 308 * p4 + 624
                · by_cases h6a : S0 (x - 308 * p4)
                  · have := cov3_of_decomp hp4_pos hdisj (d315_covers h6a) (pd315_covers (x := 308) (by unfold SP; omega))
                    simpa only [Nat.sub_add_cancel (by omega : 308 * p4 ≤ x)] using this
                  · have hr : S0 (x - 309 * p4) := by unfold S0 at h6a ⊢; omega
                    have := cov3_of_decomp hp4_pos hdisj (d315_covers hr) (pd315_covers (x := 309) (by unfold SP; omega))
                    simpa only [Nat.sub_add_cancel (by omega : 309 * p4 ≤ x)] using this
                · have hr : S0 (x - 309 * p4) := by unfold S0; omega
                  have := cov3_of_decomp hp4_pos hdisj (d315_covers hr) (pd315_covers (x := 309) (by unfold SP; omega))
                  simpa only [Nat.sub_add_cancel (by omega : 309 * p4 ≤ x)] using this

lemma cov3_step_p4 {p4 U m : ℕ} {D : Finset ℕ} (hp4 : p4.Prime) (hlo : 107 ≤ p4) (hhi : p4 ≤ 307)
    (hU : 309 ≤ U) (h315m : 315 ∣ m) (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hcov : Cov3 D U) :
    let D' := D315 ∪ D.image (· * p4)
    (∀ d ∈ D', d ∣ m * p4 ∧ d < m * p4) ∧ Cov3 D' (p4 * U + 621) := by
  have hp4_pos : 0 < p4 := hp4.pos
  have hne305 : p4 ≠ 305 := fun h => by subst h; exact absurd hp4 (by norm_num)
  have hne306 : p4 ≠ 306 := fun h => by subst h; exact absurd hp4 (by norm_num)
  have hne304 : p4 ≠ 304 := fun h => by subst h; exact absurd hp4 (by norm_num)
  have hdisj : Disjoint D315 (D.image (· * p4)) :=
    disjoint_image_mul_of_not_dvd (fun a ha => d315_not_dvd_gt7 ha hp4 (by omega))
  have hm_ge : 315 ≤ m := by
    rcases h315m with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk
      have h1 := hcov 1 (Or.inr (Or.inl rfl))
      obtain ⟨T, hT, hs⟩ := h1
      have hne : T.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he; simp at hs
      obtain ⟨d, hd⟩ := hne
      have := (hD_dvd d (hT hd)).2; omega
    nlinarith
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h1 | h2
    · obtain ⟨hd1, hd2⟩ := d315_dvd h1
      exact ⟨dvd_mul_of_dvd_left (dvd_trans hd1 h315m) p4, by nlinarith⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨hb1, hb2⟩ := hD_dvd b hb
      exact ⟨mul_dvd_mul_right hb1 p4, Nat.mul_lt_mul_of_pos_right hb2 hp4_pos⟩
  · intro x hx
    rcases hx with rfl | rfl | ⟨hx3, hxhi⟩
    · exact ⟨∅, Finset.empty_subset _, rfl⟩
    · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide)), by decide⟩
    · by_cases h1 : x ≤ 306
      · obtain ⟨T, hT, hs⟩ := d315_covers (x := x) (by unfold S0; omega)
        exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
      · by_cases h2 : x ≤ p4 + 306
        · by_cases hx2 : x = p4 + 2
          · have hxS0 : S0 x := by unfold S0; omega
            obtain ⟨T, hT, hs⟩ := d315_covers hxS0
            exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
          · have hr : S0 (x - p4) := by unfold S0; omega
            have := cov3_of_decomp hp4_pos hdisj (d315_covers hr) (hcov 1 (Or.inr (Or.inl rfl)))
            simpa only [one_mul, Nat.sub_add_cancel (by omega : p4 ≤ x)] using this
        · by_cases h3 : x ≤ p4 + 621
          · by_cases h3a : x - p4 ≤ 317
            · by_cases h307 : x = 622
              · subst h307
                have hp4_307 : p4 = 307 := by omega
                subst hp4_307
                have := cov3_of_decomp hp4_pos hdisj (d315_covers (x := 315) (by unfold S0; omega))
                  (hcov 1 (Or.inr (Or.inl rfl)))
                simpa using this
              · have hr : S0 x := by unfold S0; omega
                obtain ⟨T, hT, hs⟩ := d315_covers hr
                exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
            · have hr : S0 (x - p4) := by unfold S0; omega
              have := cov3_of_decomp hp4_pos hdisj (d315_covers hr) (hcov 1 (Or.inr (Or.inl rfl)))
              simpa only [one_mul, Nat.sub_add_cancel (by omega : p4 ≤ x)] using this
          · set k := min U ((x - 3) / p4)
            have hdiv : ((x - 3) / p4) * p4 + (x - 3) % p4 = x - 3 := by
              rw [mul_comm]; exact Nat.div_add_mod (x - 3) p4
            have hmod := Nat.mod_lt (x - 3) hp4_pos
            have hk_ge3 : 3 ≤ k := by
              have : 3 ≤ (x - 3) / p4 := (Nat.le_div_iff_mul_le hp4_pos).mpr (by omega)
              omega
            have hk_leU : k ≤ U := Nat.min_le_left _ _
            have hk_le_x3 : k * p4 ≤ x - 3 := by
              have : k * p4 ≤ ((x - 3) / p4) * p4 := Nat.mul_le_mul_right p4 (Nat.min_le_right _ _)
              omega
            set r := x - k * p4
            have hr_lo : 3 ≤ r := by dsimp [r]; omega
            have hr_hi : r ≤ 621 := by
              by_cases hle : (x - 3) / p4 ≤ U
              · have hk_eq : k = (x - 3) / p4 := Nat.min_eq_right hle
                have : k * p4 + (x - 3) % p4 = x - 3 := by rw [hk_eq]; exact hdiv
                dsimp [r]; omega
              · have hk_eq : k = U := Nat.min_eq_left (by omega)
                have : U * p4 = p4 * U := mul_comm U p4
                dsimp [r]; rw [hk_eq]; omega
            by_cases hr_good : S0 r
            · have := cov3_of_decomp hp4_pos hdisj (d315_covers hr_good) (hcov k (Or.inr (Or.inr ⟨hk_ge3, hk_leU⟩)))
              dsimp [r] at this
              simpa only [Nat.sub_add_cancel (by omega : k * p4 ≤ x)] using this
            · have hr_bad : r = 307 ∨ (310 ≤ r ∧ r ≤ 314) ∨ r = 317 := by unfold S0 at hr_good; omega
              by_cases hkU : k = U
              · have hU_le : U * p4 ≤ x - 3 := by rw [hkU] at hk_le_x3; exact hk_le_x3
                have hr_eq : r = x - U * p4 := by dsimp [r]; rw [hkU]
                have hmul_sub : U * p4 = (U - 1) * p4 + p4 := by
                  calc U * p4 = ((U - 1) + 1) * p4 := by rw [Nat.sub_add_cancel (by omega)]
                    _ = (U - 1) * p4 + p4 := by ring
                have hr2 : S0 (x - (U - 1) * p4) := by
                  have : x - (U - 1) * p4 = r + p4 := by omega
                  unfold S0; omega
                have hle_sub : (U - 1) * p4 ≤ x := by omega
                have := cov3_of_decomp hp4_pos hdisj (d315_covers hr2) (hcov (U - 1) (Or.inr (Or.inr ⟨by omega, by omega⟩)))
                simpa only [Nat.sub_add_cancel hle_sub] using this
              · have hk_eq : k = (x - 3) / p4 := by
                  by_contra hne
                  have : k = U := Nat.min_eq_left (by omega)
                  exact hkU this
                have hr_le_p4 : r ≤ p4 + 2 := by
                  have : k * p4 + (x - 3) % p4 = x - 3 := by rw [hk_eq]; exact hdiv
                  dsimp [r]; omega
                have hp4_307 : p4 = 307 := by omega
                have hr_307 : r = 307 := by omega
                have hx_eq : x = (k + 1) * p4 := by
                  have : x = k * p4 + p4 := by dsimp [r] at hr_307; omega
                  linarith only [this, show (k + 1) * p4 = k * p4 + p4 by ring]
                have := cov3_of_decomp hp4_pos hdisj (d315_covers (x := 0) (by unfold S0; omega))
                  (hcov (k + 1) (Or.inr (Or.inr ⟨by omega, by omega⟩)))
                simpa only [zero_add, ← hx_eq] using this

lemma cov3_p4_pow {p4 : ℕ} (hp4 : p4.Prime) (hlo : 107 ≤ p4) (hhi : p4 ≤ 307) :
    ∀ e4, 1 ≤ e4 → ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 315 * p4 ^ e4 ∧ d < 315 * p4 ^ e4) ∧
      ∃ U, 309 * p4 ^ e4 + 621 ≤ U ∧ Cov3 D U
  | 0, h => by omega
  | 1, _ => by
    obtain ⟨hdvd, hcov⟩ := cov3_base_p4 hp4 hlo hhi
    exact ⟨_, by simpa using hdvd, 309 * p4 + 621, by simp, hcov⟩
  | k + 2, _ => by
    obtain ⟨D, hD_dvd, U, hU, hcov⟩ := cov3_p4_pow hp4 hlo hhi (k + 1) (by omega)
    have hU309 : 309 ≤ U := by
      have : 1 ≤ p4 ^ (k + 1) := Nat.one_le_pow _ _ hp4.pos
      nlinarith
    obtain ⟨hD'_dvd, hcov'⟩ := cov3_step_p4 hp4 hlo hhi hU309 (dvd_mul_right 315 _) hD_dvd hcov
    refine ⟨_, ?_, p4 * U + 621, ?_, hcov'⟩
    · intro d hd
      have := hD'_dvd d hd
      rwa [mul_assoc, ← pow_succ] at this
    · have hp_eq : p4 ^ (k + 2) = p4 * p4 ^ (k + 1) := pow_succ' p4 (k + 1)
      rw [hp_eq]
      nlinarith

lemma cov3_lift_new_prime_aux {D : Finset ℕ} {m q U : ℕ} (hq : q.Prime) (hcop : Nat.Coprime m q)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hcov : Cov3 D U) (hstep : 2 * q + 2 ≤ U) :
    ∀ k, ∃ E : Finset ℕ, (∀ d ∈ E, d ∣ m * q ^ k ∧ d < m * q ^ k) ∧
      Cov3 E (q ^ k * U)
  | 0 => ⟨D, by simpa using hD_dvd, by simpa using hcov⟩
  | k + 1 => by
    obtain ⟨E, hE_dvd, hcovE⟩ := cov3_lift_new_prime_aux hq hcop hD_dvd hcov hstep k
    have hq_pos : 0 < q := hq.pos
    have hdisj : Disjoint D (E.image (· * q)) := by
      apply disjoint_image_mul_of_not_dvd
      intro a ha hqa
      have hqm : q ∣ m := dvd_trans hqa (hD_dvd a ha).1
      have h1 : q ∣ Nat.gcd m q := Nat.dvd_gcd hqm dvd_rfl
      rw [hcop.gcd_eq_one] at h1
      exact hq.not_dvd_one h1
    refine ⟨D ∪ E.image (· * q), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with h1 | h2
      · obtain ⟨hd1, hd2⟩ := hD_dvd d h1
        have hqk : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq_pos
        exact ⟨dvd_mul_of_dvd_left hd1 _, lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m hqk)⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨he1, he2⟩ := hE_dvd e he
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc]; exact mul_dvd_mul_right he1 q
        · rw [pow_succ, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right he2 hq_pos
    · intro x hx
      rcases hx with rfl | rfl | ⟨hx3, hxhi⟩
      · exact ⟨∅, Finset.empty_subset _, rfl⟩
      · obtain ⟨T, hT, hs⟩ := hcov 1 (Or.inr (Or.inl rfl))
        exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
      · by_cases h1 : x ≤ U
        · obtain ⟨T, hT, hs⟩ := hcov x (Or.inr (Or.inr ⟨hx3, h1⟩))
          exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
        · by_cases h2 : x ≤ 3 * q + 2
          · have hr3 : 3 ≤ x - q ∧ x - q ≤ U := by omega
            have := cov3_of_decomp hq_pos hdisj (hcov (x - q) (Or.inr (Or.inr hr3))) (hcovE 1 (Or.inr (Or.inl rfl)))
            simpa only [one_mul, Nat.sub_add_cancel (by omega : q ≤ x)] using this
          · set Uk := q ^ k * U
            have hUk_ge : U ≤ Uk := Nat.le_mul_of_pos_left U (pow_pos hq_pos k)
            set a := min Uk ((x - 3) / q)
            have hdiv : ((x - 3) / q) * q + (x - 3) % q = x - 3 := by
              rw [mul_comm]; exact Nat.div_add_mod (x - 3) q
            have hmod := Nat.mod_lt (x - 3) hq_pos
            have ha_ge3 : 3 ≤ a := by
              have : 3 ≤ (x - 3) / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
              omega
            have ha_leUk : a ≤ Uk := Nat.min_le_left _ _
            have ha_le_x3 : a * q ≤ x - 3 := by
              have : a * q ≤ ((x - 3) / q) * q := Nat.mul_le_mul_right q (Nat.min_le_right _ _)
              omega
            have ha_le_x : a * q ≤ x := by omega
            have hr_lo : 3 ≤ x - a * q := by omega
            have hr_hi : x - a * q ≤ U := by
              by_cases hle : (x - 3) / q ≤ Uk
              · have ha_eq : a = (x - 3) / q := Nat.min_eq_right hle
                have : a * q + (x - 3) % q = x - 3 := by rw [ha_eq]; exact hdiv
                omega
              · have ha_eq : a = Uk := Nat.min_eq_left (by omega)
                rw [ha_eq]
                have hx_eq : q ^ (k + 1) * U = Uk * q := by dsimp [Uk]; rw [pow_succ]; ring
                omega
            have := cov3_of_decomp hq_pos hdisj (hcov (x - a * q) (Or.inr (Or.inr ⟨hr_lo, hr_hi⟩)))
              (hcovE a (Or.inr (Or.inr ⟨ha_ge3, ha_leUk⟩)))
            simpa only [Nat.sub_add_cancel ha_le_x] using this

/-- General interval covering `[C, U]` (for `311 <= p4 <= 401`). -/
def Covered (D : Finset ℕ) (C U : ℕ) : Prop :=
  ∀ x, C ≤ x → x ≤ U → ∃ T ⊆ D, T.sum id = x

lemma covered_insert {D : Finset ℕ} {C U d : ℕ} (hcov : Covered D C U)
    (hd_not : d ∉ D) (hd_le : d ≤ U - C + 1) (hCU : C ≤ U) :
    Covered (insert d D) C (U + d) := by
  intro x hxC hxU
  by_cases hx : x ≤ U
  · obtain ⟨T, hT, hs⟩ := hcov x hxC hx
    exact ⟨T, hT.trans (Finset.subset_insert d D), hs⟩
  · have hxd_C : C ≤ x - d := by omega
    have hxd_U : x - d ≤ U := by omega
    obtain ⟨T, hT, hs⟩ := hcov (x - d) hxd_C hxd_U
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert (fun h => hd_not (hT h)), hs]
    simp only [id_eq]; omega

lemma covered_lift_new_prime {D : Finset ℕ} {m q C U : ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime m q) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hcov : Covered D C U)
    (hstep : (q + 1) * (C + 1) ≤ U + 3) :
    ∀ k, ∃ E : Finset ℕ,
      (∀ d ∈ E, d ∣ m * q ^ k ∧ d < m * q ^ k) ∧ Covered E C (q ^ k * U)
  | 0 => ⟨D, by simpa using hD_dvd, by simpa using hcov⟩
  | k + 1 => by
    obtain ⟨E, hE_dvd, hcovE⟩ := covered_lift_new_prime hq hcop hC hD_dvd hcov hstep k
    have hq_pos : 0 < q := hq.pos
    have hCU : C ≤ U := by nlinarith [hq.two_le]
    have hdisj : Disjoint D (E.image (· * q)) := by
      apply disjoint_image_mul_of_not_dvd
      intro a ha hqa
      have hqm : q ∣ m := dvd_trans hqa (hD_dvd a ha).1
      have h1 : q ∣ Nat.gcd m q := Nat.dvd_gcd hqm dvd_rfl
      rw [hcop.gcd_eq_one] at h1
      exact hq.not_dvd_one h1
    refine ⟨D ∪ E.image (· * q), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with h1 | h2
      · obtain ⟨hd1, hd2⟩ := hD_dvd d h1
        have hqk : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq_pos
        exact ⟨dvd_mul_of_dvd_left hd1 _, lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m hqk)⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨he1, he2⟩ := hE_dvd e he
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc]; exact mul_dvd_mul_right he1 q
        · rw [pow_succ, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right he2 hq_pos
    · intro x hxC hxU
      by_cases h1 : x ≤ U
      · obtain ⟨T, hT, hs⟩ := hcov x hxC h1
        exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
      · set Uk := q ^ k * U
        have hUk_ge : U ≤ Uk := Nat.le_mul_of_pos_left U (pow_pos hq_pos k)
        set a := min Uk ((x - C) / q)
        have hdiv : ((x - C) / q) * q + (x - C) % q = x - C := by
          rw [mul_comm]; exact Nat.div_add_mod (x - C) q
        have hmod := Nat.mod_lt (x - C) hq_pos
        have ha_geC : C ≤ a := by
          have hqC : C * q ≤ x - C := by
            have : C * q + C ≤ x := by nlinarith [hq.two_le]
            omega
          have : C ≤ (x - C) / q := (Nat.le_div_iff_mul_le hq_pos).mpr hqC
          omega
        have ha_leUk : a ≤ Uk := Nat.min_le_left _ _
        have ha_le_xC : a * q ≤ x - C := by
          have : a * q ≤ ((x - C) / q) * q := Nat.mul_le_mul_right q (Nat.min_le_right _ _)
          omega
        have ha_le_x : a * q ≤ x := by omega
        have hr_lo : C ≤ x - a * q := by omega
        have hr_hi : x - a * q ≤ U := by
          by_cases hle : (x - C) / q ≤ Uk
          · have ha_eq : a = (x - C) / q := Nat.min_eq_right hle
            have : a * q + (x - C) % q = x - C := by rw [ha_eq]; exact hdiv
            have : C + q ≤ U + 1 := by nlinarith [hq.two_le]
            omega
          · have ha_eq : a = Uk := Nat.min_eq_left (by omega)
            rw [ha_eq]
            have hx_eq : q ^ (k + 1) * U = Uk * q := by dsimp [Uk]; rw [pow_succ]; ring
            omega
        have := cov3_of_decomp hq_pos hdisj (hcov (x - a * q) hr_lo hr_hi) (hcovE a ha_geC ha_leUk)
        simpa only [Nat.sub_add_cancel ha_le_x] using this

lemma covered_lift_pow {D BF : Finset ℕ} {m p C U MB : ℕ}
    (hp : p.Prime)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hB_dvd : ∀ b ∈ BF, b ∣ m ∧ b < m ∧ ¬ p ∣ b)
    (hcovD : Covered D C U)
    (hmodB : ∀ r < p, ∃ t ⊆ BF, t.sum id ≤ MB ∧ t.sum id % p = r)
    (hstep : p * C + MB ≤ U + 1) :
    ∀ k, ∃ E : Finset ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧ Covered E C (p ^ k * U)
  | 0 => ⟨D, by simpa using hD_dvd, by simpa using hcovD⟩
  | k + 1 => by
    obtain ⟨E, hE_dvd, hcovE⟩ := covered_lift_pow hp hD_dvd hB_dvd hcovD hmodB hstep k
    have hp_pos : 0 < p := hp.pos
    have hdisj : Disjoint BF (E.image (· * p)) :=
      disjoint_image_mul_of_not_dvd (fun b hb => (hB_dvd b hb).2.2)
    refine ⟨E ∪ (BF ∪ E.image (· * p)), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hE | hBF_Ep
      · obtain ⟨he1, he2⟩ := hE_dvd d hE
        have h1 : m * p ^ k ∣ m * p ^ (k + 1) := mul_dvd_mul_left m (Nat.pow_dvd_pow p (Nat.le_succ k))
        have h2 : m * p ^ k ≤ m * p ^ (k + 1) := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp_pos (Nat.le_succ k))
        exact ⟨dvd_trans he1 h1, lt_of_lt_of_le he2 h2⟩
      · rcases Finset.mem_union.mp hBF_Ep with hB | hEp
        · obtain ⟨hb1, hb2, _⟩ := hB_dvd d hB
          have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp_pos
          exact ⟨dvd_mul_of_dvd_left hb1 _, lt_of_lt_of_le hb2 (Nat.le_mul_of_pos_right m hpk)⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hEp
          obtain ⟨he1, he2⟩ := hE_dvd e he
          refine ⟨?_, ?_⟩
          · rw [pow_succ, ← mul_assoc]; exact mul_dvd_mul_right he1 p
          · rw [pow_succ, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right he2 hp_pos
    · intro x hxC hxU
      set Uk := p ^ k * U
      have hUk_ge : U ≤ Uk := Nat.le_mul_of_pos_left U (pow_pos hp_pos k)
      by_cases hlow : x ≤ Uk
      · obtain ⟨T, hT, hs⟩ := hcovE x hxC hlow
        exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
      · obtain ⟨t, htBF, ht_le, ht_mod⟩ := hmodB (x % p) (Nat.mod_lt x hp_pos)
        have htx : t.sum id ≤ x := by omega
        have hdvd : p ∣ x - t.sum id := by
          have h1 : x % p = t.sum id % p := ht_mod.symm
          exact (Nat.modEq_iff_dvd' htx).mp h1.symm
        set q := (x - t.sum id) / p
        have hqp : q * p = x - t.sum id := Nat.div_mul_cancel hdvd
        have hqC : C ≤ q := by
          have : p * C ≤ x - t.sum id := by omega
          nlinarith
        have hqUk : q ≤ Uk := by
          have hx_eq : p ^ (k + 1) * U = Uk * p := by dsimp [Uk]; rw [pow_succ]; ring
          have : q * p ≤ Uk * p := by omega
          exact Nat.le_of_mul_le_mul_right this hp_pos
        obtain ⟨S, hSE, hSs⟩ := hcovE q hqC hqUk
        have hSimg : S.image (· * p) ⊆ E.image (· * p) := Finset.image_subset_image hSE
        refine ⟨t ∪ S.image (· * p),
          (Finset.union_subset_union htBF hSimg).trans Finset.subset_union_right, ?_⟩
        rw [Finset.sum_union (Disjoint.mono htBF hSimg hdisj),
          sum_image_mul_right hp_pos, hSs, hqp]
        change t.sum id + (x - t.sum id) = x
        omega

/- ### Section 2b: Uniform 2-prime covering & mod-covers (for `311 <= p4 <= 401`) -/

lemma shift_escape_S0 {a b x : ℕ} (ha_lo : 311 ≤ a) (ha_hi : a ≤ 481)
    (hb_lo : 311 ≤ b) (hb_mod_lo : 2 ≤ b % a) (hb_mod_hi : b % a ≤ a - 2)
    (hx_lo : 3 * a + 6 * b + 3 ≤ x) :
    ∃ j : ℕ, (j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 6) ∧
      3 ≤ (x - j * b - 3) / a ∧ S0 ((x - j * b - 3) % a + 3) := by
  have ha_pos : 0 < a := by omega
  have hge_j : ∀ j : ℕ, j ≤ 6 → 3 * a + 3 ≤ x - j * b := fun j hj => by
    have : j * b ≤ 6 * b := Nat.mul_le_mul_right b hj; omega
  have hdiv_ge3 : ∀ j : ℕ, j ≤ 6 → 3 ≤ (x - j * b - 3) / a := fun j hj => by
    have := hge_j j hj
    exact (Nat.le_div_iff_mul_le ha_pos).mpr (by omega)
  set r0 := (x - 3) % a
  by_cases h0 : S0 (r0 + 3)
  · exact ⟨0, Or.inl rfl, by simpa using hdiv_ge3 0 (by omega), by simpa [r0] using h0⟩
  · have hr0_bad : 304 ≤ r0 ∧ r0 ≤ 314 := by
      have hlt := Nat.mod_lt (x - 3) ha_pos
      unfold S0 at h0; omega
    set d := b % a
    have hshift : ∀ j : ℕ, j ≤ 6 →
        ((x - j * b - 3) % a + j * d) % a = r0 := by
      intro j hj
      have hjb6 : j * b ≤ 6 * b := Nat.mul_le_mul_right b hj
      have h1 : (x - j * b - 3) + j * b = x - 3 := by omega
      have h2 := congrArg (· % a) h1
      calc ((x - j * b - 3) % a + j * d) % a
          = (((x - j * b - 3) % a) % a + (j * d) % a) % a := Nat.add_mod _ _ _
        _ = ((x - j * b - 3) % a + (j % a * (d % a)) % a) % a := by rw [Nat.mod_mod, Nat.mul_mod]
        _ = ((x - j * b - 3) % a + (j % a * (b % a)) % a) % a := by dsimp [d]; rw [Nat.mod_mod]
        _ = ((x - j * b - 3) % a + (j * b) % a) % a := by rw [← Nat.mul_mod]
        _ = ((x - j * b - 3) + j * b) % a := (Nat.add_mod _ _ _).symm
        _ = r0 := h2
    have finish_j : ∀ j : ℕ, (j = 1 ∨ j = 3 ∨ j = 6) →
        (11 ≤ j * d ∧ j * d ≤ a - 11) ∨ (11 ≤ j * (a - d) ∧ j * (a - d) ≤ a - 11) →
        ∃ j', (j' = 0 ∨ j' = 1 ∨ j' = 3 ∨ j' = 6) ∧
          3 ≤ (x - j' * b - 3) / a ∧ S0 ((x - j' * b - 3) % a + 3) := by
      intro j hj hrange
      have hj6 : j ≤ 6 := by rcases hj with rfl | rfl | rfl <;> omega
      refine ⟨j, Or.inr hj, hdiv_ge3 j hj6, ?_⟩
      set rj := (x - j * b - 3) % a
      have hrj_lt : rj < a := Nat.mod_lt _ ha_pos
      have hsh := hshift j hj6
      have hrj_out : ¬ (304 ≤ rj ∧ rj ≤ 314) := by
        intro hbad
        rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · have hmod : (rj + j * d) % a = r0 := hsh
          by_cases hlt : rj + j * d < a
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have hlt2 : rj + j * d - a < a := by omega
            have : (rj + j * d) % a = rj + j * d - a := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            rw [this] at hmod; omega
        · have heq : rj + j * d + j * (a - d) = rj + j * a := by
            have : d + (a - d) = a := by omega
            nlinarith
          have hmod2 : (r0 + j * (a - d)) % a = rj := by
            have h1 : (rj + j * d + j * (a - d)) % a = (r0 + j * (a - d)) % a := by
              calc (rj + j * d + j * (a - d)) % a
                  = ((rj + j * d) % a + j * (a - d) % a) % a := Nat.add_mod _ _ _
                _ = (r0 + j * (a - d) % a) % a := by rw [hsh]
                _ = (r0 % a + j * (a - d) % a) % a := by rw [Nat.mod_eq_of_lt (Nat.mod_lt _ ha_pos)]
                _ = (r0 + j * (a - d)) % a := (Nat.add_mod _ _ _).symm
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrj_lt] at h1
            exact h1.symm
          by_cases hlt : r0 + j * (a - d) < a
          · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
          · have hlt2 : r0 + j * (a - d) - a < a := by omega
            have : (r0 + j * (a - d)) % a = r0 + j * (a - d) - a := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            rw [this] at hmod2; omega
      unfold S0; omega
    by_cases h1 : 11 ≤ d ∧ d ≤ a - 11
    · exact finish_j 1 (Or.inl rfl) (Or.inl (by omega))
    · by_cases h2 : d ≤ 5
      · exact finish_j 6 (Or.inr (Or.inr rfl)) (Or.inl (by omega))
      · by_cases h3 : d ≤ 10
        · exact finish_j 3 (Or.inr (Or.inl rfl)) (Or.inl (by omega))
        · by_cases h4 : a - d ≤ 5
          · exact finish_j 6 (Or.inr (Or.inr rfl)) (Or.inr (by omega))
          · exact finish_j 3 (Or.inr (Or.inl rfl)) (Or.inr (by omega))

lemma cov_two_primes {a b K : ℕ} {TA : Finset ℕ}
    (ha : a.Prime) (hb : b.Prime)
    (ha_lo : 311 ≤ a) (ha_hi : a ≤ 481) (hab : a < b) (hb_hi : b ≤ 633)
    (hb_mod_lo : 2 ≤ b % a) (hb_mod_hi : b % a ≤ a - 2)
    (hTA_sub : TA ⊆ PD315) (hTA_cov : ∀ k, 3 ≤ k → k ≤ K → ∃ T ⊆ TA, T.sum id = k) :
    let D := D315 ∪ TA.image (· * a) ∪ B3.image (· * b)
    (∀ d ∈ D, d ∣ 315 * a * b ∧ d < 315 * a * b) ∧
    Covered D (3 * a + 6 * b + 3) (K * a) := by
  have ha_pos : 0 < a := ha.pos
  have hb_pos : 0 < b := hb.pos
  have hdisj1 : Disjoint D315 (TA.image (· * a)) :=
    disjoint_image_mul_of_not_dvd (fun x hx => d315_not_dvd_gt7 hx ha (by omega))
  have hdisj2 : Disjoint (D315 ∪ TA.image (· * a)) (B3.image (· * b)) := by
    apply disjoint_image_mul_of_not_dvd
    intro x hx hbx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact d315_not_dvd_gt7 h1 hb (by omega) hbx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
      rcases hb.dvd_mul.mp hbx with hby | hba
      · exact d315_not_dvd_gt7 (pd315_sub_d315 (hTA_sub hy)) hb (by omega) hby
      · have := (Nat.prime_dvd_prime_iff_eq hb ha).mp hba; omega
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨hd1, hd2⟩ := d315_dvd h1
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 a) b, by nlinarith⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hy1, hy2⟩ := pd315_dvd (hTA_sub hy)
        exact ⟨dvd_mul_of_dvd_left (mul_dvd_mul_right hy1 a) b, by nlinarith⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h3
      obtain ⟨hy1, hy2⟩ := pd315_dvd (b3_sub_pd315 hy)
      refine ⟨?_, by nlinarith⟩
      have : y * b ∣ 315 * b := mul_dvd_mul_right hy1 b
      have hmul : 315 * b ∣ 315 * a * b := ⟨a, by ring⟩
      exact dvd_trans this hmul
  · intro x hx_lo hx_hi
    obtain ⟨j, hj, hk_lo, hr_S0⟩ := shift_escape_S0 ha_lo ha_hi (by omega) hb_mod_lo hb_mod_hi hx_lo
    have hj6 : j ≤ 6 := by rcases hj with rfl | rfl | rfl | rfl <;> omega
    set k := (x - j * b - 3) / a
    set r := (x - j * b - 3) % a + 3
    have hjb6 : j * b ≤ 6 * b := Nat.mul_le_mul_right b hj6
    have hdiv : k * a + (x - j * b - 3) % a = x - j * b - 3 := by
      dsimp [k]; rw [mul_comm]; exact Nat.div_add_mod (x - j * b - 3) a
    have hk_hi : k ≤ K := by
      have : k * a ≤ K * a := by omega
      exact Nat.le_of_mul_le_mul_right this ha_pos
    have hx_eq : r + k * a + j * b = x := by dsimp [r]; omega
    obtain ⟨T0, hT0, hs0⟩ := d315_covers hr_S0
    obtain ⟨TA', hTA', hsA⟩ := hTA_cov k hk_lo hk_hi
    obtain ⟨TB', hTB', hsB⟩ := b3_covers (j := j) (by rcases hj with rfl | rfl | rfl | rfl <;> simp)
    have h12 := cov3_of_decomp ha_pos hdisj1 ⟨T0, hT0, hs0⟩ ⟨TA', hTA', hsA⟩
    obtain ⟨T12, hT12, hs12⟩ := h12
    have h123 := cov3_of_decomp hb_pos hdisj2 ⟨T12, hT12, hs12⟩ ⟨TB', hTB', hsB⟩
    obtain ⟨T, hT, hs⟩ := h123
    exact ⟨T, hT, by rw [hs, hx_eq]⟩

lemma prime_mod_bounds_311_633 {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (ha_lo : 311 ≤ a) (ha_hi : a ≤ 481) (hab : a < b) (hb_hi : b ≤ 633) :
    2 ≤ b % a ∧ b % a ≤ a - 2 := by
  have ha_odd : a % 2 = 1 := ha.eq_two_or_odd.resolve_left (by omega)
  have hb_odd : b % 2 = 1 := hb.eq_two_or_odd.resolve_left (by omega)
  by_cases h2a : b < 2 * a
  · have hmod : b % a = b - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hne : b ≠ 2 * a - 1 := by
      intro heq
      have ha317 : a ≤ 317 := by omega
      have ha_cases : a = 311 ∨ a = 313 ∨ a = 317 := by
        interval_cases a <;> first | (simp; done) | (exfalso; norm_num at ha)
      rcases ha_cases with rfl | rfl | rfl <;> (rw [heq] at hb; norm_num at hb)
    omega
  · have ha313 : a ≤ 316 := by omega
    have ha_cases : a = 311 ∨ a = 313 := by
      interval_cases a <;> first | (simp; done) | (exfalso; norm_num at ha)
    rcases ha_cases with rfl | rfl
    · have hb_cases : b = 631 := by
        interval_cases b <;> first | (simp; done) | (exfalso; norm_num at hb)
      subst hb_cases; decide
    · have hb_cases : b = 631 := by
        interval_cases b <;> first | (simp; done) | (exfalso; norm_num at hb)
      subst hb_cases; decide

lemma bf_mod_cover {a b p : ℕ} (ha : a.Prime) (hb : b.Prime) (hp : p.Prime)
    (ha_lo : 311 ≤ a) (ha_hi : a ≤ 481) (hab : a < b) (hb_hi : b ≤ 633)
    (hp_lo : 7 < p) (hp_hi : p ≤ 481) (hpa : p ≠ a) (hpb : p ≠ b) :
    ∃ BF : Finset ℕ,
      (∀ x ∈ BF, x ∣ 315 * a * b ∧ x < 315 * a * b ∧ ¬ p ∣ x) ∧
      (∀ r < p, ∃ t ⊆ BF, t.sum id ≤ 6000 ∧ t.sum id % p = r) := by
  obtain ⟨hmlo, hmhi⟩ := prime_mod_bounds_311_633 ha hb ha_lo ha_hi hab hb_hi
  obtain ⟨hD_dvd, hcov⟩ := cov_two_primes (K := 37) ha hb ha_lo ha_hi hab hb_hi hmlo hmhi a6_sub_pd315
    (fun k hk1 hk2 => a6_covers ⟨by omega, by omega, by omega⟩)
  refine ⟨D315 ∪ A6.image (· * a) ∪ B3.image (· * b), ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hD_dvd x hx
    refine ⟨h1, h2, ?_⟩
    intro hpx
    have hp_prod : p ∣ 315 * a * b := dvd_trans hpx h1
    rcases hp.dvd_mul.mp hp_prod with hp315a | hpb'
    · rcases hp.dvd_mul.mp hp315a with hp315 | hpa'
      · have hcop := coprime_315_of_gt7 hp hp_lo
        have hd1 : p ∣ Nat.gcd 315 p := Nat.dvd_gcd hp315 dvd_rfl
        rw [hcop.gcd_eq_one] at hd1; exact hp.not_dvd_one hd1
      · exact hpa ((Nat.prime_dvd_prime_iff_eq hp ha).mp hpa')
    · exact hpb ((Nat.prime_dvd_prime_iff_eq hp hb).mp hpb')
  · intro r hr
    set L := 3 * a + 6 * b + 3
    have hL_hi : L + p ≤ 6000 := by dsimp [L]; omega
    have hL_le : L + p ≤ 37 * a := by dsimp [L]; omega
    set delta := (r + p - L % p) % p
    have hdelta_lt : delta < p := Nat.mod_lt _ hp.pos
    set x := L + delta
    have hx_lo : L ≤ x := Nat.le_add_right L delta
    have hx_hi : x ≤ 37 * a := by omega
    obtain ⟨t, ht, hts⟩ := hcov x hx_lo hx_hi
    refine ⟨t, ht, by omega, ?_⟩
    rw [hts]
    have hLp : L % p < p := Nat.mod_lt L hp.pos
    have hmod : (L + delta) % p = r := by
      dsimp [delta]
      have h1 : L % p + (r + p - L % p) = r + p := by omega
      calc (L + (r + p - L % p) % p) % p
          = (L % p + ((r + p - L % p) % p) % p) % p := Nat.add_mod _ _ _
        _ = ((L % p) % p + (r + p - L % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (L % p + (r + p - L % p)) % p := (Nat.add_mod _ _ _).symm
        _ = (r + p) % p := by rw [h1]
        _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    exact hmod

lemma base_315_p4_p5 {p4 p5 : ℕ} (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_lo : 311 ≤ p4) (hp4_hi : p4 ≤ 401) (hp45 : p4 < p5) (hp5_hi : p5 ≤ 481) :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ 315 * p4 * p5 ∧ d < 315 * p4 * p5) ∧
      ∃ U, 309 * p4 * p5 ≤ U ∧ Covered D 4100 U := by
  obtain ⟨hmlo, hmhi⟩ := prime_mod_bounds_311_633 hp4 hp5 hp4_lo (by omega) hp45 (by omega)
  obtain ⟨hD0_dvd, hcov0⟩ := cov_two_primes (K := 306) hp4 hp5 hp4_lo (by omega) hp45 (by omega)
    hmlo hmhi Subset.rfl (fun k hk1 hk2 => pd315_covers ⟨by omega, by omega, by omega⟩)
  set D0 := D315 ∪ PD315.image (· * p4) ∪ B3.image (· * p5)
  have hcov0' : Covered D0 4100 (306 * p4) := fun x h1 h2 => hcov0 x (by omega) h2
  -- Helper: adding a list of distinct proper divisors of 315 * p4 * p5 disjoint from current set
  have step_mul : ∀ (D : Finset ℕ) (U d : ℕ),
      (∀ x ∈ D, x ∣ 315 * p4 * p5 ∧ x < 315 * p4 * p5) →
      Covered D 4100 U → 4100 ≤ U → d ∣ 315 * p4 * p5 → d < 315 * p4 * p5 →
      d ∉ D → d ≤ U - 4100 + 1 →
      (∀ x ∈ insert d D, x ∣ 315 * p4 * p5 ∧ x < 315 * p4 * p5) ∧ Covered (insert d D) 4100 (U + d) := by
    intro D U d hDd hc hU hdd hdl hdn hdle
    refine ⟨?_, covered_insert hc hdn hdle hU⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxD
    · exact ⟨hdd, hdl⟩
    · exact hDd x hxD
  -- Show any element of D0 has: either not div by p5 (in D315 or PD315*p4) or is in {1,3,5}*p5
  have hnot_in_D0_p5 : ∀ k : ℕ, k ∣ 315 → k ∉ ({1, 3, 5} : Finset ℕ) → k * p5 ∉ D0 := by
    intro k hk hkn hmem
    rcases Finset.mem_union.mp hmem with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact d315_not_dvd_gt7 h1 hp5 (by omega) (dvd_mul_left p5 k)
      · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp h2
        have hp5_ya : p5 ∣ y * p4 := by rw [hy_eq]; exact dvd_mul_left p5 k
        rcases hp5.dvd_mul.mp hp5_ya with hp5y | hp54
        · exact d315_not_dvd_gt7 (pd315_sub_d315 hy) hp5 (by omega) hp5y
        · have := (Nat.prime_dvd_prime_iff_eq hp5 hp4).mp hp54; omega
    · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp h3
      have : y = k := Nat.eq_of_mul_eq_mul_right hp5.pos hy_eq
      subst this
      exact hkn hy
  -- Similarly 315 * p4 is not in D0 or {7,9,15,21,35,45,63,105,315}*p5, and k*p4*p5 (k in PD315) is not in prior sets
  have add_chain : ∀ (l : List ℕ) (D : Finset ℕ) (U : ℕ),
      (∀ x ∈ D, x ∣ 315 * p4 * p5 ∧ x < 315 * p4 * p5) →
      Covered D 4100 U → 4100 ≤ U →
      l.Nodup → (∀ d ∈ l, d ∣ 315 * p4 * p5 ∧ d < 315 * p4 * p5 ∧ d ∉ D) →
      (∀ i (hi : i < l.length), l[i] ≤ U + (l.take i).sum - 4100 + 1) →
      ∃ D' : Finset ℕ, (∀ x ∈ D', x ∣ 315 * p4 * p5 ∧ x < 315 * p4 * p5) ∧
        Covered D' 4100 (U + l.sum) := by
    intro l
    induction l with
    | nil =>
      intro D U hDd hc _ _ _ _
      exact ⟨D, hDd, by simpa using hc⟩
    | cons d rest ih =>
      intro D U hDd hc hU hnd hprops hstep
      have hnd_p := List.nodup_cons.mp hnd
      have hd_p := hprops d (List.mem_cons_self ..)
      have hd_le : d ≤ U - 4100 + 1 := by
        have := hstep 0 (by simp)
        simpa using this
      obtain ⟨hD1, hc1⟩ := step_mul D U d hDd hc hU hd_p.1 hd_p.2.1 hd_p.2.2 hd_le
      have hprops' : ∀ x ∈ rest, x ∣ 315 * p4 * p5 ∧ x < 315 * p4 * p5 ∧ x ∉ insert d D := by
        intro x hx
        have hxp := hprops x (List.mem_cons_of_mem d hx)
        refine ⟨hxp.1, hxp.2.1, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hxD
        · exact hnd_p.1 hx
        · exact hxp.2.2 hxD
      have hstep' : ∀ i (hi : i < rest.length), rest[i] ≤ (U + d) + (rest.take i).sum - 4100 + 1 := by
        intro i hi
        have h1 := hstep (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at h1
        rwa [← add_assoc] at h1
      obtain ⟨D', hD'd, hc'⟩ := ih (insert d D) (U + d) hD1 hc1 (by omega) hnd_p.2 hprops' hstep'
      refine ⟨D', hD'd, ?_⟩
      simpa [List.sum_cons, add_assoc] using hc'
  -- Build the 21-element list of additional proper divisors of 315 * p4 * p5!
  set L : List ℕ :=
    [7 * p5, 9 * p5, 15 * p5, 21 * p5, 35 * p5, 45 * p5, 63 * p5, 105 * p5, 315 * p5,
     315 * p4,
     1 * p4 * p5, 3 * p4 * p5, 5 * p4 * p5, 7 * p4 * p5, 9 * p4 * p5, 15 * p4 * p5,
     21 * p4 * p5, 35 * p4 * p5, 45 * p4 * p5, 63 * p4 * p5, 105 * p4 * p5]
  have hp4_not_p5 : ¬ p4 ∣ p5 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp4 hp5).mp h; omega
  have hp5_not_p4 : ¬ p5 ∣ p4 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp5 hp4).mp h; omega
  have h315p4_not : 315 * p4 ∉ D0 := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (d315_dvd h1).2; nlinarith
      · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp h2
        have : y = 315 := Nat.eq_of_mul_eq_mul_right hp4.pos hy_eq
        have := (pd315_dvd hy).2; omega
    · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp h3
      have hp5_3154 : p5 ∣ 315 * p4 := by rw [← hy_eq]; exact dvd_mul_left p5 y
      rcases hp5.dvd_mul.mp hp5_3154 with h1 | h2
      · have hcop := coprime_315_of_gt7 hp5 (by omega)
        have hd1 : p5 ∣ Nat.gcd 315 p5 := Nat.dvd_gcd h1 dvd_rfl
        rw [hcop.gcd_eq_one] at hd1; exact hp5.not_dvd_one hd1
      · exact hp5_not_p4 h2
  have hk45_not : ∀ k : ℕ, 1 ≤ k → k * p4 * p5 ∉ D0 := by
    intro k _ hmem
    have hp4_d : p4 ∣ k * p4 * p5 := ⟨k * p5, by ring⟩
    have hp5_d : p5 ∣ k * p4 * p5 := dvd_mul_left p5 (k * p4)
    rcases Finset.mem_union.mp hmem with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact d315_not_dvd_gt7 h1 hp5 (by omega) hp5_d
      · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp h2
        rw [← hy_eq] at hp5_d
        rcases hp5.dvd_mul.mp hp5_d with h1 | h2
        · exact d315_not_dvd_gt7 (pd315_sub_d315 hy) hp5 (by omega) h1
        · exact hp5_not_p4 h2
    · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp h3
      rw [← hy_eq] at hp4_d
      rcases hp4.dvd_mul.mp hp4_d with h1 | h2
      · exact d315_not_dvd_gt7 (pd315_sub_d315 (b3_sub_pd315 hy)) hp4 (by omega) h1
      · exact hp4_not_p5 h2
  have hL_nodup : L.Nodup := by
    set L1 : List ℕ := ([7, 9, 15, 21, 35, 45, 63, 105, 315] : List ℕ).map (· * p5)
    set L2 : List ℕ := ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105] : List ℕ).map (fun k => k * p4 * p5)
    have hL_eq : L = L1 ++ (315 * p4 :: L2) := rfl
    rw [hL_eq, List.nodup_append, List.nodup_cons]
    have h1_nd : L1.Nodup :=
      (by decide : ([7, 9, 15, 21, 35, 45, 63, 105, 315] : List ℕ).Nodup).map
        (fun a b h => Nat.eq_of_mul_eq_mul_right hp5.pos h)
    have h2_nd : L2.Nodup :=
      (by decide : ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105] : List ℕ).Nodup).map
        (fun a b h => Nat.eq_of_mul_eq_mul_right hp4.pos (Nat.eq_of_mul_eq_mul_right hp5.pos h))
    have hnot_p4_L1 : ∀ a ∈ L1, ¬ p4 ∣ a := by
      intro a ha hda
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      rcases hp4.dvd_mul.mp hda with hdk | hd5
      · have hk315 : k ∣ 315 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hcop := coprime_315_of_gt7 hp4 (by omega)
        have hd1 : p4 ∣ Nat.gcd 315 p4 := Nat.dvd_gcd (dvd_trans hdk hk315) dvd_rfl
        rw [hcop.gcd_eq_one] at hd1; exact hp4.not_dvd_one hd1
      · exact hp4_not_p5 hd5
    have hnot_p5_3154 : ¬ p5 ∣ 315 * p4 := by
      intro hd
      rcases hp5.dvd_mul.mp hd with h1 | h2
      · have hcop := coprime_315_of_gt7 hp5 (by omega)
        have hd1 : p5 ∣ Nat.gcd 315 p5 := Nat.dvd_gcd h1 dvd_rfl
        rw [hcop.gcd_eq_one] at hd1; exact hp5.not_dvd_one hd1
      · exact hp5_not_p4 h2
    refine ⟨h1_nd, ⟨?_, h2_nd⟩, ?_⟩
    · intro hmem
      obtain ⟨k, _, heq⟩ := List.mem_map.mp hmem
      exact hnot_p5_3154 (heq ▸ dvd_mul_left p5 (k * p4))
    · intro a ha b hb heq
      subst heq
      rcases List.mem_cons.mp hb with rfl | hb2
      · exact hnot_p4_L1 (315 * p4) ha (dvd_mul_left p4 315)
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb2
        exact hnot_p4_L1 (k * p4 * p5) ha ⟨k * p5, by ring⟩
  have hL_props : ∀ d ∈ L, d ∣ 315 * p4 * p5 ∧ d < 315 * p4 * p5 ∧ d ∉ D0 := by
    intro d hd
    have hdiv_p5 : ∀ k : ℕ, k ∣ 315 → k * p5 ∣ 315 * p4 * p5 := fun k hk =>
      dvd_trans (mul_dvd_mul_right hk p5) ⟨p4, by ring⟩
    have hdiv_p45 : ∀ k : ℕ, k ∣ 315 → k * p4 * p5 ∣ 315 * p4 * p5 := fun k hk =>
      mul_dvd_mul_right (mul_dvd_mul_right hk p4) p5
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hdiv_p5 7 (by decide), by nlinarith, hnot_in_D0_p5 7 (by decide) (by decide)⟩
    · exact ⟨hdiv_p5 9 (by decide), by nlinarith, hnot_in_D0_p5 9 (by decide) (by decide)⟩
    · exact ⟨hdiv_p5 15 (by decide), by nlinarith, hnot_in_D0_p5 15 (by decide) (by decide)⟩
    · exact ⟨hdiv_p5 21 (by decide), by nlinarith, hnot_in_D0_p5 21 (by decide) (by decide)⟩
    · exact ⟨hdiv_p5 35 (by decide), by nlinarith, hnot_in_D0_p5 35 (by decide) (by decide)⟩
    · exact ⟨hdiv_p5 45 (by decide), by nlinarith, hnot_in_D0_p5 45 (by decide) (by decide)⟩
    · exact ⟨hdiv_p5 63 (by decide), by nlinarith, hnot_in_D0_p5 63 (by decide) (by decide)⟩
    · exact ⟨hdiv_p5 105 (by decide), by nlinarith, hnot_in_D0_p5 105 (by decide) (by decide)⟩
    · exact ⟨hdiv_p5 315 (by decide), by nlinarith, hnot_in_D0_p5 315 (by decide) (by decide)⟩
    · exact ⟨dvd_mul_right (315 * p4) p5, by nlinarith, h315p4_not⟩
    · exact ⟨hdiv_p45 1 (by decide), by nlinarith, hk45_not 1 (by omega)⟩
    · exact ⟨hdiv_p45 3 (by decide), by nlinarith, hk45_not 3 (by omega)⟩
    · exact ⟨hdiv_p45 5 (by decide), by nlinarith, hk45_not 5 (by omega)⟩
    · exact ⟨hdiv_p45 7 (by decide), by nlinarith, hk45_not 7 (by omega)⟩
    · exact ⟨hdiv_p45 9 (by decide), by nlinarith, hk45_not 9 (by omega)⟩
    · exact ⟨hdiv_p45 15 (by decide), by nlinarith, hk45_not 15 (by omega)⟩
    · exact ⟨hdiv_p45 21 (by decide), by nlinarith, hk45_not 21 (by omega)⟩
    · exact ⟨hdiv_p45 35 (by decide), by nlinarith, hk45_not 35 (by omega)⟩
    · exact ⟨hdiv_p45 45 (by decide), by nlinarith, hk45_not 45 (by omega)⟩
    · exact ⟨hdiv_p45 63 (by decide), by nlinarith, hk45_not 63 (by omega)⟩
    · exact ⟨hdiv_p45 105 (by decide), by nlinarith, hk45_not 105 (by omega)⟩
  have hL_step : ∀ i (hi : i < L.length), L[i] ≤ 306 * p4 + (L.take i).sum - 4100 + 1 := by
    intro i hi
    have h45a : p4 * p5 ≤ 401 * p5 := Nat.mul_le_mul_right p5 hp4_hi
    have h45b : p4 * p5 ≤ p4 * 481 := Nat.mul_le_mul_left p4 hp5_hi
    have h45c : 311 * 311 ≤ p4 * p5 := Nat.mul_le_mul hp4_lo (by omega)
    have hlen : L.length = 21 := rfl
    rw [hlen] at hi
    have hcore : L[i] + 4099 ≤ 306 * p4 + (L.take i).sum := by
      interval_cases i <;>
        (dsimp only [L];
         simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.take, List.sum_cons, List.sum_nil];
         linarith only [hp4_lo, hp4_hi, hp45, hp5_hi, h45a, h45b, h45c])
    have h4100 : 4100 ≤ 306 * p4 + (L.take i).sum := by omega
    omega
  obtain ⟨D', hD'd, hcov'⟩ := add_chain L D0 (306 * p4) hD0_dvd hcov0' (by omega) hL_nodup hL_props hL_step
  have hL_sum : L.sum = 615 * p5 + 315 * p4 + 309 * p4 * p5 := by
    dsimp only [L]; simp only [List.sum_cons, List.sum_nil]; ring
  refine ⟨D', hD'd, 306 * p4 + L.sum, ?_, hcov'⟩
  rw [hL_sum]; nlinarith

/- ## Section 3: Tiny kernel verifiers (`D5 ≠ 6` and `(349, 353, 359)` `E ≠ 666`) -/

def PRIMES_107_307 : List ℕ :=
  [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

def SMALL_PRIMES_17 : List ℕ := [3, 5, 7, 11, 13, 17]

def hasSmallDiv17 (x : ℕ) : Bool :=
  SMALL_PRIMES_17.any (fun d => decide (d < x) && decide (x % d == 0))

lemma not_prime_of_hasSmallDiv17 {x : ℕ} (h : hasSmallDiv17 x = true) : ¬ x.Prime := by
  intro hx
  simp only [hasSmallDiv17, SMALL_PRIMES_17, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨d, hd_mem, hd_lt, hd_mod⟩ := h
  have hd_dvd : d ∣ x := Nat.dvd_of_mod_eq_zero hd_mod
  have hd_ge3 : 3 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hx.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega

def checkOddWalk17 : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | fuel + 1, x, ps =>
    match ps with
    | p :: rest =>
      if x == p then checkOddWalk17 fuel (x + 2) rest
      else if x < p then hasSmallDiv17 x && checkOddWalk17 fuel (x + 2) ps
      else false
    | [] => hasSmallDiv17 x && checkOddWalk17 fuel (x + 2) []

lemma checkOddWalk17_sound :
    ∀ (fuel x : ℕ) (ps : List ℕ),
      x % 2 = 1 → checkOddWalk17 fuel x ps = true →
      ∀ q : ℕ, q.Prime → q % 2 = 1 → x ≤ q → q < x + 2 * fuel → q ∈ ps
  | 0, _, _, _, _, _, _, _, hlo, hhi => by omega
  | fuel + 1, x, ps, hxodd, hchk, q, hq, hqodd, hlo, hhi => by
    cases ps with
    | nil =>
      simp only [checkOddWalk17, Bool.and_eq_true] at hchk
      by_cases hqx : q = x
      · subst hqx; exact absurd hq (not_prime_of_hasSmallDiv17 hchk.1)
      · exact checkOddWalk17_sound fuel (x + 2) [] (by omega) hchk.2 q hq hqodd (by omega) (by omega)
    | cons p rest =>
      simp only [checkOddWalk17] at hchk
      by_cases hxp : x = p
      · simp only [hxp, beq_self_eq_true, ↓reduceIte] at hchk
        by_cases hqp : q = p
        · subst hqp; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem p
            (checkOddWalk17_sound fuel (p + 2) rest (by omega) hchk q hq hqodd (by omega) (by omega))
      · have hbeq : (x == p) = false := beq_false_of_ne hxp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hlt : x < p
        · simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hchk
          by_cases hqx : q = x
          · subst hqx; exact absurd hq (not_prime_of_hasSmallDiv17 hchk.1)
          · exact checkOddWalk17_sound fuel (x + 2) (p :: rest) (by omega) hchk.2 q hq hqodd (by omega) (by omega)
        · simp only [hlt, ↓reduceIte] at hchk
          exact absurd hchk Bool.false_ne_true

lemma ok_primes_107_307 : checkOddWalk17 101 107 PRIMES_107_307 = true := by decide

lemma mem_PRIMES_107_307 {p : ℕ} (hp : p.Prime) (hlo : 107 ≤ p) (hhi : p ≤ 307) :
    p ∈ PRIMES_107_307 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  exact checkOddWalk17_sound 101 107 PRIMES_107_307 (by decide) ok_primes_107_307 p hp hodd hlo (by omega)

def checkE5Pow (pe4 A B p5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5 =>
    if 315 * pe4 * pe5 * (p5 + 2) * (p5 + 4) ≥ LIMIT then true
    else if B * s5 ≥ A * pe5 then true
    else decide (A * pe5 ≠ B * s5 + 1) && checkE5Pow pe4 A B p5 fuel (pe5 * p5) (s5 * p5 + 1)

def checkE4D5 (p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4 =>
    if 315 * pe4 * (p4 + 2) * (p4 + 4) * (p4 + 6) ≥ LIMIT then true
    else
      let A := 105 * pe4
      let B := 104 * s4
      if B ≥ A then true
      else
        let d := A - B
        let p5_1 := (B + 1) / d
        let ok1 := decide ((B + 1) % d ≠ 0) || decide (p5_1 ≤ p4) ||
          decide (315 * pe4 * p5_1 * (p5_1 + 2) * (p5_1 + 4) ≥ LIMIT)
        let p5_2 := B / d + 1
        let ok2 := decide (p5_2 ≤ p4) || checkE5Pow pe4 A B p5_2 20 (p5_2 * p5_2) (p5_2 * p5_2 + p5_2 + 1)
        ok1 && ok2 && checkE4D5 p4 fuel (pe4 * p4) (s4 * p4 + 1)

lemma ok_d5_ne_6 : PRIMES_107_307.all (fun p4 => checkE4D5 p4 20 p4 (p4 + 1)) = true := by decide

lemma checkE5Pow_sound {pe4 A B p5 e5 : ℕ} (hp5 : p5.Prime)
    (hlim : 315 * pe4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) < LIMIT)
    (heq : A * p5 ^ e5 = B * powSum p5 e5 + 1) :
    ∀ fuel e, 2 ≤ e → e ≤ e5 → checkE5Pow pe4 A B p5 fuel (p5 ^ e) (powSum p5 e) = true → False
  | 0, _, _, _, hchk => by simp [checkE5Pow] at hchk
  | fuel + 1, e, he2, hee5, hchk => by
    simp only [checkE5Pow] at hchk
    by_cases h1 : 315 * pe4 * p5 ^ e * (p5 + 2) * (p5 + 4) ≥ LIMIT
    · have := Nat.pow_le_pow_right hp5.pos hee5
      have hle : 315 * pe4 * p5 ^ e * (p5 + 2) * (p5 + 4) ≤ 315 * pe4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this))
      omega
    · simp only [h1, ↓reduceIte] at hchk
      by_cases h2 : B * powSum p5 e ≥ A * p5 ^ e
      · -- Since powSum p5 e / p5^e is strictly increasing in e, B * powSum p5 e5 >= A * p5^e5, contradicting heq!
        have hmono : ∀ k, powSum p5 e * p5 ^ k ≤ powSum p5 (e + k) := by
          intro k; induction k with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, ← mul_assoc, ← add_assoc, powSum]
            exact le_trans (Nat.mul_le_mul_right p5 ih) (Nat.le_succ _)
        set k := e5 - e
        have hk : e + k = e5 := Nat.add_sub_of_le hee5
        have hm := hmono k
        rw [hk] at hm
        have hpow : p5 ^ e5 = p5 ^ e * p5 ^ k := by rw [← pow_add, hk]
        have : A * p5 ^ e5 ≤ B * powSum p5 e5 := by
          calc A * p5 ^ e5 = (A * p5 ^ e) * p5 ^ k := by rw [hpow]; ring
            _ ≤ (B * powSum p5 e) * p5 ^ k := Nat.mul_le_mul_right _ h2
            _ = B * (powSum p5 e * p5 ^ k) := by ring
            _ ≤ B * powSum p5 e5 := Nat.mul_le_mul_left B hm
        omega
      · simp only [h2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        by_cases h3 : e = e5
        · subst h3; exact hchk.1 heq
        · have hchk' : checkE5Pow pe4 A B p5 fuel (p5 ^ (e + 1)) (powSum p5 (e + 1)) = true := by
            rw [pow_succ, powSum]; exact hchk.2
          exact checkE5Pow_sound hp5 hlim heq fuel (e + 1) (by omega) (by omega) hchk'

lemma checkE4D5_sound {p4 e4 p5 e5 : ℕ} (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_3 : 3 ≤ p4) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (hp45 : p4 < p5)
    (hlim : 315 * p4 ^ e4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) < LIMIT)
    (hdef4 : 104 * powSum p4 e4 < 105 * p4 ^ e4)
    (heq : 105 * p4 ^ e4 * p5 ^ e5 = 104 * powSum p4 e4 * powSum p5 e5 + 1) :
    ∀ fuel e, 1 ≤ e → e ≤ e4 → checkE4D5 p4 fuel (p4 ^ e) (powSum p4 e) = true → False
  | 0, _, _, _, hchk => by simp [checkE4D5] at hchk
  | fuel + 1, e, he1, hee4, hchk => by
    simp only [checkE4D5] at hchk
    by_cases h1 : 315 * p4 ^ e * (p4 + 2) * (p4 + 4) * (p4 + 6) ≥ LIMIT
    · have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
      have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
      have hp45_2 : p4 + 2 ≤ p5 := by omega
      have h_pow4 := Nat.pow_le_pow_right hp4.pos hee4
      have h_pow5 : p4 + 2 ≤ p5 ^ e5 := le_trans hp45_2 (Nat.le_self_pow (by omega) p5)
      have hle : 315 * p4 ^ e * (p4 + 2) * (p4 + 4) * (p4 + 6) ≤
          315 * p4 ^ e4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h_pow4) h_pow5) (by omega)) (by omega)
      omega
    · simp only [h1, ↓reduceIte] at hchk
      by_cases h2 : 104 * powSum p4 e ≥ 105 * p4 ^ e
      · have hmono : ∀ k, powSum p4 e * p4 ^ k ≤ powSum p4 (e + k) := by
          intro k; induction k with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, ← mul_assoc, ← add_assoc, powSum]
            exact le_trans (Nat.mul_le_mul_right p4 ih) (Nat.le_succ _)
        set k := e4 - e
        have hk : e + k = e4 := Nat.add_sub_of_le hee4
        have hm := hmono k; rw [hk] at hm
        have hpow : p4 ^ e4 = p4 ^ e * p4 ^ k := by rw [← pow_add, hk]
        have : 105 * p4 ^ e4 ≤ 104 * powSum p4 e4 := by
          calc 105 * p4 ^ e4 = (105 * p4 ^ e) * p4 ^ k := by rw [hpow]; ring
            _ ≤ (104 * powSum p4 e) * p4 ^ k := Nat.mul_le_mul_right _ h2
            _ = 104 * (powSum p4 e * p4 ^ k) := by ring
            _ ≤ 104 * powSum p4 e4 := Nat.mul_le_mul_left 104 hm
        omega
      · simp only [h2, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases h3 : e = e4
        · subst h3
          set A := 105 * p4 ^ e
          set B := 104 * powSum p4 e
          set d := A - B
          have hd_pos : 0 < d := by omega
          have hAB : B + d = A := by omega
          by_cases he5_1 : e5 = 1
          · subst he5_1
            have hps1 : powSum p5 1 = p5 + 1 := by simp [powSum]
            rw [pow_one] at heq hlim
            rw [hps1] at heq
            have hdp5 : d * p5 = B + 1 := by
              have h1' : (B + d) * p5 = A * p5 := congrArg (· * p5) hAB
              have h2' : (B + d) * p5 = B * p5 + d * p5 := by ring
              have h3' : B * (p5 + 1) = B * p5 + B := by ring
              omega
            have hmod0 : (B + 1) % d = 0 := by rw [← hdp5, mul_comm]; exact Nat.mul_mod_left p5 d
            have hdiv_eq : (B + 1) / d = p5 := by rw [← hdp5]; exact Nat.mul_div_right p5 hd_pos
            have hok1 := hchk.1.1
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hok1
            rw [hdiv_eq] at hok1
            rcases hok1 with (hc | hc) | hc
            · exact hc hmod0
            · omega
            · omega
          · have he5_2 : 2 ≤ e5 := by omega
            have hps_split : powSum p5 e5 = p5 ^ e5 + powSum p5 (e5 - 1) := by
              have he5_s : e5 = (e5 - 1) + 1 := by omega
              conv_lhs => rw [he5_s]
              rw [powSum_succ_split, ← he5_s]
            have hdp_eq : d * p5 ^ e5 = B * powSum p5 (e5 - 1) + 1 := by
              have h1' : (B + d) * p5 ^ e5 = A * p5 ^ e5 := congrArg (· * p5 ^ e5) hAB
              have h2' : (B + d) * p5 ^ e5 = B * p5 ^ e5 + d * p5 ^ e5 := by ring
              rw [hps_split, mul_add] at heq
              omega
            have hpow_ge : p5 ^ (e5 - 1) < powSum p5 (e5 - 1) := by
              have h1' : e5 - 1 = (e5 - 2) + 1 := by omega
              rw [h1', pow_succ, powSum]
              have := pow_le_powSum p5 (e5 - 2)
              nlinarith [hp5.pos]
            have hB_lt : B < d * p5 := by
              have hpow_s : p5 ^ e5 = p5 ^ (e5 - 1) * p5 := by
                have : e5 = (e5 - 1) + 1 := by omega
                conv_lhs => rw [this]
                rw [pow_succ]
              have hB_pos : 0 < B := by dsimp [B]; exact Nat.mul_pos (by omega) (powSum_pos p4 e)
              have h1' : B * p5 ^ (e5 - 1) < d * p5 ^ e5 := by
                have := Nat.mul_lt_mul_of_pos_left hpow_ge hB_pos; omega
              rw [hpow_s] at h1'
              have h2' : B * p5 ^ (e5 - 1) < (d * p5) * p5 ^ (e5 - 1) := by
                linarith only [h1', show d * (p5 ^ (e5 - 1) * p5) = (d * p5) * p5 ^ (e5 - 1) by ring]
              exact Nat.lt_of_mul_lt_mul_right h2'
            have hd_le_B : d * (p5 - 1) ≤ B := by
              by_contra hgt; push Not at hgt
              have hmul_sub := powSum_mul_sub_one hp5.one_lt (e5 - 1)
              have he5_s : e5 - 1 + 1 = e5 := by omega
              rw [he5_s] at hmul_sub
              have hmul1 : d * p5 ^ e5 * (p5 - 1) = B * powSum p5 (e5 - 1) * (p5 - 1) + (p5 - 1) := by
                have := congrArg (· * (p5 - 1)) hdp_eq; linarith only [this, show (B * powSum p5 (e5 - 1) + 1) * (p5 - 1) = B * powSum p5 (e5 - 1) * (p5 - 1) + (p5 - 1) by ring]
              have hmul2 : B * (powSum p5 (e5 - 1) * (p5 - 1) + 1) = B * p5 ^ e5 := congrArg (B * ·) hmul_sub
              have hmul3 : B * powSum p5 (e5 - 1) * (p5 - 1) + B = B * p5 ^ e5 := by
                linarith only [hmul2, show B * (powSum p5 (e5 - 1) * (p5 - 1) + 1) = B * powSum p5 (e5 - 1) * (p5 - 1) + B by ring]
              have hdiff : (d * (p5 - 1)) * p5 ^ e5 ≥ (B + 1) * p5 ^ e5 := Nat.mul_le_mul_right _ hgt
              have hp5_sq : p5 ^ 2 ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he5_2
              have hp5_big : p5 ≤ p5 ^ e5 := le_trans (by nlinarith [hp5.two_le]) hp5_sq
              have hcomm : d * p5 ^ e5 * (p5 - 1) = d * (p5 - 1) * p5 ^ e5 := by ring
              have hexp : (B + 1) * p5 ^ e5 = B * p5 ^ e5 + p5 ^ e5 := by ring
              omega
            have hp5_eq : B / d + 1 = p5 := by
              have hdm := Nat.div_add_mod B d
              have hml := Nat.mod_lt B hd_pos
              set q := B / d
              have hq1 : p5 - 1 ≤ q := by
                by_contra hlt; push Not at hlt
                have : d * (q + 1) ≤ d * (p5 - 1) := Nat.mul_le_mul_left d (by omega)
                have : d * (q + 1) = d * q + d := by ring
                omega
              have hq2 : q < p5 := by
                by_contra hge; push Not at hge
                have : d * p5 ≤ d * q := Nat.mul_le_mul_left d hge
                omega
              omega
            have hok2 := hchk.1.2
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hok2
            rw [hp5_eq] at hok2
            rcases hok2 with hle | hpow
            · omega
            · have hp2_eq : p5 * p5 = p5 ^ 2 := by ring
              have hps2_eq : p5 ^ 2 + p5 + 1 = powSum p5 2 := by simp [powSum]; ring
              rw [hp2_eq, hps2_eq] at hpow
              exact checkE5Pow_sound hp5 hlim heq 20 2 le_rfl he5_2 hpow
        · have hchk' : checkE4D5 p4 fuel (p4 ^ (e + 1)) (powSum p4 (e + 1)) = true := by
            rw [pow_succ, powSum]; exact hchk.2
          exact checkE4D5_sound hp4 hp5 hp4_3 he4 he5 hp45 hlim hdef4 heq fuel (e + 1) (by omega) (by omega) hchk'

lemma d5_ne_6 {p4 e4 p5 e5 : ℕ} (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_lo : 107 ≤ p4) (hp4_hi : p4 ≤ 307) (hp45 : p4 < p5)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hlim : 315 * p4 ^ e4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) < LIMIT)
    (hdef4 : 104 * powSum p4 e4 < 105 * p4 ^ e4)
    (heq : 105 * p4 ^ e4 * p5 ^ e5 = 104 * powSum p4 e4 * powSum p5 e5 + 1) : False := by
  have hmem := mem_PRIMES_107_307 hp4 hp4_lo hp4_hi
  have hchk := List.all_eq_true.mp ok_d5_ne_6 p4 hmem
  have hchk' : checkE4D5 p4 20 (p4 ^ 1) (powSum p4 1) = true := by
    simpa only [pow_one, powSum, one_mul] using hchk
  exact checkE4D5_sound hp4 hp5 (by omega) he4 he5 hp45 hlim hdef4 heq 20 1 le_rfl he4 hchk'

-- Tiny 20-triple verifier for (349, 353, 359) at E = 666 with p7 >= 665
def check349Pow7 (w6 sig6 p7 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe7, s7 =>
    if w6 * pe7 ≥ LIMIT then true
    else if sig6 * s7 > 2 * w6 * pe7 then decide (sig6 * s7 - 2 * w6 * pe7 ≠ 666)
    else check349Pow7 w6 sig6 p7 fuel (pe7 * p7) (s7 * p7 + 1)

def check349Leaf (w6 sig6 : ℕ) : Bool :=
  if w6 * 665 ≥ LIMIT then true
  else if sig6 ≥ 2 * w6 then true
  else
    let D6 := 2 * w6 - sig6
    let ok1 := decide ((sig6 - 666) % D6 ≠ 0) || decide ((sig6 - 666) / D6 < 665)
    let p7_2 := (2 * w6) / D6
    let ok2 := decide ((2 * w6) % D6 == 0) || decide (p7_2 < 665) ||
      check349Pow7 w6 sig6 p7_2 20 (p7_2 * p7_2) (p7_2 * p7_2 + p7_2 + 1)
    ok1 && ok2

def loop349E6 (w5 s5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe6, s6 =>
    if w5 * pe6 * 665 ≥ LIMIT then true
    else check349Leaf (w5 * pe6) (s5 * s6) && loop349E6 w5 s5 fuel (pe6 * 359) (s6 * 359 + 1)

def loop349E5 (w4 s4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe5, s5 =>
    if w4 * pe5 * 359 * 665 ≥ LIMIT then true
    else loop349E6 (w4 * pe5) (s4 * s5) 10 359 360 && loop349E5 w4 s4 fuel (pe5 * 353) (s5 * 353 + 1)

def loop349E4 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, s4 =>
    if 315 * pe4 * 353 * 359 * 665 ≥ LIMIT then true
    else loop349E5 (315 * pe4) (624 * s4) 10 353 354 && loop349E4 fuel (pe4 * 349) (s4 * 349 + 1)

lemma ok_349_ne_666 : loop349E4 10 349 350 = true := by decide

lemma check349Pow7_sound {w6 sig6 p7 e7 : ℕ} (hp7 : p7.Prime) (hw6 : 0 < w6)
    (hcop : Nat.Coprime w6 p7) (hsig6 : sigma 1 w6 = sig6)
    (hlim : w6 * p7 ^ e7 < LIMIT) (hab : 2 * (w6 * p7 ^ e7) < sig6 * powSum p7 e7)
    (hprim : ∀ d ∈ (w6 * p7 ^ e7).properDivisors, d.Deficient)
    (hE666 : sig6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) = 666) :
    ∀ fuel e, 2 ≤ e → e ≤ e7 → check349Pow7 w6 sig6 p7 fuel (p7 ^ e) (powSum p7 e) = true → False
  | 0, _, _, _, hchk => by simp [check349Pow7] at hchk
  | fuel + 1, e, he2, hee7, hchk => by
    simp only [check349Pow7] at hchk
    by_cases h1 : w6 * p7 ^ e ≥ LIMIT
    · have := Nat.mul_le_mul_left w6 (Nat.pow_le_pow_right hp7.pos hee7); omega
    · simp only [h1, ↓reduceIte] at hchk
      by_cases h2 : sig6 * powSum p7 e > 2 * w6 * p7 ^ e
      · simp only [h2, ↓reduceIte, decide_eq_true_eq] at hchk
        have he_eq : e = e7 := by
          by_contra hne
          have hlt_e : e < e7 := lt_of_le_of_ne hee7 hne
          set d := w6 * p7 ^ e
          have hd_dvd : d ∣ w6 * p7 ^ e7 := mul_dvd_mul_left w6 (Nat.pow_dvd_pow p7 hee7)
          have hd_lt : d < w6 * p7 ^ e7 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp7.one_lt hlt_e) hw6
          have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
          have hsig_d : sigma 1 d = sig6 * powSum p7 e := by
            dsimp [d]; rw [sigma_mul_coprime (hcop.pow_right e), hsig6, ← powSum_eq_sigma hp7]
          rw [hsig_d] at hd; have : 2 * w6 * p7 ^ e = 2 * d := by dsimp [d]; ring
          omega
        subst he_eq
        have : 2 * w6 * p7 ^ e = 2 * (w6 * p7 ^ e) := by ring
        omega
      · simp only [h2, ↓reduceIte] at hchk
        have hne : e ≠ e7 := by
          rintro rfl
          have : 2 * w6 * p7 ^ e = 2 * (w6 * p7 ^ e) := by ring
          omega
        have hchk' : check349Pow7 w6 sig6 p7 fuel (p7 ^ (e + 1)) (powSum p7 (e + 1)) = true := by
          rw [pow_succ, powSum]; exact hchk
        exact check349Pow7_sound hp7 hw6 hcop hsig6 hlim hab hprim hE666 fuel (e + 1) (by omega) (by omega) hchk'

lemma check349Leaf_sound {w6 sig6 p7 e7 : ℕ} (hp7 : p7.Prime) (hw6 : 0 < w6)
    (he7 : 1 ≤ e7) (hp7_665 : 665 ≤ p7) (hcop : Nat.Coprime w6 p7) (hsig6 : sigma 1 w6 = sig6)
    (hlim : w6 * p7 ^ e7 < LIMIT) (hab : 2 * (w6 * p7 ^ e7) < sig6 * powSum p7 e7)
    (hprim : ∀ d ∈ (w6 * p7 ^ e7).properDivisors, d.Deficient)
    (hE666 : sig6 * powSum p7 e7 - 2 * (w6 * p7 ^ e7) = 666)
    (hchk : check349Leaf w6 sig6 = true) : False := by
  have hdef6 : sig6 < 2 * w6 := by
    have hd_lt : w6 < w6 * p7 ^ e7 := by
      calc w6 = w6 * 1 := (mul_one w6).symm
        _ < w6 * p7 ^ e7 := Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hp7.one_lt (by omega)) hw6
    have hd := deficient_sigma_lt (hprim w6 (Nat.mem_properDivisors.mpr ⟨dvd_mul_right w6 _, hd_lt⟩))
    rwa [hsig6] at hd
  have hlim6 : ¬ (w6 * 665 ≥ LIMIT) := by
    have hle : w6 * 665 ≤ w6 * p7 ^ e7 := Nat.mul_le_mul_left w6 (le_trans hp7_665 (Nat.le_self_pow (by omega) p7))
    omega
  have hnot_def : ¬ (sig6 ≥ 2 * w6) := by omega
  simp only [check349Leaf, hlim6, hnot_def, ↓reduceIte, Bool.and_eq_true] at hchk
  set D6 := 2 * w6 - sig6
  have hD6_pos : 0 < D6 := by omega
  by_cases he7_1 : e7 = 1
  · subst he7_1
    have hps1 : powSum p7 1 = p7 + 1 := by simp [powSum]
    rw [pow_one, hps1] at hab hE666
    have hDp7 : D6 * p7 = sig6 - 666 := by
      have h1 : sig6 * (p7 + 1) = sig6 * p7 + sig6 := by ring
      have hsum : sig6 + D6 = 2 * w6 := by omega
      have h2 : (sig6 + D6) * p7 = 2 * w6 * p7 := congrArg (· * p7) hsum
      have h3 : (sig6 + D6) * p7 = sig6 * p7 + D6 * p7 := by ring
      have h4 : 2 * (w6 * p7) = 2 * w6 * p7 := by ring
      omega
    have hmod0 : (sig6 - 666) % D6 = 0 := by rw [← hDp7, mul_comm]; exact Nat.mul_mod_left p7 D6
    have hdiv : (sig6 - 666) / D6 = p7 := by rw [← hDp7]; exact Nat.mul_div_right p7 hD6_pos
    have hok1 := hchk.1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok1
    change ((sig6 - 666) % D6 ≠ 0 ∨ (sig6 - 666) / D6 < 665) at hok1
    rcases hok1 with hne | hlt
    · exact hne hmod0
    · omega
  · have he7_2 : 2 ≤ e7 := by omega
    have hdef_prev : sig6 * powSum p7 (e7 - 1) < 2 * (w6 * p7 ^ (e7 - 1)) := by
      set d := w6 * p7 ^ (e7 - 1)
      have hd_dvd : d ∣ w6 * p7 ^ e7 := mul_dvd_mul_left w6 (Nat.pow_dvd_pow p7 (Nat.sub_le e7 1))
      have hd_lt : d < w6 * p7 ^ e7 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp7.one_lt (by omega)) hw6
      have hd := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
      have hsig_d : sigma 1 d = sig6 * powSum p7 (e7 - 1) := by
        dsimp [d]; rw [sigma_mul_coprime (hcop.pow_right _), hsig6, ← powSum_eq_sigma hp7]
      rwa [hsig_d] at hd
    obtain ⟨hDq_lt, hDq_gt⟩ := unique_q_bounds hp7 he7_2 hdef6 hab hdef_prev
    change D6 * p7 < 2 * w6 at hDq_lt
    change 2 * w6 < D6 * (p7 + 1) at hDq_gt
    have hmod_ne : (2 * w6) % D6 ≠ 0 := by
      intro hmod0
      have hdiv := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod0)
      set k := (2 * w6) / D6
      have hk1 : p7 < k := Nat.lt_of_mul_lt_mul_left (by linarith only [hDq_lt, hdiv] : D6 * p7 < D6 * k)
      have hk2 : k < p7 + 1 := Nat.lt_of_mul_lt_mul_left (by linarith only [hDq_gt, hdiv] : D6 * k < D6 * (p7 + 1))
      omega
    have hp7_eq : (2 * w6) / D6 = p7 := by
      have hdm := Nat.div_add_mod (2 * w6) D6
      have hml := Nat.mod_lt (2 * w6) hD6_pos
      set k := (2 * w6) / D6
      have hk1 : p7 ≤ k := by
        by_contra hlt; push Not at hlt
        have hle1 : D6 * (k + 1) ≤ D6 * p7 := Nat.mul_le_mul_left D6 hlt
        have hexp : D6 * (k + 1) = D6 * k + D6 := by ring
        omega
      have hk2 : k ≤ p7 := by
        by_contra hgt; push Not at hgt
        have : D6 * (p7 + 1) ≤ D6 * k := Nat.mul_le_mul_left D6 hgt
        omega
      omega
    have hok2 := hchk.2
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok2
    change (((2 * w6) % D6 = 0 ∨ (2 * w6) / D6 < 665) ∨ _) at hok2
    rcases hok2 with (h1 | h2) | hpow
    · exact hmod_ne h1
    · omega
    · have hp7_eq' : 2 * w6 / (2 * w6 - sig6) = p7 := hp7_eq
      rw [hp7_eq'] at hpow
      have hp2_eq : p7 * p7 = p7 ^ 2 := by ring
      have hps2_eq : p7 ^ 2 + p7 + 1 = powSum p7 2 := by simp [powSum]; ring
      rw [hp2_eq, hps2_eq] at hpow
      exact check349Pow7_sound hp7 hw6 hcop hsig6 hlim hab hprim hE666 20 2 le_rfl he7_2 hpow

lemma loop349_sound {e4 e5 e6 p7 e7 : ℕ} (hp7 : p7.Prime)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (hp7_665 : 665 ≤ p7)
    (hlim : 315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7 < LIMIT)
    (hab : 2 * (315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7) <
      624 * powSum 349 e4 * powSum 353 e5 * powSum 359 e6 * powSum p7 e7)
    (hprim : ∀ d ∈ (315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7).properDivisors, d.Deficient)
    (hE666 : 624 * powSum 349 e4 * powSum 353 e5 * powSum 359 e6 * powSum p7 e7 -
      2 * (315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7) = 666) : False := by
  have h349 : Nat.Prime 349 := by norm_num
  have h353 : Nat.Prime 353 := by norm_num
  have h359 : Nat.Prime 359 := by norm_num
  have hcop4 : Nat.Coprime 315 (349 ^ e4) := (coprime_315_of_gt7 h349 (by omega)).pow_right e4
  have hcop5 : Nat.Coprime (315 * 349 ^ e4) (353 ^ e5) :=
    ((coprime_315_of_gt7 h353 (by omega)).pow_right e5).mul_left (coprime_pow_of_lt h349 h353 (by omega))
  have hcop6 : Nat.Coprime (315 * 349 ^ e4 * 353 ^ e5) (359 ^ e6) :=
    (((coprime_315_of_gt7 h359 (by omega)).pow_right e6).mul_left (coprime_pow_of_lt h349 h359 (by omega))).mul_left
      (coprime_pow_of_lt h353 h359 (by omega))
  have hcop7 : Nat.Coprime (315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6) p7 :=
    (((coprime_315_of_gt7 hp7 (by omega)).mul_left (coprime_pow_prime_of_lt h349 hp7 (by omega))).mul_left
      (coprime_pow_prime_of_lt h353 hp7 (by omega))).mul_left (coprime_pow_prime_of_lt h359 hp7 (by omega))
  have hsig6 : sigma 1 (315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6) = 624 * powSum 349 e4 * powSum 353 e5 * powSum 359 e6 := by
    rw [sigma_mul_coprime hcop6, sigma_mul_coprime hcop5, sigma_mul_coprime hcop4, sigma_315,
      ← powSum_eq_sigma h349, ← powSum_eq_sigma h353, ← powSum_eq_sigma h359]
  have hw6_pos : 0 < 315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos h349.pos e4)) (pow_pos h353.pos e5)) (pow_pos h359.pos e6)
  have hstep6 : ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e6 →
      loop349E6 (315 * 349 ^ e4 * 353 ^ e5) (624 * powSum 349 e4 * powSum 353 e5) fuel (359 ^ e) (powSum 359 e) = true → False := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; simp [loop349E6] at h
    | succ f ih =>
      intro e he1 hee6 hchk
      simp only [loop349E6] at hchk
      by_cases h1 : 315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e * 665 ≥ LIMIT
      · have hle := Nat.mul_le_mul
          (Nat.mul_le_mul_left (315 * 349 ^ e4 * 353 ^ e5) (Nat.pow_le_pow_right h359.pos hee6))
          (le_trans hp7_665 (Nat.le_self_pow (n := e7) (by omega) p7))
        omega
      · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases heq : e = e6
        · subst heq
          exact check349Leaf_sound hp7 hw6_pos he7 hp7_665 hcop7 hsig6 hlim hab hprim hE666 hchk.1
        · exact ih (e + 1) (by omega) (by omega) (by rw [pow_succ, powSum]; exact hchk.2)
  have hstep5 : ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e5 →
      loop349E5 (315 * 349 ^ e4) (624 * powSum 349 e4) fuel (353 ^ e) (powSum 353 e) = true → False := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; simp [loop349E5] at h
    | succ f ih =>
      intro e he1 hee5 hchk
      simp only [loop349E5] at hchk
      by_cases h1 : 315 * 349 ^ e4 * 353 ^ e * 359 * 665 ≥ LIMIT
      · have hle := Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left (315 * 349 ^ e4) (Nat.pow_le_pow_right h353.pos hee5))
          (Nat.le_self_pow (n := e6) (by omega) 359)) (le_trans hp7_665 (Nat.le_self_pow (n := e7) (by omega) p7))
        omega
      · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases heq : e = e5
        · subst heq
          exact hstep6 10 1 le_rfl he6 (by simpa only [pow_one, powSum, one_mul] using hchk.1)
        · exact ih (e + 1) (by omega) (by omega) (by rw [pow_succ, powSum]; exact hchk.2)
  have hstep4 : ∀ (fuel e : ℕ), 1 ≤ e → e ≤ e4 →
      loop349E4 fuel (349 ^ e) (powSum 349 e) = true → False := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; simp [loop349E4] at h
    | succ f ih =>
      intro e he1 hee4 hchk
      simp only [loop349E4] at hchk
      by_cases h1 : 315 * 349 ^ e * 353 * 359 * 665 ≥ LIMIT
      · have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right h349.pos hee4))
          (Nat.le_self_pow (n := e5) (by omega) 353)) (Nat.le_self_pow (n := e6) (by omega) 359))
          (le_trans hp7_665 (Nat.le_self_pow (n := e7) (by omega) p7))
        omega
      · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases heq : e = e4
        · subst heq
          exact hstep5 10 1 le_rfl he5 (by simpa only [pow_one, powSum, one_mul] using hchk.1)
        · exact ih (e + 1) (by omega) (by omega) (by rw [pow_succ, powSum]; exact hchk.2)
  exact hstep4 10 1 le_rfl he4 (by simpa only [pow_one, powSum, one_mul] using ok_349_ne_666)

/- ## Section 4: Small-`E` (`E < 4100`) coverage for `311 <= p4 <= 401` -/

lemma small_E_shift_subset {n p4 p5 p6 E c4 c5 c6 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_lo : 311 ≤ p4) (hp45 : p4 < p5) (hp56 : p5 < p6)
    (hdvd_315 : 315 * p4 * p5 * p6 ∣ n) (hlt_n : 315 * p4 * p5 * p6 < n)
    (hc4 : c4 ≤ 40 ∧ c4 ≠ 2 ∧ c4 ≠ 38)
    (hc5 : c5 = 0 ∨ c5 = 1 ∨ c5 = 3 ∨ c5 = 4 ∨ c5 = 5 ∨ c5 = 6)
    (hc6 : c6 = 0 ∨ c6 = 1 ∨ c6 = 3)
    (hle : c4 * p4 + c5 * p5 + c6 * p6 ≤ E)
    (hS0 : S0 (E - (c4 * p4 + c5 * p5 + c6 * p6))) :
    ∃ T ⊆ n.properDivisors, T.sum id = E := by
  set S6 : Finset ℕ := {1, 3}
  have hS6_sub : S6 ⊆ PD315 := by decide
  have hS6_cov : ∀ c, (c = 0 ∨ c = 1 ∨ c = 3) → ∃ T ⊆ S6, T.sum id = c := by
    intro c hc; rcases hc with rfl | rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, rfl⟩
    · exact ⟨{1}, by decide, by decide⟩
    · exact ⟨{3}, by decide, by decide⟩
  obtain ⟨T0, hT0, hs0⟩ := d315_covers hS0
  obtain ⟨T4, hT4, hs4⟩ := a6_covers hc4
  obtain ⟨T5, hT5, hs5⟩ := b3_covers hc5
  obtain ⟨T6, hT6, hs6⟩ := hS6_cov c6 hc6
  have hdisj1 : Disjoint D315 (A6.image (· * p4)) :=
    disjoint_image_mul_of_not_dvd (fun x hx => d315_not_dvd_gt7 hx hp4 (by omega))
  have hdisj2 : Disjoint (D315 ∪ A6.image (· * p4)) (B3.image (· * p5)) := by
    apply disjoint_image_mul_of_not_dvd
    intro x hx hp5x
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact d315_not_dvd_gt7 h1 hp5 (by omega) hp5x
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
      rcases hp5.dvd_mul.mp hp5x with h5y | h54
      · exact d315_not_dvd_gt7 (pd315_sub_d315 (a6_sub_pd315 hy)) hp5 (by omega) h5y
      · have := (Nat.prime_dvd_prime_iff_eq hp5 hp4).mp h54; omega
  have hdisj3 : Disjoint (D315 ∪ A6.image (· * p4) ∪ B3.image (· * p5)) (S6.image (· * p6)) := by
    apply disjoint_image_mul_of_not_dvd
    intro x hx hp6x
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact d315_not_dvd_gt7 h1 hp6 (by omega) hp6x
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
        rcases hp6.dvd_mul.mp hp6x with h6y | h64
        · exact d315_not_dvd_gt7 (pd315_sub_d315 (a6_sub_pd315 hy)) hp6 (by omega) h6y
        · have := (Nat.prime_dvd_prime_iff_eq hp6 hp4).mp h64; omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h3
      rcases hp6.dvd_mul.mp hp6x with h6y | h65
      · exact d315_not_dvd_gt7 (pd315_sub_d315 (b3_sub_pd315 hy)) hp6 (by omega) h6y
      · have := (Nat.prime_dvd_prime_iff_eq hp6 hp5).mp h65; omega
  obtain ⟨T1, hT1, hs1⟩ := cov3_of_decomp hp4.pos hdisj1 ⟨T0, hT0, hs0⟩ ⟨T4, hT4, hs4⟩
  obtain ⟨T2, hT2, hs2⟩ := cov3_of_decomp hp5.pos hdisj2 ⟨T1, hT1, hs1⟩ ⟨T5, hT5, hs5⟩
  obtain ⟨T3, hT3, hs3⟩ := cov3_of_decomp hp6.pos hdisj3 ⟨T2, hT2, hs2⟩ ⟨T6, hT6, hs6⟩
  refine ⟨T3, ?_, by rw [hs3]; omega⟩
  intro x hx
  have hx' := hT3 hx
  have h315_sub : ∀ d ∈ D315, d ∣ 315 * p4 * p5 * p6 ∧ d ≤ 315 * p4 * p5 * p6 := fun d hd => by
    obtain ⟨h1, h2⟩ := d315_dvd hd
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 p4) p5) p6, ?_⟩
    exact le_trans h2 (le_trans (Nat.le_mul_of_pos_right _ hp4.pos)
      (le_trans (Nat.le_mul_of_pos_right _ hp5.pos) (Nat.le_mul_of_pos_right _ hp6.pos)))
  have h1 : x ∣ 315 * p4 * p5 * p6 ∧ x ≤ 315 * p4 * p5 * p6 := by
    rcases Finset.mem_union.mp hx' with h123 | h6
    · rcases Finset.mem_union.mp h123 with h12 | h5
      · rcases Finset.mem_union.mp h12 with h0 | h4
        · exact h315_sub x h0
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h4
          obtain ⟨hy1, hy2⟩ := pd315_dvd (a6_sub_pd315 hy)
          refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_right hy1 p4) p5) p6, ?_⟩
          exact le_trans (Nat.mul_le_mul_right p4 (le_of_lt hy2))
            (le_trans (Nat.le_mul_of_pos_right _ hp5.pos) (Nat.le_mul_of_pos_right _ hp6.pos))
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h5
        obtain ⟨hy1, hy2⟩ := pd315_dvd (b3_sub_pd315 hy)
        refine ⟨dvd_trans (mul_dvd_mul_right hy1 p5) ⟨p4 * p6, by ring⟩, ?_⟩
        have ha : y * p5 ≤ 315 * p5 := Nat.mul_le_mul_right p5 (le_of_lt hy2)
        have hb : 315 * p5 ≤ 315 * p5 * (p4 * p6) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp4.pos hp6.pos)
        have hc : 315 * p5 * (p4 * p6) = 315 * p4 * p5 * p6 := by ring
        omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h6
      obtain ⟨hy1, hy2⟩ := pd315_dvd (hS6_sub hy)
      refine ⟨dvd_trans (mul_dvd_mul_right hy1 p6) ⟨p4 * p5, by ring⟩, ?_⟩
      have ha : y * p6 ≤ 315 * p6 := Nat.mul_le_mul_right p6 (le_of_lt hy2)
      have hb : 315 * p6 ≤ 315 * p6 * (p4 * p5) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp4.pos hp5.pos)
      have hc : 315 * p6 * (p4 * p5) = 315 * p4 * p5 * p6 := by ring
      omega
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1.1 hdvd_315, lt_of_le_of_lt h1.2 hlt_n⟩

lemma small_E_p7_shift {n p7 E : ℕ} (hp7 : p7.Prime) (hp7_gt7 : 7 < p7)
    (h315n : 315 ∣ n) (hp7n : p7 ∣ n) (h315_lt : 315 < n) (hp7_lt : p7 < n)
    (hle : p7 ≤ E) (hS0 : S0 (E - p7)) :
    ∃ T ⊆ n.properDivisors, T.sum id = E := by
  obtain ⟨T0, hT0, hs0⟩ := d315_covers hS0
  have hp7_not : p7 ∉ T0 := fun hmem =>
    d315_not_dvd_gt7 (hT0 hmem) hp7 hp7_gt7 dvd_rfl
  refine ⟨insert p7 T0, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx0
    · exact Nat.mem_properDivisors.mpr ⟨hp7n, hp7_lt⟩
    · obtain ⟨h1, h2⟩ := d315_dvd (hT0 hx0)
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1 h315n, lt_of_le_of_lt h2 h315_lt⟩
  · rw [Finset.sum_insert hp7_not, hs0]; simp only [id_eq]; omega

lemma small_E_622_718 {n p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4_lo : 311 ≤ p4) (hp4_hi : p4 ≤ 401) (hp45 : p4 < p5) (hp5_hi : p5 ≤ 481)
    (hp56 : p5 < p6) (hp6_hi : p6 ≤ 633) (hp67 : p6 < p7)
    (hn_eq : n = 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hsize : n < LIMIT) (hab_n : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_mod : (sigma 1 n - 2 * n) % 12 = 6)
    (hE_621 : ¬ (sigma 1 n - 2 * n ≤ 621))
    (hE_718 : sigma 1 n - 2 * n ≤ 718)
    (hdvd_315 : 315 * p4 * p5 * p6 ∣ n) (hlt_n : 315 * p4 * p5 * p6 < n)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1) (hp7_odd : p7 % 2 = 1) :
    n.Pseudoperfect := by
  set E := sigma 1 n - 2 * n
  have htry : ∀ c4 c5 c6, (c4 ≤ 40 ∧ c4 ≠ 2 ∧ c4 ≠ 38) →
      (c5 = 0 ∨ c5 = 1 ∨ c5 = 3 ∨ c5 = 4 ∨ c5 = 5 ∨ c5 = 6) →
      (c6 = 0 ∨ c6 = 1 ∨ c6 = 3) →
      (c4 * p4 + c5 * p5 + c6 * p6 ≤ E ∧ S0 (E - (c4 * p4 + c5 * p5 + c6 * p6))) → n.Pseudoperfect := by
    intro c4 c5 c6 hc4 hc5 hc6 h
    obtain ⟨T, hT, hTs⟩ := small_E_shift_subset hp4 hp5 hp6 hp4_lo hp45 hp56 hdvd_315 hlt_n hc4 hc5 hc6 h.1 h.2
    exact pseudoperfect_of_excess_subset hab_n hT hTs
  -- E in {630, 642, 654, 666, 678, 690, 702, 714}
  by_cases h1 : p4 ≤ E ∧ S0 (E - p4)
  · exact htry 1 0 0 (by omega) (Or.inl rfl) (Or.inl rfl) (by simpa using h1)
  · by_cases h2 : p5 ≤ E ∧ S0 (E - p5)
    · exact htry 0 1 0 (by omega) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by simpa using h2)
    · by_cases h3 : p6 ≤ E ∧ S0 (E - p6)
      · exact htry 0 0 1 (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by simpa using h3)
      · by_cases h12 : p4 + p5 ≤ E ∧ S0 (E - (p4 + p5))
        · exact htry 1 1 0 (by omega) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by simpa using h12)
        · have hE_cases : E = 630 ∨ E = 642 ∨ E = 654 ∨ E = 666 ∨ E = 678 ∨ E = 690 ∨ E = 702 ∨ E = 714 := by omega
          have hbad_p : ∀ p : ℕ, p % 2 = 1 → 311 ≤ p → p ≤ E →
              ¬ (p ≤ E ∧ S0 (E - p)) → E - p = 307 ∨ E - p = 311 ∨ E - p = 313 ∨ E - p = 317 := by
            intro p hp_odd hp_lo hle hnp
            have hns : ¬ S0 (E - p) := fun hs => hnp ⟨hle, hs⟩
            unfold S0 at hns; omega
          have hbad4 := hbad_p p4 hp4_odd hp4_lo (by omega) h1
          have hbad5 := hbad_p p5 hp5_odd (by omega) (by omega) h2
          have h315n : 315 ∣ n := dvd_trans ⟨p4 * p5 * p6, by ring⟩ hdvd_315
          have hp7n : p7 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self p7 (by omega)) _
          have hp7_lt : p7 < n := by
            have hle7 : p7 ≤ p7 ^ e7 := Nat.le_self_pow (by omega) p7
            have hw6_ge : 315 ≤ 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
              le_trans (Nat.le_mul_of_pos_right 315 (pow_pos hp4.pos e4))
                (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp5.pos e5))
                  (Nat.le_mul_of_pos_right _ (pow_pos hp6.pos e6)))
            have h1 : 1 * p7 < (315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) * p7 ^ e7 :=
              Nat.mul_lt_mul_of_lt_of_le' (by omega) hle7 hp7.pos
            rw [one_mul] at h1; rw [hn_eq]; exact h1
          have h315_lt : 315 < n := by
            have h1 : 315 < 315 * p4 * p5 * p6 := by
              have ha : 315 < 315 * p4 := by omega
              exact lt_of_lt_of_le ha (le_trans (Nat.le_mul_of_pos_right _ hp5.pos) (Nat.le_mul_of_pos_right _ hp6.pos))
            exact lt_trans h1 hlt_n
          rcases hE_cases with hE | hE | hE | hE | hE | hE | hE | hE
          · -- E = 630: p4, p5 in {313, 317} => p4 + p5 = 630!
            have h4_ok : p4 = 313 ∨ p4 = 317 := by
              rcases hbad4 with h | h | h | h
              · exact absurd ((by omega : p4 = 323) ▸ hp4) (by norm_num)
              · exact absurd ((by omega : p4 = 319) ▸ hp4) (by norm_num)
              · right; omega
              · left; omega
            have h5_ok : p5 = 313 ∨ p5 = 317 := by
              rcases hbad5 with h | h | h | h
              · exact absurd ((by omega : p5 = 323) ▸ hp5) (by norm_num)
              · exact absurd ((by omega : p5 = 319) ▸ hp5) (by norm_num)
              · right; omega
              · left; omega
            have : p4 = 313 ∧ p5 = 317 := by omega
            exfalso; apply h12; refine ⟨by omega, by unfold S0; omega⟩
          · -- E = 642: only 331 is prime in {325, 329, 331, 335}
            have h4_ok : p4 = 331 := by
              rcases hbad4 with h | h | h | h
              · exact absurd ((by omega : p4 = 335) ▸ hp4) (by norm_num)
              · omega
              · exact absurd ((by omega : p4 = 329) ▸ hp4) (by norm_num)
              · exact absurd ((by omega : p4 = 325) ▸ hp4) (by norm_num)
            have h5_ok : p5 = 331 := by
              rcases hbad5 with h | h | h | h
              · exact absurd ((by omega : p5 = 335) ▸ hp5) (by norm_num)
              · omega
              · exact absurd ((by omega : p5 = 329) ▸ hp5) (by norm_num)
              · exact absurd ((by omega : p5 = 325) ▸ hp5) (by norm_num)
            omega
          · -- E = 654: only 337, 347 prime in {337, 341, 343, 347}, and p6 <= 633 < 654
            have hbad6 := hbad_p p6 hp6_odd (by omega) (by omega) h3
            have h_only : ∀ p : ℕ, p.Prime → (E - p = 307 ∨ E - p = 311 ∨ E - p = 313 ∨ E - p = 317) → p = 337 ∨ p = 347 := by
              intro p hp hb; rcases hb with h | h | h | h
              · right; omega
              · exact absurd ((by omega : p = 343) ▸ hp) (by norm_num)
              · exact absurd ((by omega : p = 341) ▸ hp) (by norm_num)
              · left; omega
            have := h_only p4 hp4 hbad4; have := h_only p5 hp5 hbad5; have := h_only p6 hp6 hbad6; omega
          · -- E = 666: (p4, p5, p6) = (349, 353, 359)
            have hbad6 := hbad_p p6 hp6_odd (by omega) (by omega) h3
            have h_only : ∀ p : ℕ, p.Prime → (E - p = 307 ∨ E - p = 311 ∨ E - p = 313 ∨ E - p = 317) → p = 349 ∨ p = 353 ∨ p = 359 := by
              intro p hp hb; rcases hb with h | h | h | h
              · right; right; omega
              · exact absurd ((by omega : p = 355) ▸ hp) (by norm_num)
              · right; left; omega
              · left; omega
            have h4' := h_only p4 hp4 hbad4; have h5' := h_only p5 hp5 hbad5; have h6' := h_only p6 hp6 hbad6
            have h349 : p4 = 349 := by omega
            have h353 : p5 = 353 := by omega
            have h359 : p6 = 359 := by omega
            by_cases hp7_le : p7 ≤ 663
            · obtain ⟨T, hT, hTs⟩ := small_E_p7_shift (E := E) hp7 (by omega) h315n hp7n h315_lt hp7_lt (by omega) (by unfold S0; omega)
              exact pseudoperfect_of_excess_subset hab_n hT hTs
            · exfalso
              subst h349; subst h353; subst h359
              have hcop4 : Nat.Coprime 315 (349 ^ e4) := (coprime_315_of_gt7 hp4 (by omega)).pow_right e4
              have hcop5 : Nat.Coprime (315 * 349 ^ e4) (353 ^ e5) :=
                ((coprime_315_of_gt7 hp5 (by omega)).pow_right e5).mul_left (coprime_pow_of_lt hp4 hp5 (by omega))
              have hcop6 : Nat.Coprime (315 * 349 ^ e4 * 353 ^ e5) (359 ^ e6) :=
                (((coprime_315_of_gt7 hp6 (by omega)).pow_right e6).mul_left (coprime_pow_of_lt hp4 hp6 (by omega))).mul_left
                  (coprime_pow_of_lt hp5 hp6 (by omega))
              have hcop7 : Nat.Coprime (315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6) (p7 ^ e7) :=
                ((((coprime_315_of_gt7 hp7 (by omega)).pow_right e7).mul_left (coprime_pow_of_lt hp4 hp7 (by omega))).mul_left
                  (coprime_pow_of_lt hp5 hp7 (by omega))).mul_left (coprime_pow_of_lt hp6 hp7 (by omega))
              have hsig_n : sigma 1 n = 624 * powSum 349 e4 * powSum 353 e5 * powSum 359 e6 * powSum p7 e7 := by
                rw [hn_eq, sigma_mul_coprime hcop7, sigma_mul_coprime hcop6, sigma_mul_coprime hcop5,
                  sigma_mul_coprime hcop4, sigma_315, ← powSum_eq_sigma hp4, ← powSum_eq_sigma hp5,
                  ← powSum_eq_sigma hp6, ← powSum_eq_sigma hp7]
              have hab_raw : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab_n
              rw [hsig_n, hn_eq] at hab_raw
              have hE666 : 624 * powSum 349 e4 * powSum 353 e5 * powSum 359 e6 * powSum p7 e7 -
                  2 * (315 * 349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7) = 666 := by
                dsimp [E] at hE; rw [hsig_n, hn_eq] at hE; exact hE
              exact loop349_sound hp7 he4 he5 he6 he7 (by omega) (by rwa [← hn_eq]) hab_raw (by rwa [← hn_eq]) hE666
          · -- E = 678: only 367 prime in {361, 365, 367, 371}
            have h_only : ∀ p : ℕ, p.Prime → (E - p = 307 ∨ E - p = 311 ∨ E - p = 313 ∨ E - p = 317) → p = 367 := by
              intro p hp hb; rcases hb with h | h | h | h
              · exact absurd ((by omega : p = 371) ▸ hp) (by norm_num)
              · omega
              · exact absurd ((by omega : p = 365) ▸ hp) (by norm_num)
              · exact absurd ((by omega : p = 361) ▸ hp) (by norm_num)
            have := h_only p4 hp4 hbad4; have := h_only p5 hp5 hbad5; omega
          · -- E = 690: (p4, p5, p6) = (373, 379, 383)
            have hbad6 := hbad_p p6 hp6_odd (by omega) (by omega) h3
            have h_only : ∀ p : ℕ, p.Prime → (E - p = 307 ∨ E - p = 311 ∨ E - p = 313 ∨ E - p = 317) → p = 373 ∨ p = 379 ∨ p = 383 := by
              intro p hp hb; rcases hb with h | h | h | h
              · right; right; omega
              · right; left; omega
              · exact absurd ((by omega : p = 377) ▸ hp) (by norm_num)
              · left; omega
            have h4' := h_only p4 hp4 hbad4; have h5' := h_only p5 hp5 hbad5; have h6' := h_only p6 hp6 hbad6
            have h373 : p4 = 373 := by omega
            have h379 : p5 = 379 := by omega
            have h383 : p6 = 383 := by omega
            by_cases hp7_le : p7 ≤ 687
            · obtain ⟨T, hT, hTs⟩ := small_E_p7_shift (E := E) hp7 (by omega) h315n hp7n h315_lt hp7_lt (by omega) (by unfold S0; omega)
              exact pseudoperfect_of_excess_subset hab_n hT hTs
            · exfalso
              subst h373; subst h379; subst h383
              have hcop4 : Nat.Coprime 315 (373 ^ e4) := (coprime_315_of_gt7 hp4 (by omega)).pow_right e4
              have hcop5 : Nat.Coprime (315 * 373 ^ e4) (379 ^ e5) :=
                ((coprime_315_of_gt7 hp5 (by omega)).pow_right e5).mul_left (coprime_pow_of_lt hp4 hp5 (by omega))
              have hcop6 : Nat.Coprime (315 * 373 ^ e4 * 379 ^ e5) (383 ^ e6) :=
                (((coprime_315_of_gt7 hp6 (by omega)).pow_right e6).mul_left (coprime_pow_of_lt hp4 hp6 (by omega))).mul_left
                  (coprime_pow_of_lt hp5 hp6 (by omega))
              have hcop7 : Nat.Coprime (315 * 373 ^ e4 * 379 ^ e5 * 383 ^ e6) (p7 ^ e7) :=
                ((((coprime_315_of_gt7 hp7 (by omega)).pow_right e7).mul_left (coprime_pow_of_lt hp4 hp7 (by omega))).mul_left
                  (coprime_pow_of_lt hp5 hp7 (by omega))).mul_left (coprime_pow_of_lt hp6 hp7 (by omega))
              have hsig_n : sigma 1 n = 624 * powSum 373 e4 * powSum 379 e5 * powSum 383 e6 * powSum p7 e7 := by
                rw [hn_eq, sigma_mul_coprime hcop7, sigma_mul_coprime hcop6, sigma_mul_coprime hcop5,
                  sigma_mul_coprime hcop4, sigma_315, ← powSum_eq_sigma hp4, ← powSum_eq_sigma hp5,
                  ← powSum_eq_sigma hp6, ← powSum_eq_sigma hp7]
              have hab_raw : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab_n
              rw [hsig_n, hn_eq] at hab_raw
              have hlt := ab_tail4 hp4.one_lt hp5.one_lt hp6.one_lt hp7.one_lt
                (by omega : 1 < 373) (by omega : 1 < 379) (by omega : 1 < 383) (by omega : 1 < 689)
                le_rfl le_rfl le_rfl (by omega) hab_raw
              have hbad : ¬ (2 * 315 * (373 - 1) * (379 - 1) * (383 - 1) * (689 - 1) < 624 * 373 * 379 * 383 * 689) := by decide
              exact hbad hlt
          · -- E = 702: only 389 prime in {385, 389, 391, 395}
            have h_only : ∀ p : ℕ, p.Prime → (E - p = 307 ∨ E - p = 311 ∨ E - p = 313 ∨ E - p = 317) → p = 389 := by
              intro p hp hb; rcases hb with h | h | h | h
              · exact absurd ((by omega : p = 395) ▸ hp) (by norm_num)
              · exact absurd ((by omega : p = 391) ▸ hp) (by norm_num)
              · omega
              · exact absurd ((by omega : p = 385) ▸ hp) (by norm_num)
            have := h_only p4 hp4 hbad4; have := h_only p5 hp5 hbad5; omega
          · -- E = 714: only 397, 401 prime in {397, 401, 403, 407}
            have hbad6 := hbad_p p6 hp6_odd (by omega) (by omega) h3
            have h_only : ∀ p : ℕ, p.Prime → (E - p = 307 ∨ E - p = 311 ∨ E - p = 313 ∨ E - p = 317) → p = 397 ∨ p = 401 := by
              intro p hp hb; rcases hb with h | h | h | h
              · exact absurd ((by omega : p = 407) ▸ hp) (by norm_num)
              · exact absurd ((by omega : p = 403) ▸ hp) (by norm_num)
              · right; omega
              · left; omega
            have := h_only p4 hp4 hbad4; have := h_only p5 hp5 hbad5; have := h_only p6 hp6 hbad6; omega

lemma small_E_c1 {n p4 p5 p6 E : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_lo : 311 ≤ p4) (hp4_hi : p4 ≤ 401) (hp45 : p4 < p5) (hp5_hi : p5 ≤ 481)
    (hp56 : p5 < p6) (hp6_hi : p6 ≤ 633)
    (hab_n : n.Abundant)
    (hE_def : E = sigma 1 n - 2 * n)
    (hE_mod : E % 12 = 6) (hE_gt : 718 < E) (hE_c1 : E ≤ 3 * p4 + 2)
    (hdvd_315 : 315 * p4 * p5 * p6 ∣ n) (hlt_n : 315 * p4 * p5 * p6 < n)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hp4_m3 : p4 % 3 ≠ 0) (hp5_m3 : p5 % 3 ≠ 0) (hp6_m3 : p6 % 3 ≠ 0) :
    n.Pseudoperfect := by
  have htry : ∀ c4 c5 c6, (c4 ≤ 40 ∧ c4 ≠ 2 ∧ c4 ≠ 38) →
      (c5 = 0 ∨ c5 = 1 ∨ c5 = 3 ∨ c5 = 4 ∨ c5 = 5 ∨ c5 = 6) →
      (c6 = 0 ∨ c6 = 1 ∨ c6 = 3) →
      (c4 * p4 + c5 * p5 + c6 * p6 ≤ E ∧ S0 (E - (c4 * p4 + c5 * p5 + c6 * p6))) → n.Pseudoperfect := by
    intro c4 c5 c6 hc4 hc5 hc6 h
    obtain ⟨T, hT, hTs⟩ := small_E_shift_subset hp4 hp5 hp6 hp4_lo hp45 hp56 hdvd_315 hlt_n hc4 hc5 hc6 h.1 h.2
    rw [hE_def] at hTs
    exact pseudoperfect_of_excess_subset hab_n hT hTs
  have hns_even : ∀ x : ℕ, x % 2 = 0 → ¬ S0 x → x ≤ 621 → x = 2 ∨ x = 310 ∨ x = 312 ∨ x = 314 := by
    intro x hmod hx hhi; unfold S0 at hx; omega
  have hns_odd : ∀ x : ℕ, x % 2 = 1 → ¬ S0 x → x ≤ 624 → x = 307 ∨ x = 311 ∨ x = 313 ∨ x = 317 := by
    intro x hmod hx hhi; unfold S0 at hx; omega
  by_cases hE_p4 : E ≤ p4 + 624
  · exact htry 1 0 0 (by omega) (by simp) (by simp) ⟨by omega, by unfold S0; omega⟩
  · by_cases h1 : 1 * p4 + 1 * p5 + 0 * p6 ≤ E ∧ S0 (E - (1 * p4 + 1 * p5 + 0 * p6))
    · exact htry 1 1 0 (by omega) (by simp) (by simp) h1
    have hns1 : ¬ S0 (E - (p4 + p5)) := fun hs => h1 ⟨by omega, by simpa using hs⟩
    have hr110 : E - (p4 + p5) = 310 ∨ E - (p4 + p5) = 312 ∨ E - (p4 + p5) = 314 := by
      have := hns_even (E - (p4 + p5)) (by omega) hns1 (by omega); omega
    by_cases h2 : 1 * p4 + 0 * p5 + 1 * p6 ≤ E ∧ S0 (E - (1 * p4 + 0 * p5 + 1 * p6))
    · exact htry 1 0 1 (by omega) (by simp) (by simp) h2
    by_cases h3 : 0 * p4 + 1 * p5 + 1 * p6 ≤ E ∧ S0 (E - (0 * p4 + 1 * p5 + 1 * p6))
    · exact htry 0 1 1 (by omega) (by simp) (by simp) h3
    by_cases h4 : 0 * p4 + 0 * p5 + 1 * p6 ≤ E ∧ S0 (E - (0 * p4 + 0 * p5 + 1 * p6))
    · exact htry 0 0 1 (by omega) (by simp) (by simp) h4
    have hns4 : ¬ S0 (E - p6) := fun hs => h4 ⟨by omega, by simpa using hs⟩
    exfalso
    by_cases h46 : p4 + p6 ≤ E
    · have h2s : E - (p4 + p6) = 2 ∨ E - (p4 + p6) = 310 ∨ E - (p4 + p6) = 312 := by
        have h2a := hns_even (E - (p4 + p6)) (by omega) (fun hs => h2 ⟨by omega, by simpa using hs⟩) (by omega)
        rcases hr110 with hr | hr | hr <;> rcases h2a with ha | ha | ha | ha <;> omega
      by_cases h56 : p5 + p6 ≤ E
      · have h3s : E - (p5 + p6) = 2 ∨ E - (p5 + p6) = 310 ∨ E - (p5 + p6) = 312 := by
          have h3a := hns_even (E - (p5 + p6)) (by omega) (fun hs => h3 ⟨by omega, by simpa using hs⟩) (by omega)
          rcases hr110 with hr | hr | hr <;> rcases h3a with hb | hb | hb | hb <;> omega
        rcases hr110 with hr | hr | hr <;> rcases h2s with ha | ha | ha <;> rcases h3s with hb | hb | hb <;> omega
      · have h2_eq : E - (p4 + p6) = 2 := by rcases h2s with ha | ha | ha <;> omega
        have h4s : E - p6 = 307 ∨ E - p6 = 311 ∨ E - p6 = 313 ∨ E - p6 = 317 :=
          hns_odd (E - p6) (by omega) hns4 (by omega)
        rcases h4s with hc | hc | hc | hc <;> omega
    · have h4s : E - p6 = 307 ∨ E - p6 = 311 ∨ E - p6 = 313 ∨ E - p6 = 317 :=
        hns_odd (E - p6) (by omega) hns4 (by omega)
      rcases hr110 with hr | hr | hr <;> rcases h4s with hc | hc | hc | hc
      all_goals try omega
      all_goals
        have hp4_315 : p4 = 315 := by omega
        omega

lemma small_E_k_ge_3 {n p4 p5 p6 E : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_lo : 311 ≤ p4) (hp4_hi : p4 ≤ 401) (hp45 : p4 < p5) (hp5_hi : p5 ≤ 481)
    (hp56 : p5 < p6) (hp6_hi : p6 ≤ 633)
    (hab_n : n.Abundant)
    (hE_def : E = sigma 1 n - 2 * n)
    (hE_mod : E % 12 = 6) (hE_lo : 3 * p4 + 3 ≤ E) (hE_lt : E < 4100)
    (hdvd_315 : 315 * p4 * p5 * p6 ∣ n) (hlt_n : 315 * p4 * p5 * p6 < n)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (_hp4_m3 : p4 % 3 ≠ 0) (_hp5_m3 : p5 % 3 ≠ 0) (_hp6_m3 : p6 % 3 ≠ 0) :
    n.Pseudoperfect := by
  have htry : ∀ c4 c5 c6, (c4 ≤ 40 ∧ c4 ≠ 2 ∧ c4 ≠ 38) →
      (c5 = 0 ∨ c5 = 1 ∨ c5 = 3 ∨ c5 = 4 ∨ c5 = 5 ∨ c5 = 6) →
      (c6 = 0 ∨ c6 = 1 ∨ c6 = 3) →
      (c4 * p4 + c5 * p5 + c6 * p6 ≤ E ∧ S0 (E - (c4 * p4 + c5 * p5 + c6 * p6))) → n.Pseudoperfect := by
    intro c4 c5 c6 hc4 hc5 hc6 h
    obtain ⟨T, hT, hTs⟩ := small_E_shift_subset hp4 hp5 hp6 hp4_lo hp45 hp56 hdvd_315 hlt_n hc4 hc5 hc6 h.1 h.2
    rw [hE_def] at hTs
    exact pseudoperfect_of_excess_subset hab_n hT hTs
  have hnot_S0_narrow : ∀ x : ℕ, ¬ S0 x → 3 ≤ x → x ≤ 621 → 307 ≤ x ∧ x ≤ 317 := by
    intro x hx hlo hhi; unfold S0 at hx; omega
  have hns_even : ∀ x : ℕ, x % 2 = 0 → ¬ S0 x → x ≤ 621 → x = 2 ∨ x = 310 ∨ x = 312 ∨ x = 314 := by
    intro x hmod hx hhi; unfold S0 at hx; omega
  have hns_odd : ∀ x : ℕ, x % 2 = 1 → ¬ S0 x → x ≤ 624 → x = 307 ∨ x = 311 ∨ x = 313 ∨ x = 317 := by
    intro x hmod hx hhi; unfold S0 at hx; omega
  set k := (E - 3) / p4
  have hdiv : k * p4 + (E - 3) % p4 = E - 3 := by
    dsimp [k]; rw [mul_comm]; exact Nat.div_add_mod (E - 3) p4
  have hmod := Nat.mod_lt (E - 3) hp4.pos
  have hk_lo : 3 ≤ k := (Nat.le_div_iff_mul_le hp4.pos).mpr (by omega)
  have hk_hi : k ≤ 13 := by
    by_contra hgt; push Not at hgt
    have : 14 * p4 ≤ k * p4 := Nat.mul_le_mul_right p4 hgt
    omega
  by_cases hk0 : k * p4 + 0 * p5 + 0 * p6 ≤ E ∧ S0 (E - (k * p4 + 0 * p5 + 0 * p6))
  · exact htry k 0 0 (by omega) (by simp) (by simp) hk0
  have hns0 : ¬ S0 (E - k * p4) := fun hs => hk0 ⟨by omega, by simpa using hs⟩
  have hr_bad : E - k * p4 = 307 ∨ (310 ≤ E - k * p4 ∧ E - k * p4 ≤ 314) ∨ E - k * p4 = 317 := by
    unfold S0 at hns0; omega
  by_cases hk13 : k = 13
  · exfalso; rw [hk13] at hr_bad; omega
  · by_cases hk3 : k = 3
    · rw [hk3] at hr_bad
      have hr3 : E - 3 * p4 = 307 ∨ E - 3 * p4 = 311 ∨ E - 3 * p4 = 313 ∨ E - 3 * p4 = 317 := by omega
      by_cases h1 : 0 * p4 + 3 * p5 + 0 * p6 ≤ E ∧ S0 (E - (0 * p4 + 3 * p5 + 0 * p6))
      · exact htry 0 3 0 (by omega) (by simp) (by simp) h1
      by_cases h2 : 1 * p4 + 1 * p5 + 1 * p6 ≤ E ∧ S0 (E - (1 * p4 + 1 * p5 + 1 * p6))
      · exact htry 1 1 1 (by omega) (by simp) (by simp) h2
      by_cases h3 : 4 * p4 + 0 * p5 + 0 * p6 ≤ E ∧ S0 (E - (4 * p4 + 0 * p5 + 0 * p6))
      · exact htry 4 0 0 (by omega) (by simp) (by simp) h3
      have h1_disj : E < 3 * p5 ∨ (E - 3 * p5 = 307 ∨ E - 3 * p5 = 311 ∨ E - 3 * p5 = 313 ∨ E - 3 * p5 = 317) := by
        by_cases hle : 3 * p5 ≤ E
        · right; exact hns_odd (E - 3 * p5) (by omega) (fun hs => h1 ⟨by omega, by simpa using hs⟩) (by omega)
        · left; omega
      have h2_disj : E < p4 + p5 + p6 ∨ (E - (p4 + p5 + p6) = 307 ∨ E - (p4 + p5 + p6) = 311 ∨ E - (p4 + p5 + p6) = 313 ∨ E - (p4 + p5 + p6) = 317) := by
        by_cases hle : p4 + p5 + p6 ≤ E
        · right; exact hns_odd (E - (p4 + p5 + p6)) (by omega) (fun hs => h2 ⟨by omega, by simpa using hs⟩) (by omega)
        · left; omega
      have h3_disj : E < 4 * p4 ∨ (E - 4 * p4 = 2 ∨ E - 4 * p4 = 310 ∨ E - 4 * p4 = 312 ∨ E - 4 * p4 = 314) := by
        by_cases hle : 4 * p4 ≤ E
        · right; exact hns_even (E - 4 * p4) (by omega) (fun hs => h3 ⟨by omega, by simpa using hs⟩) (by omega)
        · left; omega
      omega
    · -- 4 <= k <= 12: TWO shifts suffice uniformly!
      have hk_ge4 : 4 ≤ k := by omega
      have hk_le12 : k ≤ 12 := by omega
      obtain ⟨r, hr_eq⟩ : ∃ r, r = E - k * p4 := ⟨E - k * p4, rfl⟩
      obtain ⟨d, hd_eq⟩ : ∃ d, d = p5 - p4 := ⟨p5 - p4, rfl⟩
      have hr_b : r = 307 ∨ (310 ≤ r ∧ r ≤ 314) ∨ r = 317 := hr_eq ▸ hr_bad
      have hd_lo : 2 ≤ d := by omega
      have hd_hi : d ≤ 170 := by omega
      have hd_even : d % 2 = 0 := by omega
      have hE_eq_kr : E = k * p4 + r := by omega
      have hmul_k1 : (k - 1) * p4 + p5 = k * p4 + d := by
        have h1 : (k - 1) * p4 + p4 = k * p4 := by
          calc (k - 1) * p4 + p4 = ((k - 1) + 1) * p4 := by ring
            _ = k * p4 := by rw [Nat.sub_add_cancel (by omega)]
        omega
      by_cases h1 : (k - 1) * p4 + 1 * p5 + 0 * p6 ≤ E ∧ S0 (E - ((k - 1) * p4 + 1 * p5 + 0 * p6))
      · exact htry (k - 1) 1 0 (by omega) (by simp) (by simp) h1
      have hns1 : ¬ S0 (r - d) := by
        intro hs
        apply h1
        refine ⟨by omega, ?_⟩
        have heq : E - ((k - 1) * p4 + 1 * p5 + 0 * p6) = r - d := by omega
        rwa [heq]
      have hd_le10 : d ≤ 10 := by
        have := hnot_S0_narrow (r - d) hns1 (by omega) (by omega)
        omega
      obtain ⟨c5, hc5_mem, hc5_4, hc5_6, hc5_k, hc5_ne2⟩ :
          ∃ c5, (c5 = 0 ∨ c5 = 1 ∨ c5 = 3 ∨ c5 = 4 ∨ c5 = 5 ∨ c5 = 6) ∧
            4 ≤ c5 ∧ c5 ≤ 6 ∧ c5 ≤ k ∧ k - c5 ≠ 2 := by
        by_cases h6 : k = 6
        · exact ⟨5, by simp, by omega, by omega, by omega, by omega⟩
        · by_cases h7 : k = 7
          · exact ⟨6, by simp, by omega, by omega, by omega, by omega⟩
          · exact ⟨4, by simp, by omega, by omega, by omega, by omega⟩
      have hmul_kc5 : (k - c5) * p4 + c5 * p5 = k * p4 + c5 * d := by
        have h1 : (k - c5) * p4 + c5 * p4 = k * p4 := by
          calc (k - c5) * p4 + c5 * p4 = ((k - c5) + c5) * p4 := by ring
            _ = k * p4 := by rw [Nat.sub_add_cancel hc5_k]
        have h2 : c5 * p5 = c5 * p4 + c5 * d := by
          have : p5 = p4 + d := by omega
          conv_lhs => rw [this]
          ring
        linarith only [h1, h2]
      obtain ⟨cd, hcd_eq⟩ : ∃ cd, cd = c5 * d := ⟨c5 * d, rfl⟩
      have hcd_le : cd ≤ 60 := by
        have : c5 * d ≤ 6 * 10 := Nat.mul_le_mul hc5_6 hd_le10
        omega
      have hcd_ge : 4 * d ≤ cd := hcd_eq ▸ Nat.mul_le_mul_right d hc5_4
      by_cases h2 : (k - c5) * p4 + c5 * p5 + 0 * p6 ≤ E ∧ S0 (E - ((k - c5) * p4 + c5 * p5 + 0 * p6))
      · exact htry (k - c5) c5 0 (by omega) hc5_mem (by simp) h2
      have hns2 : ¬ S0 (r - cd) := by
        intro hs
        apply h2
        have hsum_eq : (k - c5) * p4 + c5 * p5 + 0 * p6 = k * p4 + cd := by
          rw [zero_mul, add_zero, hmul_kc5, ← hcd_eq]
        refine ⟨?_, ?_⟩
        · rw [hsum_eq, hE_eq_kr]
          have hr_ge : 307 ≤ r := by rcases hr_b with h | ⟨h, _⟩ | h <;> omega
          linarith only [hr_ge, hcd_le]
        · rw [hsum_eq, hE_eq_kr, Nat.add_sub_add_left]
          exact hs
      have hr_lo : 307 ≤ r := by rcases hr_b with h | ⟨h, _⟩ | h <;> omega
      have hr_hi : r ≤ 317 := by rcases hr_b with h | ⟨_, h⟩ | h <;> omega
      have hn2 := hnot_S0_narrow (r - cd) hns2 (by omega) (by omega)
      have hcd_le10 : cd ≤ 10 := by linarith only [hn2.1, hr_hi, hcd_le, show r - cd + cd = r from Nat.sub_add_cancel (by linarith only [hr_lo, hcd_le])]
      have hd_2 : d = 2 := by
        have : 4 * d ≤ 10 := le_trans hcd_ge hcd_le10
        omega
      have hr_317 : r = 317 := by
        have hcd8 : 8 ≤ cd := by linarith only [hcd_ge, hd_2]
        have hr_ge315 : 315 ≤ r := by linarith only [hn2.1, hcd8, show r - cd + cd = r from Nat.sub_add_cancel (by linarith only [hr_lo, hcd_le])]
        rcases hr_b with h | ⟨_, h⟩ | h <;> omega
      have h315 : r - d = 315 := by rw [hr_317, hd_2]
      rw [h315] at hns1
      exact (hns1 (by unfold S0; omega)).elim

lemma small_E_311 {n p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp4_lo : 311 ≤ p4) (hp4_hi : p4 ≤ 401) (hp45 : p4 < p5) (hp5_hi : p5 ≤ 481)
    (hp56 : p5 < p6) (hp6_hi : p6 ≤ 633) (hp67 : p6 < p7)
    (hn_eq : n = 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)
    (hsize : n < LIMIT) (hab_n : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_mod : (sigma 1 n - 2 * n) % 12 = 6)
    (hE_lt : sigma 1 n - 2 * n < 4100) : n.Pseudoperfect := by
  set E := sigma 1 n - 2 * n
  have hdvd_315 : 315 * p4 * p5 * p6 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul_left 315 (dvd_pow_self p4 (by omega)))
        (dvd_pow_self p5 (by omega))) (dvd_pow_self p6 (by omega))) _
  have hlt_n : 315 * p4 * p5 * p6 < n := by
    rw [hn_eq]
    have hle1 : 315 * p4 * p5 * p6 ≤ 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.le_self_pow (by omega) p4))
        (Nat.le_self_pow (by omega) p5)) (Nat.le_self_pow (by omega) p6)
    have hpos1 : 0 < 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6)
    have h7gt : 1 < p7 ^ e7 := one_lt_pow₀ hp7.one_lt (by omega)
    calc 315 * p4 * p5 * p6 ≤ 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := hle1
      _ = 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * 1 := (mul_one _).symm
      _ < 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := Nat.mul_lt_mul_of_pos_left h7gt hpos1
  have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
  have hnot3 : ∀ p : ℕ, p.Prime → 3 < p → p % 3 ≠ 0 := fun p hp h3 hmod => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hmod); omega
  have hp4_m3 := hnot3 p4 hp4 (by omega)
  have hp5_m3 := hnot3 p5 hp5 (by omega)
  have hp6_m3 := hnot3 p6 hp6 (by omega)
  by_cases hE_621 : E ≤ 621
  · obtain ⟨T, hT, hTs⟩ := small_E_shift_subset (E := E) (c4 := 0) (c5 := 0) (c6 := 0)
      hp4 hp5 hp6 hp4_lo hp45 hp56 hdvd_315 hlt_n (by omega) (Or.inl rfl) (Or.inl rfl)
      (by omega) (by unfold S0; omega)
    exact pseudoperfect_of_excess_subset hab_n hT hTs
  · by_cases hE_718 : E ≤ 718
    · exact small_E_622_718 hp4 hp5 hp6 hp7 he4 he5 he6 he7 hp4_lo hp4_hi hp45 hp5_hi hp56 hp6_hi hp67
        hn_eq hsize hab_n hprim hE_mod hE_621 hE_718 hdvd_315 hlt_n hp4_odd hp5_odd hp6_odd hp7_odd
    · by_cases hE_c1 : E ≤ 3 * p4 + 2
      · exact small_E_c1 hp4 hp5 hp6 hp4_lo hp4_hi hp45 hp5_hi hp56 hp6_hi hab_n rfl hE_mod
          (by omega) hE_c1 hdvd_315 hlt_n hp4_odd hp5_odd hp6_odd hp4_m3 hp5_m3 hp6_m3
      · exact small_E_k_ge_3 hp4 hp5 hp6 hp4_lo hp4_hi hp45 hp5_hi hp56 hp6_hi hab_n rfl hE_mod
          (by omega) hE_lt hdvd_315 hlt_n hp4_odd hp5_odd hp6_odd hp4_m3 hp5_m3 hp6_m3
/- ## Section 5: Main theorem -/

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hsize hodd hab_n hprim hcard _h315 hf3 hf5 hf7 hall_p hex_p _hcof
  have hn_pos : 0 < n := by
    have h := Nat.abundant_iff_sum_divisors.mp hab_n
    by_contra h0; have : n = 0 := by omega
    subst this; simp at h
  have hn_ne0 : n ≠ 0 := hn_pos.ne'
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
    have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hn_ne0).mpr (by omega), hn_ne0⟩
    have h5_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_five, (Nat.prime_five.dvd_iff_one_le_factorization hn_ne0).mpr (by omega), hn_ne0⟩
    have h7_mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨by decide, ((by decide : Nat.Prime 7).dvd_iff_one_le_factorization hn_ne0).mpr (by omega), hn_ne0⟩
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
    have hge3_all : ∀ x ∈ ([q1, q2, q3, p4, p5, p6, p7] : List ℕ), x = 3 ∨ x = 5 ∨ x = 7 ∨ 107 ≤ x :=
      fun x hx => hall_p x (hmem_pf x hx)
    have hq1_eq : q1 = 3 := by
      have h3i := hmem_of_pf 3 h3_mem
      have hq1_c := hge3_all q1 (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3i
      rcases h3i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hq2_eq : q2 = 5 := by
      have h5i := hmem_of_pf 5 h5_mem
      have hq2_c := hge3_all q2 (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h5i
      rcases h5i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hq3_eq : q3 = 7 := by
      have h7i := hmem_of_pf 7 h7_mem
      have hq3_c := hge3_all q3 (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h7i
      rcases h7i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hq1_eq; subst hq2_eq; subst hq3_eq
    have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p4 (by simp))
    have hp5 : p5.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p5 (by simp))
    have hp6 : p6.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p6 (by simp))
    have hp7 : p7.Prime := Nat.prime_of_mem_primeFactors (hmem_pf p7 (by simp))
    have hp4_lo : 107 ≤ p4 := by have := hge3_all p4 (by simp); omega
    have hp4_hi : p4 ≤ 401 := by
      obtain ⟨p, hpm, hp_lo, hp_hi⟩ := hex_p
      have hpi := hmem_of_pf p hpm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
      rcases hpi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hp4_odd : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
    have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
    have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
    have hp7_odd : p7 % 2 = 1 := hp7.eq_two_or_odd.resolve_left (by omega)
    have hp45_2 : p4 + 2 ≤ p5 := by omega
    have hp56_2 : p5 + 2 ≤ p6 := by omega
    have hp67_2 : p6 + 2 ≤ p7 := by omega
    have hpf_eq : n.primeFactors = ({3, 5, 7, p4, p5, p6, p7} : Finset ℕ) := by
      have h1 : n.primeFactors = n.primeFactors.sort.toFinset := by ext x; simp
      rw [h1, hsort]; ext x; simp
    set e4 := n.factorization p4
    set e5 := n.factorization p5
    set e6 := n.factorization p6
    set e7 := n.factorization p7
    have he4 : 1 ≤ e4 := hp4.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p4 (by simp)))
    have he5 : 1 ≤ e5 := hp5.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p5 (by simp)))
    have he6 : 1 ≤ e6 := hp6.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p6 (by simp)))
    have he7 : 1 ≤ e7 := hp7.factorization_pos_of_dvd hn_ne0 (Nat.dvd_of_mem_primeFactors (hmem_pf p7 (by simp)))
    have hn_eq : n = 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      have hf := Nat.prod_factorization_pow_eq_self hn_ne0
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hf
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton, hf3, hf5, hf7] at hf
      dsimp [e4, e5, e6, e7]
      linarith only [hf, show 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (p4 ^ n.factorization p4 * (p5 ^ n.factorization p5 *
        (p6 ^ n.factorization p6 * p7 ^ n.factorization p7))))) =
        315 * p4 ^ n.factorization p4 * p5 ^ n.factorization p5 * p6 ^ n.factorization p6 * p7 ^ n.factorization p7 by ring]
    have hcop4 : Nat.Coprime 315 (p4 ^ e4) := (coprime_315_of_gt7 hp4 (by omega)).pow_right e4
    have hcop4p : Nat.Coprime 315 p4 := coprime_315_of_gt7 hp4 (by omega)
    have hcop5p : Nat.Coprime (315 * p4 ^ e4) p5 :=
      (coprime_315_of_gt7 hp5 (by omega)).mul_left (coprime_pow_prime_of_lt hp4 hp5 hp45)
    have hcop6p : Nat.Coprime (315 * p4 ^ e4 * p5 ^ e5) p6 :=
      ((coprime_315_of_gt7 hp6 (by omega)).mul_left (coprime_pow_prime_of_lt hp4 hp6 (by omega))).mul_left
        (coprime_pow_prime_of_lt hp5 hp6 hp56)
    have hcop7p : Nat.Coprime (315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) p7 :=
      (((coprime_315_of_gt7 hp7 (by omega)).mul_left (coprime_pow_prime_of_lt hp4 hp7 (by omega))).mul_left
        (coprime_pow_prime_of_lt hp5 hp7 (by omega))).mul_left (coprime_pow_prime_of_lt hp6 hp7 hp67)
    have hsig_n : sigma 1 n = 624 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 := by
      rw [hn_eq, sigma_mul_coprime (hcop7p.pow_right e7), sigma_mul_coprime (hcop6p.pow_right e6),
          sigma_mul_coprime (hcop5p.pow_right e5), sigma_mul_coprime hcop4, sigma_315,
          ← powSum_eq_sigma hp4, ← powSum_eq_sigma hp5, ← powSum_eq_sigma hp6, ← powSum_eq_sigma hp7]
    have hab_raw : 2 * (315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
        624 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 := by
      have h1 : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab_n
      rw [hsig_n, hn_eq] at h1; exact h1
    -- Excess mod 12 and upper bound 7 * E < 2 * n
    set m_tail := p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7
    have hm_odd : Odd m_tail := by
      have o4 : Odd (p4 ^ e4) := (Nat.odd_iff.mpr hp4_odd).pow
      have o5 : Odd (p5 ^ e5) := (Nat.odd_iff.mpr hp5_odd).pow
      have o6 : Odd (p6 ^ e6) := (Nat.odd_iff.mpr hp6_odd).pow
      have o7 : Odd (p7 ^ e7) := (Nat.odd_iff.mpr hp7_odd).pow
      exact ((o4.mul o5).mul o6).mul o7
    have hm_cop : Nat.Coprime 315 m_tail :=
      ((((coprime_315_of_gt7 hp4 (by omega)).pow_right e4).mul_right
        ((coprime_315_of_gt7 hp5 (by omega)).pow_right e5)).mul_right
        ((coprime_315_of_gt7 hp6 (by omega)).pow_right e6)).mul_right
        ((coprime_315_of_gt7 hp7 (by omega)).pow_right e7)
    have hn_315m : n = 315 * m_tail := by rw [hn_eq]; dsimp [m_tail]; ring
    obtain ⟨hE_mod, hE_ge6⟩ := excess_mod_12 hm_odd hm_cop (by rw [← hn_315m, sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab_n)
    rw [← hn_315m] at hE_mod hE_ge6
    have h7E : 7 * (sigma 1 n - 2 * n) < 2 * n := by
      set m7 := 45 * m_tail
      have hm7_pos : 0 < m7 := by
        dsimp [m7, m_tail]
        exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp4.pos e4) (pow_pos hp5.pos e5))
          (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7))
      have hcop7_m7 : Nat.Coprime 7 m7 := by
        have h7p : Nat.Prime 7 := by decide
        have cp : ∀ p e : ℕ, p.Prime → 7 < p → Nat.Coprime 7 (p ^ e) := fun p e hp h7p' =>
          ((Nat.coprime_primes h7p hp).mpr (by omega)).pow_right e
        dsimp [m7, m_tail]
        exact (by decide : Nat.Coprime 7 45).mul_right
          ((((cp p4 e4 hp4 (by omega)).mul_right (cp p5 e5 hp5 (by omega))).mul_right
            (cp p6 e6 hp6 (by omega))).mul_right (cp p7 e7 hp7 (by omega)))
      exact excess_lt_2div7 hm7_pos hcop7_m7 (by rw [hn_315m]; dsimp [m7]; ring) hprim
    have hsize' : n < LIMIT := hsize
    set E := sigma 1 n - 2 * n
    by_cases hp4_307 : p4 ≤ 307
    · -- Branch 1: 107 <= p4 <= 307 (100% Cov3 lifting!)
      obtain ⟨D4, hD4_dvd, U4, hU4_ge, hcov4⟩ := cov3_p4_pow hp4 hp4_lo hp4_307 e4 he4
      -- Step 1: p5 < 16695 analytically from p4 >= 107
      have hp5_lt : p5 < 16695 := by
        by_contra hge; push Not at hge
        have hlt := ab_tail4 hp4.one_lt hp5.one_lt hp6.one_lt hp7.one_lt
          (by omega : 1 < 107) (by omega : 1 < 16695) (by omega : 1 < 16697) (by omega : 1 < 16699)
          hp4_lo hge (by omega) (by omega) hab_raw
        have hbad : ¬ (2 * 315 * (107 - 1) * (16695 - 1) * (16697 - 1) * (16699 - 1) <
            624 * 107 * 16695 * 16697 * 16699) := by decide
        exact hbad hlt
      have hstep5 : 2 * p5 + 2 ≤ U4 := by
        have h1 : 107 ≤ p4 ^ e4 := le_trans hp4_lo (Nat.le_self_pow (by omega) p4)
        omega
      obtain ⟨D5, hD5_dvd, hcov5⟩ := cov3_lift_new_prime_aux hp5 hcop5p hD4_dvd hcov4 hstep5 e5
      set w5 := 315 * p4 ^ e4 * p5 ^ e5
      set s5 := 624 * powSum p4 e4 * powSum p5 e5
      set U5 := p5 ^ e5 * U4
      have hw5_pos : 0 < w5 := Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)
      have hsig5 : sigma 1 w5 = s5 := by
        dsimp [w5, s5]; rw [sigma_mul_coprime (hcop5p.pow_right e5), sigma_mul_coprime hcop4, sigma_315,
          ← powSum_eq_sigma hp4, ← powSum_eq_sigma hp5]
      have hdef5 : s5 < 2 * w5 := by
        have hd_dvd : w5 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right w5 _) _
        have hd_lt : w5 < n := by
          have hrem : 1 < p6 ^ e6 * p7 ^ e7 := by
            calc 1 < p6 ^ e6 := one_lt_pow₀ hp6.one_lt (by omega)
              _ = p6 ^ e6 * 1 := (mul_one _).symm
              _ ≤ p6 ^ e6 * p7 ^ e7 := Nat.mul_le_mul_left _ (pow_pos hp7.pos e7)
          rw [hn_eq]
          calc w5 = w5 * 1 := (mul_one w5).symm
            _ < w5 * (p6 ^ e6 * p7 ^ e7) := Nat.mul_lt_mul_of_pos_left hrem hw5_pos
            _ = w5 * p6 ^ e6 * p7 ^ e7 := by ring
        have hd := deficient_sigma_lt (hprim w5 (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        rwa [hsig5] at hd
      have hD5_mod : (2 * w5 - s5) % 12 = 6 ∧ 6 ≤ 2 * w5 - s5 := by
        have hw5_eq : w5 = 315 * (p4 ^ e4 * p5 ^ e5) := by dsimp [w5]; ring
        have ho5 : Odd (p4 ^ e4 * p5 ^ e5) := ((Nat.odd_iff.mpr hp4_odd).pow).mul ((Nat.odd_iff.mpr hp5_odd).pow)
        have hc5 : Nat.Coprime 315 (p4 ^ e4 * p5 ^ e5) :=
          hcop4.mul_right ((coprime_315_of_gt7 hp5 (by omega)).pow_right e5)
        have := deficient_D_mod_12 ho5 hc5 (by rw [← hw5_eq, hsig5]; exact hdef5)
        rwa [← hw5_eq, hsig5] at this
      have hD5_ne6 : 2 * w5 - s5 ≠ 6 := by
        intro h6
        have hdef4 : 104 * powSum p4 e4 < 105 * p4 ^ e4 := by
          set w4 := 315 * p4 ^ e4
          have hw4_pos : 0 < w4 := Nat.mul_pos (by omega) (pow_pos hp4.pos e4)
          have hd_dvd : w4 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right w4 _) _) _
          have hd_lt : w4 < n := by
            have hrem : 1 < p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
              calc 1 < p5 ^ e5 := one_lt_pow₀ hp5.one_lt (by omega)
                _ = p5 ^ e5 * 1 := (mul_one _).symm
                _ ≤ p5 ^ e5 * (p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left _ (Nat.mul_pos (pow_pos hp6.pos e6) (pow_pos hp7.pos e7))
                _ = p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by ring
            rw [hn_eq]
            calc w4 = w4 * 1 := (mul_one w4).symm
              _ < w4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := Nat.mul_lt_mul_of_pos_left hrem hw4_pos
              _ = w4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by ring
          have hd := deficient_sigma_lt (hprim w4 (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
          have hsig4 : sigma 1 w4 = 624 * powSum p4 e4 := by
            dsimp [w4]; rw [sigma_mul_coprime hcop4, sigma_315, ← powSum_eq_sigma hp4]
          rw [hsig4] at hd; dsimp [w4] at hd; omega
        have hlim5 : 315 * p4 ^ e4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) < LIMIT := by
          have hle6 : p5 + 2 ≤ p6 ^ e6 := le_trans hp56_2 (Nat.le_self_pow (by omega) p6)
          have hle7 : p5 + 4 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
          have hle := Nat.mul_le_mul (Nat.mul_le_mul_left w5 hle6) hle7
          rw [hn_eq] at hsize'; exact lt_of_le_of_lt hle hsize'
        have heq1 : 105 * p4 ^ e4 * p5 ^ e5 = 104 * powSum p4 e4 * powSum p5 e5 + 1 := by
          have h1 : 2 * w5 = 6 * (105 * p4 ^ e4 * p5 ^ e5) := by dsimp [w5]; ring
          have h2 : s5 = 6 * (104 * powSum p4 e4 * powSum p5 e5) := by dsimp [s5]; ring
          omega
        exact d5_ne_6 hp4 hp5 hp4_lo hp4_307 hp45 he4 he5 hlim5 hdef4 heq1
      have hD5_ge18 : 18 ≤ 2 * w5 - s5 := by omega
      have hU5_309 : 309 * w5 ≤ 315 * U5 := by
        have h1 : 309 * p4 ^ e4 ≤ U4 := by omega
        have h2 : 309 * p4 ^ e4 * p5 ^ e5 ≤ U4 * p5 ^ e5 := Nat.mul_le_mul_right _ h1
        have h3 : 309 * w5 = 315 * (309 * p4 ^ e4 * p5 ^ e5) := by dsimp [w5]; ring
        have h4 : 315 * U5 = 315 * (U4 * p5 ^ e5) := by dsimp [U5]; ring
        rw [h3, h4]; exact Nat.mul_le_mul_left 315 h2
      have hstep6 : 2 * p6 + 2 ≤ U5 := by
        have hcore := ab_tail2 (m := w5) (sm := s5) hp6.one_lt hp7.one_lt hp6.one_lt (by omega : 1 < p6 + 2)
          le_rfl hp67_2 hab_raw
        have hsub : p6 + 2 - 1 = p6 + 1 := by omega
        rw [hsub] at hcore
        set D5 := 2 * w5 - s5
        have hsum : s5 + D5 = 2 * w5 := by omega
        have hex1 : 2 * w5 * (p6 - 1) * (p6 + 1) = (s5 + D5) * (p6 - 1) * (p6 + 1) := by rw [hsum]
        have hD5_lt : D5 * (p6 - 1) * (p6 + 1) < s5 * (2 * p6 + 1) := by
          have hmul_a : (s5 + D5) * (p6 - 1) * (p6 + 1) = s5 * ((p6 - 1) * (p6 + 1)) + D5 * (p6 - 1) * (p6 + 1) := by ring
          have hmul_b : s5 * p6 * (p6 + 2) = s5 * ((p6 - 1) * (p6 + 1)) + s5 * (2 * p6 + 1) := by
            set q1 := p6 - 1
            have hq1 : p6 = q1 + 1 := by omega
            rw [hq1]; ring
          omega
        have hw5_ge : 3000000 ≤ w5 := by
          have h4' : 107 ≤ p4 ^ e4 := le_trans hp4_lo (Nat.le_self_pow (by omega) p4)
          have h5' : 109 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
          have h1 : 315 * 107 * 109 ≤ 315 * p4 ^ e4 * p5 ^ e5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 315 h4') h5'
          dsimp [w5]; omega
        have h3p6 : 3 * (p6 - 1) < w5 := by
          have h1 : 18 * (p6 - 1) * (p6 + 1) ≤ D5 * (p6 - 1) * (p6 + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD5_ge18)
          have h2 : s5 * (2 * p6 + 1) < 2 * w5 * (3 * (p6 + 1)) :=
            Nat.mul_lt_mul'' hdef5 (by omega : 2 * p6 + 1 < 3 * (p6 + 1))
          have h2' : 2 * w5 * (3 * (p6 + 1)) = 6 * w5 * (p6 + 1) := by ring
          have h3 : 18 * (p6 - 1) * (p6 + 1) < 6 * w5 * (p6 + 1) := by omega
          have h4 : 18 * (p6 - 1) < 6 * w5 := Nat.lt_of_mul_lt_mul_right h3
          omega
        omega
      obtain ⟨D6, hD6_dvd, hcov6⟩ := cov3_lift_new_prime_aux hp6 hcop6p hD5_dvd hcov5 hstep6 e6
      set w6 := w5 * p6 ^ e6
      set s6 := s5 * powSum p6 e6
      set U6 := p6 ^ e6 * U5
      have hw6_pos : 0 < w6 := Nat.mul_pos hw5_pos (pow_pos hp6.pos e6)
      have hsig6 : sigma 1 w6 = s6 := by
        dsimp [w6, s6]; rw [sigma_mul_coprime (hcop6p.pow_right e6), hsig5, ← powSum_eq_sigma hp6]
      have hdef6 : s6 < 2 * w6 := by
        have hd_dvd : w6 ∣ n := by rw [hn_eq]; exact dvd_mul_right w6 _
        have hd_lt : w6 < n := by
          rw [hn_eq]; calc w6 = w6 * 1 := (mul_one w6).symm
            _ < w6 * p7 ^ e7 := Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hp7.one_lt (by omega)) hw6_pos
        have hd := deficient_sigma_lt (hprim w6 (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        rwa [hsig6] at hd
      have hD6_ge6 : 6 ≤ 2 * w6 - s6 := by
        have hw6_eq : w6 = 315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by dsimp [w6, w5]; ring
        have ho6 : Odd (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :=
          (((Nat.odd_iff.mpr hp4_odd).pow).mul ((Nat.odd_iff.mpr hp5_odd).pow)).mul ((Nat.odd_iff.mpr hp6_odd).pow)
        have hc6 : Nat.Coprime 315 (p4 ^ e4 * p5 ^ e5 * p6 ^ e6) :=
          (hcop4.mul_right ((coprime_315_of_gt7 hp5 (by omega)).pow_right e5)).mul_right ((coprime_315_of_gt7 hp6 (by omega)).pow_right e6)
        have := (deficient_D_mod_12 ho6 hc6 (by rw [← hw6_eq, hsig6]; exact hdef6)).2
        rwa [← hw6_eq, hsig6] at this
      have hU6_309 : 309 * w6 ≤ 315 * U6 := by
        have h1 : 309 * w5 * p6 ^ e6 ≤ 315 * U5 * p6 ^ e6 := Nat.mul_le_mul_right _ hU5_309
        have h2 : 309 * w6 = 309 * w5 * p6 ^ e6 := by dsimp [w6]; ring
        have h3 : 315 * U6 = 315 * U5 * p6 ^ e6 := by dsimp [U6]; ring
        omega
      have hstep7 : 2 * p7 + 2 ≤ U6 := by
        have hcore := ab_tail1 (m := w6) (sm := s6) hp7.one_lt hp7.one_lt le_rfl hab_raw
        set D6 := 2 * w6 - s6
        have hsum : s6 + D6 = 2 * w6 := by omega
        have hD6_lt : D6 * p7 < 2 * w6 := by
          set q1 := p7 - 1
          have hq_eq : p7 = q1 + 1 := by omega
          rw [hq_eq] at hcore ⊢
          have hm1 : (s6 + D6) * (q1 + 1) = 2 * w6 * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
          have hex1 : (s6 + D6) * (q1 + 1) = s6 * (q1 + 1) + D6 * (q1 + 1) := by ring
          have hex2 : 2 * w6 * (q1 + 1) = 2 * w6 * q1 + 2 * w6 := by ring
          omega
        have h3p7 : 3 * p7 < w6 := by
          have : 6 * p7 ≤ D6 * p7 := Nat.mul_le_mul_right p7 hD6_ge6
          omega
        have hw6_ge : 100000000 ≤ w6 := by
          have h4' : 107 ≤ p4 ^ e4 := le_trans hp4_lo (Nat.le_self_pow (by omega) p4)
          have h5' : 109 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
          have h6' : 111 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
          have h1 : 315 * 107 * 109 * 111 ≤ 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h4') h5') h6'
          dsimp [w6, w5]; omega
        omega
      obtain ⟨D7, hD7_dvd, hcov7⟩ := cov3_lift_new_prime_aux hp7 hcop7p hD6_dvd hcov6 hstep7 e7
      rw [← hn_eq] at hD7_dvd
      have hUn_309 : 309 * n ≤ 315 * (p7 ^ e7 * U6) := by
        have h1 : 309 * w6 * p7 ^ e7 ≤ 315 * U6 * p7 ^ e7 := Nat.mul_le_mul_right _ hU6_309
        have h2 : 309 * n = 309 * w6 * p7 ^ e7 := by rw [hn_eq]; dsimp [w6, w5]; ring
        have h3 : 315 * (p7 ^ e7 * U6) = 315 * U6 * p7 ^ e7 := by ring
        omega
      have hE_le : E ≤ p7 ^ e7 * U6 := by omega
      obtain ⟨T, hT, hTs⟩ := hcov7 E (Or.inr (Or.inr ⟨by omega, hE_le⟩))
      have hD7_sub : D7 ⊆ n.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hD7_dvd d hd)
      exact pseudoperfect_of_excess_subset hab_n (hT.trans hD7_sub) hTs
    · -- Branch 2: 311 <= p4 <= 401
      have hp4_311 : 311 ≤ p4 := by
        have hne309 : p4 ≠ 309 := fun h => by subst h; exact absurd hp4 (by norm_num)
        omega
      have hp5_481 : p5 ≤ 481 := by
        by_contra hgt; push Not at hgt
        have hlt := ab_tail4 hp4.one_lt hp5.one_lt hp6.one_lt hp7.one_lt
          (by omega : 1 < 311) (by omega : 1 < 483) (by omega : 1 < 485) (by omega : 1 < 487)
          hp4_311 (by omega) (by omega) (by omega) hab_raw
        have hbad : ¬ (2 * 315 * (311 - 1) * (483 - 1) * (485 - 1) * (487 - 1) <
            624 * 311 * 483 * 485 * 487) := by decide
        exact hbad hlt
      have hp6_633 : p6 ≤ 633 := by
        by_contra hgt; push Not at hgt
        have hlt := ab_tail4 hp4.one_lt hp5.one_lt hp6.one_lt hp7.one_lt
          (by omega : 1 < 311) (by omega : 1 < 313) (by omega : 1 < 635) (by omega : 1 < 637)
          hp4_311 (by omega) (by omega) (by omega) hab_raw
        have hbad : ¬ (2 * 315 * (311 - 1) * (313 - 1) * (635 - 1) * (637 - 1) <
            624 * 311 * 313 * 635 * 637) := by decide
        exact hbad hlt
      by_cases hE_small : E < 4100
      · exact small_E_311 hp4 hp5 hp6 hp7 he4 he5 he6 he7 hp4_311 hp4_hi hp45 hp5_481 hp56 hp6_633 hp67
          hn_eq hsize' hab_n hprim hE_mod hE_small
      · have hE_ge4100 : 4100 ≤ E := by omega
        obtain ⟨D5, hD5_dvd, U5, hU5_ge, hcov5⟩ := base_315_p4_p5 hp4 hp5 hp4_311 hp4_hi hp45 hp5_481
        have hcop56 : Nat.Coprime (315 * p4 * p5) p6 :=
          ((coprime_315_of_gt7 hp6 (by omega)).mul_left ((Nat.coprime_primes hp4 hp6).mpr (by omega))).mul_left
            ((Nat.coprime_primes hp5 hp6).mpr (by omega))
        have hU5_big : 29000000 ≤ U5 := by
          have h1 : 309 * 311 * 313 ≤ 309 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 309 hp4_311) (by omega)
          omega
        have hstep6 : (p6 + 1) * (4100 + 1) ≤ U5 + 3 := by omega
        obtain ⟨D56, hD56_dvd, hcov56⟩ := covered_lift_new_prime hp6 hcop56 (by omega : 1 ≤ 4100) hD5_dvd hcov5 hstep6 e6
        set U56 := p6 ^ e6 * U5
        have hU56_big : 9000000000 ≤ U56 := by
          have h6_315 : 315 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
          have h1 : 315 * 29000000 ≤ p6 ^ e6 * U5 := Nat.mul_le_mul h6_315 hU5_big
          dsimp [U56]; omega
        -- Lift through p4^(e4 - 1) using BF4 (divisors of 315 * p5 * p6)
        obtain ⟨BF4, hBF4_dvd, hBF4_mod⟩ := bf_mod_cover hp5 hp6 hp4 (by omega) hp5_481 hp56 hp6_633
          (by omega) (by omega) (by omega) (by omega)
        have hBF4_m56 : ∀ b ∈ BF4, b ∣ 315 * p4 * p5 * p6 ^ e6 ∧ b < 315 * p4 * p5 * p6 ^ e6 ∧ ¬ p4 ∣ b := by
          intro b hb
          obtain ⟨h1, h2, h3⟩ := hBF4_dvd b hb
          have hdiv1 : 315 * p5 * p6 ∣ 315 * p4 * p5 * p6 ^ e6 := by
            have h6d : p6 ∣ p6 ^ e6 := dvd_pow_self p6 (by omega)
            obtain ⟨k, hk⟩ := h6d
            exact ⟨p4 * k, by rw [hk]; ring⟩
          have hlt1 : 315 * p5 * p6 < 315 * p4 * p5 * p6 ^ e6 := by
            have h6le : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
            have h1 : 315 * p5 * p6 ≤ 315 * p5 * p6 ^ e6 := Nat.mul_le_mul_left _ h6le
            have h2 : 1 * (315 * p5 * p6 ^ e6) < p4 * (315 * p5 * p6 ^ e6) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) hp5.pos) (pow_pos hp6.pos e6))
            have h3 : p4 * (315 * p5 * p6 ^ e6) = 315 * p4 * p5 * p6 ^ e6 := by ring
            omega
          exact ⟨dvd_trans h1 hdiv1, lt_trans h2 hlt1, h3⟩
        obtain ⟨D456, hD456_dvd, hcov456⟩ := covered_lift_pow hp4 hD56_dvd hBF4_m56 hcov56 hBF4_mod
          (by omega : p4 * 4100 + 6000 ≤ U56 + 1) (e4 - 1)
        set U456 := p4 ^ (e4 - 1) * U56
        have hU456_big : 9000000000 ≤ U456 := le_trans hU56_big (Nat.le_mul_of_pos_left U56 (pow_pos hp4.pos _))
        -- Lift through p5^(e5 - 1) using BF5 (divisors of 315 * p4 * p6)
        obtain ⟨BF5, hBF5_dvd, hBF5_mod⟩ := bf_mod_cover hp4 hp6 hp5 hp4_311 (by omega) (by omega) hp6_633
          (by omega) hp5_481 (by omega) (by omega)
        have hBF5_m : ∀ b ∈ BF5, b ∣ 315 * p4 * p5 * p6 ^ e6 * p4 ^ (e4 - 1) ∧
            b < 315 * p4 * p5 * p6 ^ e6 * p4 ^ (e4 - 1) ∧ ¬ p5 ∣ b := by
          intro b hb
          obtain ⟨h1, h2, h3⟩ := hBF5_dvd b hb
          have hdiv1 : 315 * p4 * p6 ∣ 315 * p4 * p5 * p6 ^ e6 * p4 ^ (e4 - 1) := by
            obtain ⟨k, hk⟩ := dvd_pow_self p6 (by omega : e6 ≠ 0)
            exact ⟨p5 * k * p4 ^ (e4 - 1), by rw [hk]; ring⟩
          have hlt1 : 315 * p4 * p6 < 315 * p4 * p5 * p6 ^ e6 * p4 ^ (e4 - 1) := by
            have h6le : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
            have h4le : 1 ≤ p4 ^ (e4 - 1) := Nat.one_le_pow _ _ hp4.pos
            have h1 : 315 * p4 * p6 ≤ 315 * p4 * p6 ^ e6 := Nat.mul_le_mul_left _ h6le
            have h2 : 1 * (315 * p4 * p6 ^ e6) < p5 * (315 * p4 * p6 ^ e6) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) hp4.pos) (pow_pos hp6.pos e6))
            have h3 : p5 * (315 * p4 * p6 ^ e6) = 315 * p4 * p5 * p6 ^ e6 := by ring
            have h4 : 315 * p4 * p5 * p6 ^ e6 ≤ 315 * p4 * p5 * p6 ^ e6 * p4 ^ (e4 - 1) :=
              Nat.le_mul_of_pos_right _ h4le
            omega
          exact ⟨dvd_trans h1 hdiv1, lt_trans h2 hlt1, h3⟩
        obtain ⟨D6, hD6_dvd, hcov6⟩ := covered_lift_pow hp5 hD456_dvd hBF5_m hcov456 hBF5_mod
          (by omega : p5 * 4100 + 6000 ≤ U456 + 1) (e5 - 1)
        set w6 := 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6
        set U6 := p5 ^ (e5 - 1) * U456
        have hw6_eq : 315 * p4 * p5 * p6 ^ e6 * p4 ^ (e4 - 1) * p5 ^ (e5 - 1) = w6 := by
          have h4e : p4 * p4 ^ (e4 - 1) = p4 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
          have h5e : p5 * p5 ^ (e5 - 1) = p5 ^ e5 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he5]
          dsimp [w6]
          calc 315 * p4 * p5 * p6 ^ e6 * p4 ^ (e4 - 1) * p5 ^ (e5 - 1)
              = 315 * (p4 * p4 ^ (e4 - 1)) * (p5 * p5 ^ (e5 - 1)) * p6 ^ e6 := by ring
            _ = 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by rw [h4e, h5e]
        rw [hw6_eq] at hD6_dvd
        have hU6_309 : 309 * w6 ≤ 315 * U6 := by
          have h4e : p4 * p4 ^ (e4 - 1) = p4 ^ e4 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he4]
          have h5e : p5 * p5 ^ (e5 - 1) = p5 ^ e5 := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he5]
          have hU6_eq : U6 = p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ e6 * U5 := by dsimp [U6, U456, U56]; ring
          have hw6_eq2 : w6 = 315 * (p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ e6) * (p4 * p5) := by
            dsimp [w6]
            calc 315 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6
                = 315 * (p4 * p4 ^ (e4 - 1)) * (p5 * p5 ^ (e5 - 1)) * p6 ^ e6 := by rw [h4e, h5e]
              _ = 315 * (p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ e6) * (p4 * p5) := by ring
          rw [hU6_eq, hw6_eq2]
          have h1 : 309 * (p4 * p5) ≤ U5 := by rw [← mul_assoc]; exact hU5_ge
          set M := p4 ^ (e4 - 1) * p5 ^ (e5 - 1) * p6 ^ e6
          have h2 : M * (309 * (p4 * p5)) ≤ M * U5 := Nat.mul_le_mul_left M h1
          have h3 : 309 * (315 * M * (p4 * p5)) = 315 * (M * (309 * (p4 * p5))) := by ring
          have h4 : 315 * (M * U5) = 315 * (M * U5) := rfl
          rw [h3]; exact Nat.mul_le_mul_left 315 h2
        have hU6_big : 9000000000 ≤ U6 := le_trans hU456_big (Nat.le_mul_of_pos_left U456 (pow_pos hp5.pos _))
        -- Lift through p7^e7 analytically (3 tiny subcases!)
        have hstep7 : (p7 + 1) * (4100 + 1) ≤ U6 + 3 := by
          by_cases h331 : 331 ≤ p6
          · have hp7_lt : p7 < 8124 := by
              by_contra hge; push Not at hge
              have hlt := ab_tail4 hp4.one_lt hp5.one_lt hp6.one_lt hp7.one_lt
                (by omega : 1 < 311) (by omega : 1 < 313) (by omega : 1 < 331) (by omega : 1 < 8124)
                hp4_311 (by omega) h331 hge hab_raw
              have hbad : ¬ (2 * 315 * (311 - 1) * (313 - 1) * (331 - 1) * (8124 - 1) <
                  624 * 311 * 313 * 331 * 8124) := by decide
              exact hbad hlt
            linarith only [hp7_lt, hU6_big]
          · -- Only primes in [311, 330] are 311, 313, 317 => (p4, p5, p6) = (311, 313, 317)!
            have h_in3 : ∀ p : ℕ, p.Prime → 311 ≤ p → p < 331 → p = 311 ∨ p = 313 ∨ p = 317 := by
              intro p hp h1 h2
              interval_cases p <;> first | (simp; done) | (exfalso; norm_num at hp)
            have h4c := h_in3 p4 hp4 hp4_311 (by omega)
            have h5c := h_in3 p5 hp5 (by omega) (by omega)
            have h6c := h_in3 p6 hp6 (by omega) (by omega)
            have hp4_eq : p4 = 311 := by omega
            have hp5_eq : p5 = 313 := by omega
            have hp6_eq : p6 = 317 := by omega
            by_cases h111 : e4 = 1 ∧ e5 = 1 ∧ e6 = 1
            · obtain ⟨he4_1, he5_1, he6_1⟩ := h111
              have hp7_lt : p7 < 50580 := by
                by_contra hge; push Not at hge
                have hab1 := ab_tail1 (m := w6) (sm := 624 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6)
                  hp7.one_lt (by omega : 1 < 50580) hge hab_raw
                dsimp only [w6] at hab1
                rw [hp4_eq, hp5_eq, hp6_eq, he4_1, he5_1, he6_1] at hab1
                have hbad : ¬ (2 * (315 * 311 ^ 1 * 313 ^ 1 * 317 ^ 1) * (50580 - 1) <
                    624 * powSum 311 1 * powSum 313 1 * powSum 317 1 * 50580) := by decide
                exact hbad hab1
              linarith only [hp7_lt, hU6_big]
            · -- At least one of e4, e5, e6 is >= 2 => w6 >= 315 * 311^2 * 313 * 317 = 3022977617415!
              have hw6_huge : 3022977617415 ≤ w6 := by
                have hcases : 2 ≤ e4 ∨ 2 ≤ e5 ∨ 2 ≤ e6 := by omega
                dsimp [w6]; rw [hp4_eq, hp5_eq, hp6_eq]
                rcases hcases with h | h | h
                · have h4p : 311 ^ 2 ≤ 311 ^ e4 := Nat.pow_le_pow_right (by omega) h
                  have h5p : 313 ≤ 313 ^ e5 := Nat.le_self_pow (by omega) 313
                  have h6p : 317 ≤ 317 ^ e6 := Nat.le_self_pow (by omega) 317
                  exact le_trans (by decide : 3022977617415 ≤ 315 * 311 ^ 2 * 313 * 317)
                    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h4p) h5p) h6p)
                · have h4p : 311 ≤ 311 ^ e4 := Nat.le_self_pow (by omega) 311
                  have h5p : 313 ^ 2 ≤ 313 ^ e5 := Nat.pow_le_pow_right (by omega) h
                  have h6p : 317 ≤ 317 ^ e6 := Nat.le_self_pow (by omega) 317
                  exact le_trans (by decide : 3022977617415 ≤ 315 * 311 * 313 ^ 2 * 317)
                    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h4p) h5p) h6p)
                · have h4p : 311 ≤ 311 ^ e4 := Nat.le_self_pow (by omega) 311
                  have h5p : 313 ≤ 313 ^ e5 := Nat.le_self_pow (by omega) 313
                  have h6p : 317 ^ 2 ≤ 317 ^ e6 := Nat.pow_le_pow_right (by omega) h
                  exact le_trans (by decide : 3022977617415 ≤ 315 * 311 * 313 * 317 ^ 2)
                    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h4p) h5p) h6p)
              have hp7_lt : p7 < 331000000 := by
                by_contra hge; push Not at hge
                have h7p : 331000000 ≤ p7 ^ e7 := le_trans hge (Nat.le_self_pow (by omega) p7)
                have hbig : 3022977617415 * 331000000 ≤ n := by
                  rw [hn_eq]; exact Nat.mul_le_mul hw6_huge h7p
                have hlim_val : LIMIT = 1000000000000000000000 := by decide
                linarith only [hsize', hbig, hlim_val]
              linarith only [hp7_lt, hw6_huge, hU6_309]
        obtain ⟨D7, hD7_dvd, hcov7⟩ := covered_lift_new_prime hp7 hcop7p (by omega : 1 ≤ 4100) hD6_dvd hcov6 hstep7 e7
        rw [← hn_eq] at hD7_dvd
        have hUn_309 : 309 * n ≤ 315 * (p7 ^ e7 * U6) := by
          have h1 : 309 * w6 * p7 ^ e7 ≤ 315 * U6 * p7 ^ e7 := Nat.mul_le_mul_right _ hU6_309
          have h2 : 309 * n = 309 * w6 * p7 ^ e7 := by rw [hn_eq]; dsimp [w6]; ring
          have h3 : 315 * (p7 ^ e7 * U6) = 315 * U6 * p7 ^ e7 := by ring
          omega
        have hE_le : E ≤ p7 ^ e7 * U6 := by omega
        obtain ⟨T, hT, hTs⟩ := hcov7 E hE_ge4100 hE_le
        have hD7_sub : D7 ⊆ n.properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hD7_dvd d hd)
        exact pseudoperfect_of_excess_subset hab_n (hT.trans hD7_sub) hTs
  · simp [hsort] at hlen

end OMA.OddWeird315H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.OddWeird315H1.main


