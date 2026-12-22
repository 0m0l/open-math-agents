import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R1.H2.R1.H1
-- Credit: @para1lel

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R1.H2.R1.H1`:
Every odd primitive abundant `n < 10^21` with `10` distinct prime factors, `3^2 || n`, `5 | n`,
and `¬ 7 | n` is pseudoperfect.

Proof structure:
1. **Global `E % 4 = 2` and `E + 2 * p_8 ≤ σ(M_7)`**:
   If `¬ 4 | σ(n)`, at most one prime in `n.primeFactors \ {3}` has odd exponent, forcing
   `n ≥ 9 * (5*11*13*17*19*23*29*31)^2 * 37 > 10^21`. Hence `4 | σ(n)` and `E = σ(n) - 2*n ≡ 2 (mod 4)`.
   The same bound shows `n / p_8` is not a square, so `2 | σ(n / p_8)` and `E + 2 * p_8 ≤ σ(M_7)`.
2. **Unified `CoversGood` subset-sum lifting and 4-case `p_8` closure**:
   A deficient `u` satisfies `CoversGood u L g` if `u.properDivisors` covers `[L, σ(u) - u - L]`
   and has max gap `< g` in `[0, L]`. By complementation in `u.properDivisors`, this extends to
   max gap `< g` across `[0, σ(u) - u]`, lifting cleanly across prime powers `p^e` whenever
   `g * p ≤ σ(u) - u - 2*L + 1`, and across base prime powers `5^{a-2}`, `p_1^{e_1 - 1}`, `p_2^{e_2 - 1}`
   via residue-class covering. The largest prime `p_8` closes unconditionally via a 4-case argument
   using `4 * (σ(M_7) - M_7) ≥ 3 * M_7`.
3. **Case `a ≥ 2` (`25 | n`)**:
   Abundancy forces `p_1 ≤ 61`. For all 14 primes `p_1 ∈ {11..61}`, kernel bitmask verification
   on `225 * p_1` establishes `CoversGood (225 * p_1) L 2` and covers every `z < L` with `z % 4 = 2`
   and `z ∉ {2, 22}`. Thus `E ∉ {2, 22}` closes immediately. When `E ∈ {2, 22}`, we have
   `¬ 3 | σ(n)`, forcing `a ∈ {2, 4, 6, 8, 10, 12}` and `¬ 5 | σ(n)`, refuted by a kernel-verified
   structural DFS with exact `k^k * m * s^k < LIMIT * D^k` AM-GM pruning.
4. **Case `a = 1` (`5 || n`)**:
   Then `6 | σ(5) | σ(n)`, so `E % 12 = 6` and abundancy forces `p_1 ≤ 41`.
   - `p_1 ∈ {11, 13, 17, 19, 23}`: kernel bitmasks on `45 * p_1` cover all `z % 12 = 6` with zero holes.
   - `p_1 ∈ {29, 31, 37, 41}`: abundancy bounds `p_2` to 14 pairs `(p_1, p_2)`. Kernel bitmasks on
     `45 * p_1 * p_2` cover all `z % 12 = 6` except `E = 42` for `(31, 43)` and `(31, 47)`, which is
     refuted by the same kernel DFS in `mode = 2`.
-/

open scoped BigOperators
open ArithmeticFunction

/- ### Section 1: Arithmetic and `sigma 1` helpers -/

private def LIMIT : ℕ := 10 ^ 21

private lemma sigma_nine : sigma 1 9 = 13 := by decide
private lemma sigma_five : sigma 1 5 = 6 := by decide
private lemma sigma_25 : sigma 1 25 = 31 := by decide
private lemma sigma_45 : sigma 1 45 = 78 := by decide
private lemma sigma_225 : sigma 1 225 = 403 := by decide

private lemma sigma_lt_two_mul_of_deficient {m : ℕ} (hm : m.Deficient) :
    sigma 1 m < 2 * m := by
  have hdef : ∑ i ∈ m.properDivisors, i < m := hm
  have hsum : ∑ i ∈ m.divisors, i = (∑ i ∈ m.properDivisors, i) + m :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 m = ∑ i ∈ m.divisors, i := by simp [sigma_apply]
  omega

private lemma two_mul_lt_sigma_of_abundant {n : ℕ} (hn : n.Abundant) :
    2 * n < sigma 1 n := by
  have hab : n < ∑ i ∈ n.properDivisors, i := hn
  have hsum : ∑ i ∈ n.divisors, i = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 n = ∑ i ∈ n.divisors, i := by simp [sigma_apply]
  omega

private lemma sum_properDivisors_eq {m : ℕ} :
    m.properDivisors.sum id = sigma 1 m - m := by
  have hsum : ∑ i ∈ m.divisors, i = (∑ i ∈ m.properDivisors, i) + m :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 m = ∑ i ∈ m.divisors, i := by simp [sigma_apply]
  change ∑ i ∈ m.properDivisors, i = sigma 1 m - m
  omega

private lemma sigma_prod_prime_pow (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    sigma 1 (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, sigma 1 (p ^ f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haP : a.Prime := hs a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes haP (hsP p hp)).mpr hne).pow (f a) (f p)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih hsP]

private lemma sigma_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  exact sigma_prod_prime_pow m.primeFactors m.factorization
    (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  simp only [pow_zero, pow_succ, Finset.sum_mul, add_comm]

private lemma sigma_prime_pow_ge_add_pred {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e + p ^ (e - 1) ≤ sigma 1 (p ^ e) := by
  have hsig : sigma 1 (p ^ e) = ∑ d ∈ (p ^ e).divisors, d := by simp [sigma_apply]
  rw [hsig]
  have hne : p ^ e ≠ p ^ (e - 1) := by
    have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hsub : ({p ^ e, p ^ (e - 1)} : Finset ℕ) ⊆ (p ^ e).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero e hp.ne_zero⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩
  have hle : ∑ d ∈ ({p ^ e, p ^ (e - 1)} : Finset ℕ), d ≤ ∑ d ∈ (p ^ e).divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hle
  exact hle

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero] at h
  omega

private lemma sigma_prime_pow_ge_add_one {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e + 1 ≤ sigma 1 (p ^ e) := by
  have h := sigma_prime_pow_ge_add_pred hp he
  have h1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
  omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p * p ^ e := by
  induction e with
  | zero =>
    have h1 : sigma 1 (p ^ 0) = 1 := by simp
    have h2 : 2 ≤ p := hp.two_le
    rw [h1, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp e, pow_succ]
    have h2 : 2 ≤ p := hp.two_le
    have hmul : sigma 1 (p ^ e) * p * (p - 1) < p * p ^ e * p := by
      have : sigma 1 (p ^ e) * (p - 1) * p < p * p ^ e * p :=
        Nat.mul_lt_mul_of_pos_right ih hp.pos
      linarith
    have hdiv : p ∣ p * p ^ e * p := dvd_mul_left p _
    have hdiv2 : p ∣ sigma 1 (p ^ e) * p * (p - 1) := ⟨sigma 1 (p ^ e) * (p - 1), by ring⟩
    obtain ⟨a, ha⟩ := hdiv2
    obtain ⟨b, hb⟩ := hdiv
    have hab : a < b := by
      rw [ha, hb] at hmul
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hstep : sigma 1 (p ^ e) * p * (p - 1) + p ≤ p * p ^ e * p := by
      rw [ha, hb]
      have : p * (a + 1) ≤ p * b := Nat.mul_le_mul_left p hab
      linarith
    have heq : (sigma 1 (p ^ e) * p + 1) * (p - 1) =
        sigma 1 (p ^ e) * p * (p - 1) + (p - 1) := by ring
    have hmul_eq : p * (p ^ e * p) = p * p ^ e * p := by ring
    omega

private lemma sigma_prime_pow_mul_pred_le_of_le {p q e : ℕ} (hq : q.Prime) (hpq : p ≤ q)
    (hp2 : 2 ≤ p) :
    sigma 1 (q ^ e) * (p - 1) < p * q ^ e := by
  have hlt := sigma_prime_pow_mul_pred_lt hq e
  have h1 : sigma 1 (q ^ e) * (q - 1) * p < q * q ^ e * p :=
    Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have h2 : (p - 1) * q ≤ (q - 1) * p := by
    have : (p - 1) * q + q = p * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ p); nlinarith
    have : (q - 1) * p + p = p * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ q); nlinarith
    omega
  have h3 : sigma 1 (q ^ e) * (p - 1) * q ≤ sigma 1 (q ^ e) * (q - 1) * p := by
    calc sigma 1 (q ^ e) * (p - 1) * q = sigma 1 (q ^ e) * ((p - 1) * q) := by ring
      _ ≤ sigma 1 (q ^ e) * ((q - 1) * p) := Nat.mul_le_mul_left _ h2
      _ = sigma 1 (q ^ e) * (q - 1) * p := by ring
  have h4 : sigma 1 (q ^ e) * (p - 1) * q < p * q ^ e * q := by linarith
  exact Nat.lt_of_mul_lt_mul_right h4

private lemma two_dvd_sigma_prime_pow_of_odd {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (he_odd : Odd e) : 2 ∣ sigma 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ := he_odd
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by omega, pow_one, sigma_one_prime hp]
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, sigma_prime_pow_succ hp, sigma_prime_pow_succ hp]
    have h2 : (sigma 1 (p ^ (2 * k + 1)) * p + 1) * p + 1 =
        sigma 1 (p ^ (2 * k + 1)) * (p * p) + (p + 1) := by ring
    rw [h2]
    obtain ⟨t, ht⟩ := ih
    obtain ⟨m, rfl⟩ := hp_odd
    refine ⟨t * ((2 * m + 1) * (2 * m + 1)) + (m + 1), ?_⟩
    rw [ht]; ring

private lemma sigma_mul_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    sigma 1 a * b ≤ sigma 1 b * a := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hab
  have h1 : sigma 1 a * b = ∑ d ∈ a.divisors, d * b := by
    rw [sigma_apply, Finset.sum_mul]; simp
  have h2 : sigma 1 b * a = ∑ d ∈ b.divisors, d * a := by
    rw [sigma_apply, Finset.sum_mul]; simp
  obtain ⟨k, rfl⟩ := hab
  have hk : k ≠ 0 := fun hk0 => hb (by simp [hk0])
  rw [h1, h2]
  have hinj : ∀ d₁ ∈ a.divisors, ∀ d₂ ∈ a.divisors, d₁ * k = d₂ * k → d₁ = d₂ :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) h
  have hsub : a.divisors.image (· * k) ⊆ (a * k).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hd_dvd k, hb⟩
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun d => d * a) hsub
  rw [Finset.sum_image hinj] at hsum_le
  have heq : ∑ d ∈ a.divisors, d * (a * k) = ∑ d ∈ a.divisors, d * k * a := by
    refine Finset.sum_congr rfl fun d _ => ?_; ring
  rw [heq]; exact hsum_le

private lemma K_mul_prime_pow_succ {b p k : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
    sigma 1 (b * p ^ (k + 1)) - b * p ^ (k + 1) =
      (sigma 1 (b * p ^ k) - b * p ^ k) * p + sigma 1 b := by
  have hcop1 : Nat.Coprime b (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right k
  have hcop2 : Nat.Coprime b (p ^ (k + 1)) :=
    (hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right (k + 1)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop2,
      isMultiplicative_sigma.map_mul_of_coprime hcop1,
      sigma_prime_pow_succ hp k]
  have hge : b * p ^ k ≤ sigma 1 b * sigma 1 (p ^ k) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · have h1 : b ≤ sigma 1 b := by
        rw [sigma_apply]
        have hm : b ∈ b.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hb0⟩
        simpa using Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hm
      have h2 : p ^ k ≤ sigma 1 (p ^ k) := by
        rw [sigma_apply]
        have hm : p ^ k ∈ (p ^ k).divisors :=
          Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero k hp.ne_zero⟩
        simpa using Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hm
      exact Nat.mul_le_mul h1 h2
  have hmul : (sigma 1 b * sigma 1 (p ^ k) - b * p ^ k) * p + sigma 1 b +
      b * p ^ (k + 1) = sigma 1 b * (sigma 1 (p ^ k) * p + 1) := by
    have hsub : (sigma 1 b * sigma 1 (p ^ k) - b * p ^ k) * p + b * p ^ k * p =
        sigma 1 b * sigma 1 (p ^ k) * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
    have hp1 : b * p ^ (k + 1) = b * p ^ k * p := by rw [pow_succ]; ring
    rw [hp1]
    linarith [hsub]
  omega

private lemma deficient_of_dvd_proper {n m : ℕ} (hprop : ∀ d ∈ n.properDivisors, d.Deficient)
    (hmn : m ∣ n) (hlt : m < n) : m.Deficient :=
  hprop m (Nat.mem_properDivisors.mpr ⟨hmn, hlt⟩)

private lemma four_mul_K_ge_three_mul_of_45_p1 {M p1 : ℕ} (hM0 : M ≠ 0) (hp1 : p1.Prime)
    (hp1_ge : 11 ≤ p1) (hp1_le : p1 ≤ 61) (h45p1 : 45 * p1 ∣ M) :
    3 * M ≤ 4 * (sigma 1 M - M) := by
  have hcop : Nat.Coprime 45 p1 := by
    refine (hp1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have : p1 ≤ 45 := Nat.le_of_dvd (by norm_num) h
    have : p1 = 3 ∨ p1 = 5 := by
      have h1 : p1 ∣ 9 * 5 := by simpa using h
      rcases hp1.dvd_mul.mp h1 with h9 | h5
      · have h3 : p1 ∣ 3 * 3 := by simpa using h9
        rcases hp1.dvd_mul.mp h3 with h3a | h3b <;>
          exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp1 (by norm_num)).mp (by assumption))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp1 (by norm_num)).mp h5)
    omega
  have hsig45p : sigma 1 (45 * p1) = 78 * (p1 + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_45, sigma_one_prime hp1]
  have hle := sigma_mul_le_of_dvd h45p1 hM0
  rw [hsig45p] at hle
  -- 78 * (p1 + 1) * M <= sigma 1 M * (45 * p1)
  -- Need 7 * M <= 4 * sigma 1 M, i.e., 7 * (45 * p1) * M <= 4 * 78 * (p1 + 1) * M
  -- 315 * p1 <= 312 * p1 + 312 <=> 3 * p1 <= 312 <=> p1 <= 104 (true since p1 <= 61!)
  have h7 : 7 * M * (45 * p1) ≤ 4 * sigma 1 M * (45 * p1) := by
    have hcoeff : 7 * (45 * p1) ≤ 4 * (78 * (p1 + 1)) := by omega
    calc 7 * M * (45 * p1) = 7 * (45 * p1) * M := by ring
      _ ≤ 4 * (78 * (p1 + 1)) * M := Nat.mul_le_mul_right M hcoeff
      _ = 4 * (78 * (p1 + 1) * M) := by ring
      _ ≤ 4 * (sigma 1 M * (45 * p1)) := Nat.mul_le_mul_left 4 hle
      _ = 4 * sigma 1 M * (45 * p1) := by ring
  have hpos : 0 < 45 * p1 := by positivity
  have h7M : 7 * M ≤ 4 * sigma 1 M := Nat.le_of_mul_le_mul_right h7 hpos
  omega

/- ### Section 2: Sorted prime list lower bounds & Global `4 | σ(n)` -/

private lemma next_prime_ge_11 {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;> (try norm_num at hp); try omega

private lemma next_prime_ge {a b p : ℕ} (hp : p.Prime) (ha : a < p)
    (hcomp : ∀ k, a < k → k < b → ¬ k.Prime) : b ≤ p := by
  by_contra hlt
  push Not at hlt
  exact hcomp p ha hlt hp

private lemma primes9_lower_bounds {q0 q1 q2 q3 q4 q5 q6 q7 q8 : ℕ}
    (hP : [q0, q1, q2, q3, q4, q5, q6, q7, q8].Pairwise (· < ·))
    (hpr : ∀ q ∈ ([q0, q1, q2, q3, q4, q5, q6, q7, q8] : List ℕ), q.Prime ∧ 5 ≤ q ∧ q ≠ 7) :
    5 ≤ q0 ∧ 11 ≤ q1 ∧ 13 ≤ q2 ∧ 17 ≤ q3 ∧ 19 ≤ q4 ∧
    23 ≤ q5 ∧ 29 ≤ q6 ∧ 31 ≤ q7 ∧ 37 ≤ q8 := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hP
  have h0 := hpr q0 (by simp)
  have h1 := hpr q1 (by simp)
  have h2 := hpr q2 (by simp)
  have h3 := hpr q3 (by simp)
  have h4 := hpr q4 (by simp)
  have h5 := hpr q5 (by simp)
  have h6 := hpr q6 (by simp)
  have h7 := hpr q7 (by simp)
  have h8 := hpr q8 (by simp)
  have g0 : 5 ≤ q0 := h0.2.1
  have g1 : 11 ≤ q1 := next_prime_ge_11 h1.1 (by omega) h1.2.2
  have g2 : 13 ≤ q2 := next_prime_ge (a := 11) (b := 13) h2.1 (by omega) (by
    intro k hk1 hk2; interval_cases k; norm_num)
  have g3 : 17 ≤ q3 := next_prime_ge (a := 13) (b := 17) h3.1 (by omega) (by
    intro k hk1 hk2; interval_cases k <;> norm_num)
  have g4 : 19 ≤ q4 := next_prime_ge (a := 17) (b := 19) h4.1 (by omega) (by
    intro k hk1 hk2; interval_cases k; norm_num)
  have g5 : 23 ≤ q5 := next_prime_ge (a := 19) (b := 23) h5.1 (by omega) (by
    intro k hk1 hk2; interval_cases k <;> norm_num)
  have g6 : 29 ≤ q6 := next_prime_ge (a := 23) (b := 29) h6.1 (by omega) (by
    intro k hk1 hk2; interval_cases k <;> norm_num)
  have g7 : 31 ≤ q7 := next_prime_ge (a := 29) (b := 31) h7.1 (by omega) (by
    intro k hk1 hk2; interval_cases k; norm_num)
  have g8 : 37 ≤ q8 := next_prime_ge (a := 31) (b := 37) h8.1 (by omega) (by
    intro k hk1 hk2; interval_cases k <;> norm_num)
  exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩

private lemma finset_prod_eq_list_prod (T : Finset ℕ) (f : ℕ → ℕ) :
    ∏ p ∈ T, f p = ((T.sort (· ≤ ·)).map f).prod := by
  have hnd : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  have htf : (T.sort (· ≤ ·)).toFinset = T := by ext x; simp
  calc ∏ p ∈ T, f p = ∏ p ∈ (T.sort (· ≤ ·)).toFinset, f p := by rw [htf]
    _ = ((T.sort (· ≤ ·)).map f).prod := List.prod_toFinset f hnd

private lemma nine_primes_sq_bound {n : ℕ} (hn_lt : n < 10 ^ 21) (hn0 : n ≠ 0)
    (hodd : Odd n) (hcard : n.primeFactors.card = 10) (hv3 : n.factorization 3 = 2)
    (hnot7 : ¬ 7 ∣ n)
    (hsq : ∃ qstar ∈ n.primeFactors.erase 3,
      ∀ q ∈ n.primeFactors.erase 3, q ≠ qstar → 2 ≤ n.factorization q) : False := by
  have h3_mem : 3 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by norm_num, (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mpr (by omega), hn0⟩
  set T := n.primeFactors.erase 3 with hT_def
  have hT_card : T.card = 9 := by
    rw [hT_def, Finset.card_erase_of_mem h3_mem, hcard]
  have hL_len : (T.sort (· ≤ ·)).length = 9 := by
    rw [Finset.length_sort, hT_card]
  have hL_nd : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  have hL_sorted : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hL_lt : (T.sort (· ≤ ·)).Pairwise (· < ·) := by
    have h1 := List.pairwise_and_iff.mpr ⟨hL_sorted, hL_nd⟩
    exact h1.imp (fun h => lt_of_le_of_ne h.1 h.2)
  rcases hL_eq : T.sort (· ≤ ·) with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | ⟨q8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [hL_eq, List.length_nil, List.length_cons] at hL_len <;> try omega
  rw [hL_eq] at hL_lt
  have hT_pr : ∀ q ∈ ([q0, q1, q2, q3, q4, q5, q6, q7, q8] : List ℕ), q.Prime ∧ 5 ≤ q ∧ q ≠ 7 := by
    intro q hq
    have hqT : q ∈ T := by rw [← Finset.mem_sort (r := (· ≤ ·)), hL_eq]; exact hq
    have hq_pf : q ∈ n.primeFactors := (Finset.mem_erase.mp hqT).2
    have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hqT).1
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_pf
    have hq_ne2 : q ≠ 2 := by
      intro h2; subst h2
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hq_dvd; omega
    have hq_ne7 : q ≠ 7 := fun h7 => hnot7 (h7 ▸ hq_dvd)
    have hq_ge5 : 5 ≤ q := by
      have := hqP.two_le
      by_contra hlt; push Not at hlt
      interval_cases q <;> (try norm_num at hqP) <;> omega
    exact ⟨hqP, hq_ge5, hq_ne7⟩
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := primes9_lower_bounds hL_lt hT_pr
  obtain ⟨qstar, hqs_mem, hqs_all⟩ := hsq
  have hn_eq : n = 9 * ∏ q ∈ T, q ^ n.factorization q := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    simp only [Finsupp.prod, Nat.support_factorization] at hprod
    rw [← Finset.mul_prod_erase n.primeFactors _ h3_mem, hv3] at hprod
    simpa [hT_def] using hprod.symm
  have hqs_le_q8 : qstar ≤ q8 := by
    have hmem : qstar ∈ ([q0, q1, q2, q3, q4, q5, q6, q7, q8] : List ℕ) := by
      rw [← hL_eq, Finset.mem_sort]; exact hqs_mem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hL_lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hprod_le : (∏ q ∈ T, q) ^ 2 ≤ qstar * ∏ q ∈ T, q ^ n.factorization q := by
    rw [← Finset.mul_prod_erase T (fun q => q ^ n.factorization q) hqs_mem]
    rw [← Finset.mul_prod_erase T (fun q => q) hqs_mem]
    have hqs_pos : 1 ≤ n.factorization qstar := by
      have hpf := (Finset.mem_erase.mp hqs_mem).2
      exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpf) hn0
        (Nat.dvd_of_mem_primeFactors hpf)
    have hqs_sq : qstar ^ 2 ≤ qstar * qstar ^ n.factorization qstar := by
      calc qstar ^ 2 = qstar * qstar ^ 1 := by ring
        _ ≤ qstar * qstar ^ n.factorization qstar :=
          Nat.mul_le_mul_left qstar (Nat.pow_le_pow_right (hT_pr qstar (by rw [← hL_eq, Finset.mem_sort]; exact hqs_mem)).1.pos hqs_pos)
    have hrest : (∏ q ∈ T.erase qstar, q) ^ 2 ≤ ∏ q ∈ T.erase qstar, q ^ n.factorization q := by
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod' fun q hq => ?_
      have hqT : q ∈ T := (Finset.mem_erase.mp hq).2
      have hqne : q ≠ qstar := (Finset.mem_erase.mp hq).1
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hqT).2).pos
        (hqs_all q hqT hqne)
    calc (qstar * ∏ q ∈ T.erase qstar, q) ^ 2
        = qstar ^ 2 * (∏ q ∈ T.erase qstar, q) ^ 2 := by ring
      _ ≤ (qstar * qstar ^ n.factorization qstar) * ∏ q ∈ T.erase qstar, q ^ n.factorization q :=
          Nat.mul_le_mul hqs_sq hrest
      _ = qstar * (qstar ^ n.factorization qstar * ∏ q ∈ T.erase qstar, q ^ n.factorization q) := by ring
  have hT_prod : ∏ q ∈ T, q = q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 := by
    rw [finset_prod_eq_list_prod, hL_eq]; simp [mul_assoc]
  have hq8_mul : 9 * (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) ^ 2 * q8 * q8 ≤ q8 * n := by
    calc 9 * (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) ^ 2 * q8 * q8
        = 9 * (∏ q ∈ T, q) ^ 2 := by rw [hT_prod]; ring
      _ ≤ 9 * (qstar * ∏ q ∈ T, q ^ n.factorization q) := Nat.mul_le_mul_left 9 hprod_le
      _ = qstar * (9 * ∏ q ∈ T, q ^ n.factorization q) := by ring
      _ = qstar * n := by rw [← hn_eq]
      _ ≤ q8 * n := Nat.mul_le_mul_right n hqs_le_q8
  have hn_ge : 9 * (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) ^ 2 * q8 ≤ n := by
    have hq8_pos : 0 < q8 := by omega
    have : q8 * (9 * (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) ^ 2 * q8) ≤ q8 * n := by
      linarith [hq8_mul]
    exact Nat.le_of_mul_le_mul_left this hq8_pos
  have hprod8_ge : 5 * 11 * 13 * 17 * 19 * 23 * 29 * 31 ≤ q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7 := by
    have h01 : 5 * 11 ≤ q0 * q1 := Nat.mul_le_mul g0 g1
    have h23 : 13 * 17 ≤ q2 * q3 := Nat.mul_le_mul g2 g3
    have h45 : 19 * 23 ≤ q4 * q5 := Nat.mul_le_mul g4 g5
    have h67 : 29 * 31 ≤ q6 * q7 := Nat.mul_le_mul g6 g7
    have h03 : (5 * 11) * (13 * 17) ≤ (q0 * q1) * (q2 * q3) := Nat.mul_le_mul h01 h23
    have h47 : (19 * 23) * (29 * 31) ≤ (q4 * q5) * (q6 * q7) := Nat.mul_le_mul h45 h67
    have hall := Nat.mul_le_mul h03 h47
    linarith [hall]
  have hsq_ge : (5 * 11 * 13 * 17 * 19 * 23 * 29 * 31) ^ 2 ≤
      (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) ^ 2 := Nat.pow_le_pow_left hprod8_ge 2
  have hbig : 9 * (5 * 11 * 13 * 17 * 19 * 23 * 29 * 31) ^ 2 * 37 ≤ n := by
    calc 9 * (5 * 11 * 13 * 17 * 19 * 23 * 29 * 31) ^ 2 * 37
        ≤ 9 * (q0 * q1 * q2 * q3 * q4 * q5 * q6 * q7) ^ 2 * q8 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 9 hsq_ge) g8
      _ ≤ n := hn_ge
  have hgt : 10 ^ 21 < 9 * (5 * 11 * 13 * 17 * 19 * 23 * 29 * 31) ^ 2 * 37 := by norm_num
  clear * - hn_lt hbig hgt; omega

private lemma four_dvd_sigma_of_hyps {n : ℕ} (hn_lt : n < 10 ^ 21) (hn0 : n ≠ 0)
    (hodd : Odd n) (hcard : n.primeFactors.card = 10) (hv3 : n.factorization 3 = 2)
    (hnot7 : ¬ 7 ∣ n) : 4 ∣ sigma 1 n := by
  by_contra hnot4
  set T := n.primeFactors.erase 3 with hT_def
  have h3_mem : 3 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by norm_num, (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mpr (by omega), hn0⟩
  have hT_nonempty : T.Nonempty := by
    have : T.card = 9 := by rw [hT_def, Finset.card_erase_of_mem h3_mem, hcard]
    exact Finset.card_pos.mp (by omega)
  have h_at_most_one : ∀ q1 ∈ T, ∀ q2 ∈ T, q1 ≠ q2 →
      Odd (n.factorization q1) → Odd (n.factorization q2) → False := by
    intro q1 hq1 q2 hq2 hne ho1 ho2
    have hq1_pf := (Finset.mem_erase.mp hq1).2
    have hq2_pf := (Finset.mem_erase.mp hq2).2
    have hp1 := Nat.prime_of_mem_primeFactors hq1_pf
    have hp2 := Nat.prime_of_mem_primeFactors hq2_pf
    have hodd_p : ∀ q ∈ n.primeFactors, Odd q := by
      intro q hq
      have hqP := Nat.prime_of_mem_primeFactors hq
      have hq_ne2 : q ≠ 2 := by
        intro h2; subst h2
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hq; omega
      exact hqP.odd_of_ne_two hq_ne2
    have hd1 : 2 ∣ sigma 1 (q1 ^ n.factorization q1) :=
      two_dvd_sigma_prime_pow_of_odd hp1 (hodd_p q1 hq1_pf) ho1
    have hd2 : 2 ∣ sigma 1 (q2 ^ n.factorization q2) :=
      two_dvd_sigma_prime_pow_of_odd hp2 (hodd_p q2 hq2_pf) ho2
    have hsig : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) :=
      sigma_eq_prod_primeFactors hn0
    have hmem2 : q2 ∈ n.primeFactors.erase q1 := Finset.mem_erase.mpr ⟨hne.symm, hq2_pf⟩
    rw [← Finset.mul_prod_erase n.primeFactors _ hq1_pf,
        ← Finset.mul_prod_erase (n.primeFactors.erase q1) _ hmem2] at hsig
    have h4 : 4 ∣ sigma 1 (q1 ^ n.factorization q1) * sigma 1 (q2 ^ n.factorization q2) := by
      obtain ⟨a, ha⟩ := hd1; obtain ⟨b, hb⟩ := hd2
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    exact hnot4 (hsig ▸ (by
      have : sigma 1 (q1 ^ n.factorization q1) * (sigma 1 (q2 ^ n.factorization q2) *
          ∏ x ∈ (n.primeFactors.erase q1).erase q2, sigma 1 (x ^ n.factorization x)) =
          (sigma 1 (q1 ^ n.factorization q1) * sigma 1 (q2 ^ n.factorization q2)) *
          ∏ x ∈ (n.primeFactors.erase q1).erase q2, sigma 1 (x ^ n.factorization x) := by ring
      rw [this]; exact dvd_mul_of_dvd_left h4 _))
  by_cases hex : ∃ qstar ∈ T, Odd (n.factorization qstar)
  · obtain ⟨qstar, hqs_mem, hqs_odd⟩ := hex
    refine nine_primes_sq_bound hn_lt hn0 hodd hcard hv3 hnot7 ⟨qstar, hqs_mem, fun q hq hne => ?_⟩
    have heven : Even (n.factorization q) := by
      rw [← Nat.not_odd_iff_even]
      intro hq_odd
      exact h_at_most_one qstar hqs_mem q hq hne.symm hqs_odd hq_odd
    have hpos : 1 ≤ n.factorization q := by
      have hpf := (Finset.mem_erase.mp hq).2
      exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpf) hn0
        (Nat.dvd_of_mem_primeFactors hpf)
    obtain ⟨k, hk⟩ := heven; omega
  · push Not at hex
    obtain ⟨qstar, hqs_mem⟩ := hT_nonempty
    refine nine_primes_sq_bound hn_lt hn0 hodd hcard hv3 hnot7 ⟨qstar, hqs_mem, fun q hq _ => ?_⟩
    have heven : Even (n.factorization q) := Nat.not_odd_iff_even.mp (hex q hq)
    have hpos : 1 ≤ n.factorization q := by
      have hpf := (Finset.mem_erase.mp hq).2
      exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpf) hn0
        (Nat.dvd_of_mem_primeFactors hpf)
    obtain ⟨k, hk⟩ := heven; omega

private lemma two_dvd_sigma_div_pmax {n pmax : ℕ} (hn_lt : n < 10 ^ 21) (hn0 : n ≠ 0)
    (hodd : Odd n) (hcard : n.primeFactors.card = 10) (hv3 : n.factorization 3 = 2)
    (hnot7 : ¬ 7 ∣ n) (hpmax_mem : pmax ∈ n.primeFactors.erase 3) :
    2 ∣ sigma 1 (n / pmax) := by
  have hpmax_pf : pmax ∈ n.primeFactors := (Finset.mem_erase.mp hpmax_mem).2
  have hpmax_P : pmax.Prime := Nat.prime_of_mem_primeFactors hpmax_pf
  have hpmax_dvd : pmax ∣ n := Nat.dvd_of_mem_primeFactors hpmax_pf
  have hdiv0 : n / pmax ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hpmax_P.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpmax_dvd⟩
  by_contra hnot2
  refine nine_primes_sq_bound hn_lt hn0 hodd hcard hv3 hnot7 ⟨pmax, hpmax_mem, fun q hq hne => ?_⟩
  have hq_pf : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_pos : 1 ≤ n.factorization q :=
    hqP.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq_pf)
  have hq_fac_eq : (n / pmax).factorization q = n.factorization q := by
    rw [Nat.factorization_div hpmax_dvd]
    simp [hpmax_P.factorization, hne]
  have hq_odd_p : Odd q := hqP.odd_of_ne_two (by
    intro h2; subst h2; obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hq_pf; omega)
  have hq_mem_div : q ∈ (n / pmax).primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hqP, ?_, hdiv0⟩
    exact (hqP.dvd_iff_one_le_factorization hdiv0).mpr (by rw [hq_fac_eq]; omega)
  have hsig_div := sigma_eq_prod_primeFactors hdiv0
  have hdvd_sig : sigma 1 (q ^ (n / pmax).factorization q) ∣ sigma 1 (n / pmax) := by
    rw [hsig_div]; exact Finset.dvd_prod_of_mem _ hq_mem_div
  have hnot_odd : ¬ Odd (n.factorization q) := by
    intro hodd_e
    rw [← hq_fac_eq] at hodd_e
    exact hnot2 ((two_dvd_sigma_prime_pow_of_odd hqP hq_odd_p hodd_e).trans hdvd_sig)
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot_odd
  omega

/- ### Section 3: Subset-sum bitmasks, `CoversGood`, and Universal `p_8` Closure -/

private def SubSum (D : Finset ℕ) (z : ℕ) : Prop :=
  ∃ T ⊆ D, T.sum id = z

private lemma subSum_mono {D1 D2 : Finset ℕ} {z : ℕ} (hsub : D1 ⊆ D2) (h : SubSum D1 z) :
    SubSum D2 z := by
  obtain ⟨T, hT, hsum⟩ := h
  exact ⟨T, hT.trans hsub, hsum⟩

private lemma subSum_complement {D : Finset ℕ} {z : ℕ} (h : SubSum D z) :
    SubSum D (D.sum id - z) := by
  obtain ⟨T, hT, hsum⟩ := h
  refine ⟨D \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (D \ T).sum id + T.sum id = D.sum id := Finset.sum_sdiff hT
  rw [hsum] at hadd
  omega

private lemma subSum_zero (D : Finset ℕ) : SubSum D 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma subSum_self (D : Finset ℕ) : SubSum D (D.sum id) :=
  ⟨D, Finset.Subset.refl _, rfl⟩

private def CoversGood (u L g : ℕ) : Prop :=
  1 ≤ g ∧
  (∀ z, L ≤ z → z ≤ sigma 1 u - u - L → SubSum u.properDivisors z) ∧
  (∀ k, k ≤ L → ∃ j < g, j ≤ k ∧ SubSum u.properDivisors (k - j))

private lemma coversGood_gap_all {u L g : ℕ} (hc : CoversGood u L g)
    (h2L : 2 * L ≤ sigma 1 u - u) (hgL : g ≤ L) :
    ∀ k ≤ sigma 1 u - u, ∃ j < g, j ≤ k ∧ SubSum u.properDivisors (k - j) := by
  obtain ⟨hg1, hmid, hlow⟩ := hc
  set K := sigma 1 u - u
  intro k hk
  by_cases hkL : k ≤ L
  · exact hlow k hkL
  · by_cases hkKL : k ≤ K - L
    · exact ⟨0, by omega, Nat.zero_le k, by simpa using hmid k (by omega) hkKL⟩
    · set m := K - k
      have hm_lt : m < L := by omega
      by_cases hmg : m + g - 1 ≤ L
      · obtain ⟨j', hj'g, hj'le, hsum⟩ := hlow (m + g - 1) hmg
        refine ⟨g - 1 - j', by omega, by omega, ?_⟩
        have hcomp := subSum_complement hsum
        rw [sum_properDivisors_eq] at hcomp
        have heq : K - (m + g - 1 - j') = k - (g - 1 - j') := by omega
        rwa [heq] at hcomp
      · refine ⟨L - m, by omega, by omega, ?_⟩
        have hcomp := subSum_complement (hmid L le_rfl (by omega))
        rw [sum_properDivisors_eq] at hcomp
        have heq : K - L = k - (L - m) := by omega
        rwa [heq] at hcomp

private lemma sum_image_mul {p : ℕ} (hp : 0 < p) (T : Finset ℕ) :
    (T.image (p * ·)).sum id = p * T.sum id := by
  have hinj : Function.Injective (fun d : ℕ => p * d) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hp h
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  change ∑ d ∈ T, p * d = p * ∑ d ∈ T, d
  rw [← Finset.mul_sum]

private lemma image_mul_subset_properDivisors {v p : ℕ} (hp : 0 < p)
    {T : Finset ℕ} (hT : T ⊆ v.properDivisors) :
    T.image (p * ·) ⊆ (v * p).properDivisors := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp (hT hd)
  refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
  · have : p * d ∣ p * v := Nat.mul_dvd_mul_left p hdv
    simpa [mul_comm] using this
  · calc p * d < p * v := Nat.mul_lt_mul_of_pos_left hlt hp
      _ = v * p := mul_comm p v

private lemma properDivisors_subset_mul {u q : ℕ} (hq : 0 < q) :
    u.properDivisors ⊆ (u * q).properDivisors := by
  intro x hx
  obtain ⟨hxu, hlt⟩ := Nat.mem_properDivisors.mp hx
  refine Nat.mem_properDivisors.mpr ⟨hxu.trans (dvd_mul_right u q), ?_⟩
  calc x < u := hlt
    _ = u * 1 := (mul_one u).symm
    _ ≤ u * q := Nat.mul_le_mul_left u hq

private lemma divisors_subset_properDivisors_mul {b k : ℕ} (hb : 0 < b) (hk : 1 < k) :
    b.divisors ⊆ (b * k).properDivisors := by
  intro x hx
  obtain ⟨hxb, _⟩ := Nat.mem_divisors.mp hx
  refine Nat.mem_properDivisors.mpr ⟨hxb.trans (dvd_mul_right b k), ?_⟩
  calc x ≤ b := Nat.le_of_dvd hb hxb
    _ = b * 1 := (mul_one b).symm
    _ < b * k := Nat.mul_lt_mul_of_pos_left hk hb

private lemma disjoint_image_mul_of_not_dvd {p b : ℕ} (hpb : ¬ p ∣ b)
    (T1 : Finset ℕ) {T2 : Finset ℕ} (hT2 : T2 ⊆ b.divisors) :
    Disjoint (T1.image (p * ·)) T2 := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨hxb, _⟩ := Nat.mem_divisors.mp (hT2 hx2)
  exact hpb ((dvd_mul_right p d).trans hxb)

private lemma coversGood_step_one {u v p L g : ℕ} (hp : p.Prime) (hv0 : 0 < v)
    (hpu : ¬ p ∣ u) (huv : u ∣ v)
    (hcu : CoversGood u L g) (hcv : CoversGood v L g)
    (h2Lu : 2 * L ≤ sigma 1 u - u) (h2Lv : 2 * L ≤ sigma 1 v - v) (hgL : g ≤ L)
    (hgp : g * p ≤ sigma 1 u - u - 2 * L + 1) :
    ∀ z, L ≤ z → z ≤ (sigma 1 v - v) * p + (sigma 1 u - u) - L →
      SubSum (v * p).properDivisors z := by
  set Ku := sigma 1 u - u
  set Kv := sigma 1 v - v
  intro z hzL hzR
  have hu_sub_v : u.properDivisors ⊆ v.properDivisors := by
    obtain ⟨k, rfl⟩ := huv
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp at hv0
      · exact hk0
    exact properDivisors_subset_mul hk
  have hu_sub_vp : u.properDivisors ⊆ (v * p).properDivisors :=
    hu_sub_v.trans (properDivisors_subset_mul hp.pos)
  by_cases hz1 : z ≤ Ku - L
  · exact subSum_mono hu_sub_vp (hcu.2.1 z hzL hz1)
  · by_cases hz2 : Kv * p + L ≤ z
    · have hsL : L ≤ z - Kv * p := by omega
      have hsR : z - Kv * p ≤ Ku - L := by omega
      obtain ⟨T2, hT2, hsum2⟩ := hcu.2.1 (z - Kv * p) hsL hsR
      have hT1_sub : v.properDivisors.image (p * ·) ⊆ (v * p).properDivisors :=
        image_mul_subset_properDivisors hp.pos (Finset.Subset.refl _)
      have hT2_div : T2 ⊆ u.divisors := hT2.trans Nat.properDivisors_subset_divisors
      have hdisj := disjoint_image_mul_of_not_dvd hpu v.properDivisors hT2_div
      refine ⟨v.properDivisors.image (p * ·) ∪ T2,
        Finset.union_subset hT1_sub (hT2.trans hu_sub_vp), ?_⟩
      rw [Finset.sum_union hdisj, sum_image_mul hp.pos, sum_properDivisors_eq, hsum2]
      have hcomm : p * (sigma 1 v - v) = Kv * p := mul_comm p Kv
      rw [hcomm]; omega
    · set q := (z - L) / p
      set r := (z - L) % p
      have hqr : p * q + r = z - L := Nat.div_add_mod (z - L) p
      have hr_lt : r < p := Nat.mod_lt (z - L) hp.pos
      have hq_le : q ≤ Kv := by
        have h1 : p * q < p * (Kv + 1) := by
          have : z - L < Kv * p := by omega
          have : p * q ≤ z - L := by omega
          nlinarith
        have h2 : q < Kv + 1 := Nat.lt_of_mul_lt_mul_left h1
        omega
      obtain ⟨j, hjg, hjq, ⟨T1, hT1, hsum1⟩⟩ := coversGood_gap_all hcv h2Lv hgL q hq_le
      set s := L + r + j * p
      have hs_eq : p * (q - j) + s = z := by
        have h1 : p * (q - j) + p * j = p * q := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hjq]
        have h2 : j * p = p * j := mul_comm j p
        omega
      have hsL : L ≤ s := by omega
      have hsR : s ≤ Ku - L := by
        have hjp : (j + 1) * p ≤ g * p := Nat.mul_le_mul_right p hjg
        have : j * p + p = (j + 1) * p := by ring
        omega
      obtain ⟨T2, hT2, hsum2⟩ := hcu.2.1 s hsL hsR
      have hT1_sub : T1.image (p * ·) ⊆ (v * p).properDivisors :=
        image_mul_subset_properDivisors hp.pos hT1
      have hT2_div : T2 ⊆ u.divisors := hT2.trans Nat.properDivisors_subset_divisors
      have hdisj := disjoint_image_mul_of_not_dvd hpu T1 hT2_div
      refine ⟨T1.image (p * ·) ∪ T2,
        Finset.union_subset hT1_sub (hT2.trans hu_sub_vp), ?_⟩
      rw [Finset.sum_union hdisj, sum_image_mul hp.pos, hsum1, hsum2]
      exact hs_eq

private lemma coversGood_mul_prime_pow {u p e L g : ℕ} (hp : p.Prime) (hu0 : 0 < u)
    (hpu : ¬ p ∣ u) (hcu : CoversGood u L g)
    (h2Lu : 2 * L ≤ sigma 1 u - u) (hgL : g ≤ L)
    (hgp : g * p ≤ sigma 1 u - u - 2 * L + 1)
    (hu_comp : u + 2 * L ≤ (sigma 1 u - u) * p + (sigma 1 u - u)) :
    CoversGood (u * p ^ e) L g := by
  induction e with
  | zero => simpa using hcu
  | succ e ih =>
    have hpow_eq : u * p ^ (e + 1) = (u * p ^ e) * p := by rw [pow_succ]; ring
    rw [hpow_eq]
    set v := u * p ^ e
    have hv0 : 0 < v := Nat.mul_pos hu0 (pow_pos hp.pos e)
    have hKu_le_Kv : sigma 1 u - u ≤ sigma 1 v - v := by
      have hsub := properDivisors_subset_mul (u := u) (q := p ^ e) (pow_pos hp.pos e)
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
      exact hle
    have h2Lv : 2 * L ≤ sigma 1 v - v := le_trans h2Lu hKu_le_Kv
    have hstep := coversGood_step_one hp hv0 hpu (dvd_mul_right u (p ^ e))
      hcu ih h2Lu h2Lv hgL hgp
    have hK_eq : sigma 1 (v * p) - v * p = (sigma 1 v - v) * p + sigma 1 u := by
      have := K_mul_prime_pow_succ (b := u) (p := p) (k := e) hp hpu
      rwa [show u * p ^ (e + 1) = v * p by rw [pow_succ]; ring] at this
    refine ⟨hcu.1, ?_, ?_⟩
    · intro z hzL hzR
      by_cases hzmid : z ≤ (sigma 1 v - v) * p + (sigma 1 u - u) - L
      · exact hstep z hzL hzmid
      · have hw_ge : L ≤ (sigma 1 (v * p) - v * p) - z := by omega
        have hsig_u : u ≤ sigma 1 u := by
          rw [sigma_apply]
          have hm : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hu0⟩
          simpa using Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hm
        have hw_le : (sigma 1 (v * p) - v * p) - z ≤ (sigma 1 v - v) * p + (sigma 1 u - u) - L := by
          have h1 : (sigma 1 (v * p) - v * p) - z ≤ sigma 1 u - (sigma 1 u - u) + L := by omega
          have h2 : sigma 1 u - (sigma 1 u - u) = u := by omega
          have h3 : (sigma 1 u - u) * p ≤ (sigma 1 v - v) * p := Nat.mul_le_mul_right p hKu_le_Kv
          omega
        have hcomp := subSum_complement (hstep ((sigma 1 (v * p) - v * p) - z) hw_ge hw_le)
        rw [sum_properDivisors_eq] at hcomp
        have heq : sigma 1 (v * p) - v * p - (sigma 1 (v * p) - v * p - z) = z := by omega
        rwa [heq] at hcomp
    · intro k hk
      obtain ⟨j, hjg, hjk, hsum⟩ := ih.2.2 k hk
      exact ⟨j, hjg, hjk, subSum_mono (properDivisors_subset_mul hp.pos) hsum⟩

private lemma coversGood_mul_base_pow {b p k0 e L g B : ℕ} (hp : p.Prime) (hb0 : 0 < b)
    (hpb : ¬ p ∣ b)
    (hc0 : CoversGood (b * p ^ k0) L g)
    (hres : ∀ r < p, ∃ s ≤ B, s % p = r ∧ SubSum b.divisors s)
    (hoverlap : p * L + B ≤ sigma 1 (b * p ^ k0) - b * p ^ k0 - L)
    (hcomp_bound : sigma 1 b + p * L ≤ (sigma 1 (b * p ^ k0) - b * p ^ k0 - L) * p) :
    CoversGood (b * p ^ (k0 + e)) L g := by
  induction e with
  | zero => simpa using hc0
  | succ e ih =>
    have hpow_eq : b * p ^ (k0 + (e + 1)) = (b * p ^ (k0 + e)) * p := by
      rw [show k0 + (e + 1) = (k0 + e) + 1 by omega, pow_succ]; ring
    rw [hpow_eq]
    set v := b * p ^ (k0 + e)
    have hK0_le_Kv : sigma 1 (b * p ^ k0) - b * p ^ k0 ≤ sigma 1 v - v := by
      have hvd : b * p ^ k0 * p ^ e = v := by simp only [v, pow_add]; ring
      have hsub := properDivisors_subset_mul (u := b * p ^ k0) (q := p ^ e) (pow_pos hp.pos e)
      rw [hvd] at hsub
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
      exact hle
    have hK_eq : sigma 1 (v * p) - v * p = (sigma 1 v - v) * p + sigma 1 b := by
      have := K_mul_prime_pow_succ (b := b) (p := p) (k := k0 + e) hp hpb
      rwa [show b * p ^ (k0 + e + 1) = v * p by rw [pow_succ]; ring] at this
    have hb_sub_vp : b.divisors ⊆ (v * p).properDivisors := by
      have h1 : b * (p ^ (k0 + e) * p) = v * p := by ring
      rw [← h1]
      refine divisors_subset_properDivisors_mul hb0 ?_
      have h2 : 2 ≤ p := hp.two_le
      have h3 : 1 ≤ p ^ (k0 + e) := Nat.one_le_pow _ _ hp.pos
      nlinarith
    have hstep : ∀ z, L ≤ z → z ≤ (sigma 1 v - v - L) * p → SubSum (v * p).properDivisors z := by
      intro z hzL hzR
      by_cases hz1 : z ≤ sigma 1 v - v - L
      · exact subSum_mono (properDivisors_subset_mul hp.pos) (ih.2.1 z hzL hz1)
      · obtain ⟨s, hsB, hsmod, ⟨T2, hT2, hsum2⟩⟩ := hres (z % p) (Nat.mod_lt z hp.pos)
        have hzs : s ≤ z := by
          have : B ≤ sigma 1 v - v - L := by omega
          omega
        have hdvd_p : p ∣ (z - s) := (Nat.modEq_iff_dvd' hzs).mp hsmod
        set q := (z - s) / p
        have hqp : p * q + s = z := by
          rw [Nat.mul_div_cancel' hdvd_p, Nat.sub_add_cancel hzs]
        have hqL : L ≤ q := by
          have h1 : p * L + s ≤ sigma 1 v - v - L := by omega
          have h2 : p * L ≤ p * q := by omega
          exact Nat.le_of_mul_le_mul_left h2 hp.pos
        have hqR : q ≤ sigma 1 v - v - L := by
          have h1 : p * q ≤ p * (sigma 1 v - v - L) := by
            have h2 : p * q ≤ z := by omega
            have h3 : (sigma 1 v - v - L) * p = p * (sigma 1 v - v - L) := mul_comm _ _
            omega
          exact Nat.le_of_mul_le_mul_left h1 hp.pos
        obtain ⟨T1, hT1, hsum1⟩ := ih.2.1 q hqL hqR
        have hT1_sub : T1.image (p * ·) ⊆ (v * p).properDivisors :=
          image_mul_subset_properDivisors hp.pos hT1
        have hdisj := disjoint_image_mul_of_not_dvd hpb T1 hT2
        refine ⟨T1.image (p * ·) ∪ T2,
          Finset.union_subset hT1_sub (hT2.trans hb_sub_vp), ?_⟩
        rw [Finset.sum_union hdisj, sum_image_mul hp.pos, hsum1, hsum2]
        exact hqp
    refine ⟨hc0.1, ?_, ?_⟩
    · intro z hzL hzR
      by_cases hzmid : z ≤ (sigma 1 v - v - L) * p
      · exact hstep z hzL hzmid
      · have hw_ge : L ≤ (sigma 1 (v * p) - v * p) - z := by omega
        have hw_le : (sigma 1 (v * p) - v * p) - z ≤ (sigma 1 v - v - L) * p := by
          have hL_le_Kv : L ≤ sigma 1 v - v := by
            have h1 : p * L ≤ sigma 1 v - v - L := by omega
            have h2 : 1 * L ≤ p * L := Nat.mul_le_mul_right L hp.pos
            omega
          have hsub_mul : (sigma 1 v - v - L) * p + L * p = (sigma 1 v - v) * p := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hL_le_Kv]
          have h2 : (sigma 1 (b * p ^ k0) - b * p ^ k0 - L) * p ≤ (sigma 1 v - v - L) * p :=
            Nat.mul_le_mul_right p (Nat.sub_le_sub_right hK0_le_Kv L)
          have hLp : L * p = p * L := mul_comm L p
          omega
        have hcomp := subSum_complement (hstep ((sigma 1 (v * p) - v * p) - z) hw_ge hw_le)
        rw [sum_properDivisors_eq] at hcomp
        have heq : sigma 1 (v * p) - v * p - (sigma 1 (v * p) - v * p - z) = z := by omega
        rwa [heq] at hcomp
    · intro k hk
      obtain ⟨j, hjg, hjk, hsum⟩ := ih.2.2 k hk
      exact ⟨j, hjg, hjk, subSum_mono (properDivisors_subset_mul hp.pos) hsum⟩

private lemma subSum_45_small {M : ℕ} (h45 : 45 ∣ M) (h45_lt : 45 < M) :
    ∀ q ∈ ([0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15] : List ℕ), SubSum M.properDivisors q := by
  have hsub : ({1, 3, 5, 9, 15} : Finset ℕ) ⊆ M.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans (by norm_num) h45, by omega⟩
  have hmem : ∀ (T : Finset ℕ), T ⊆ ({1, 3, 5, 9, 15} : Finset ℕ) → SubSum M.properDivisors (T.sum id) :=
    fun T hT => ⟨T, hT.trans hsub, rfl⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact subSum_zero _
  · exact hmem {1} (by decide)
  · exact hmem {3} (by decide)
  · exact hmem {1, 3} (by decide)
  · exact hmem {5} (by decide)
  · exact hmem {1, 5} (by decide)
  · exact hmem {3, 5} (by decide)
  · exact hmem {9} (by decide)
  · exact hmem {1, 9} (by decide)
  · exact hmem {3, 9} (by decide)
  · exact hmem {1, 3, 9} (by decide)
  · exact hmem {5, 9} (by decide)
  · exact hmem {15} (by decide)

private lemma exists_q45_in_step {t : ℕ} (ht : t ≤ 15) :
    ∃ q ∈ ([0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15] : List ℕ), q ≤ t ∧ t ≤ q + 1 := by
  interval_cases t
  · exact ⟨0, by simp, by omega, by omega⟩
  · exact ⟨1, by simp, by omega, by omega⟩
  · exact ⟨1, by simp, by omega, by omega⟩
  · exact ⟨3, by simp, by omega, by omega⟩
  · exact ⟨4, by simp, by omega, by omega⟩
  · exact ⟨5, by simp, by omega, by omega⟩
  · exact ⟨6, by simp, by omega, by omega⟩
  · exact ⟨6, by simp, by omega, by omega⟩
  · exact ⟨8, by simp, by omega, by omega⟩
  · exact ⟨9, by simp, by omega, by omega⟩
  · exact ⟨10, by simp, by omega, by omega⟩
  · exact ⟨10, by simp, by omega, by omega⟩
  · exact ⟨12, by simp, by omega, by omega⟩
  · exact ⟨13, by simp, by omega, by omega⟩
  · exact ⟨14, by simp, by omega, by omega⟩
  · exact ⟨15, by simp, by omega, by omega⟩

private lemma pseudoperfect_of_subSum_E {n : ℕ} (hn0 : 0 < n) (hn_ab : n.Abundant)
    (hE : SubSum n.properDivisors (sigma 1 n - 2 * n)) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := hE
  have h2n := two_mul_lt_sigma_of_abundant hn_ab
  refine ⟨hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id := Finset.sum_sdiff hT
  rw [sum_properDivisors_eq, hsum] at hadd
  change (n.properDivisors \ T).sum id = n
  omega

private lemma close_last_prime {n M p e L g : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (he : 1 ≤ e) (hn_eq : n = M * p ^ e) (hpM : ¬ p ∣ M)
    (h45 : 45 ∣ M) (hn_ab : n.Abundant) (hM_def : M.Deficient)
    (hdiv_def : (n / p).Deficient) (hdiv_even : 2 ∣ sigma 1 (n / p))
    (hK_ge : 3 * M ≤ 4 * (sigma 1 M - M)) (hM_big : 100 * L ≤ M)
    (hgL : g ≤ L) (hg8 : g ≤ 8) (hcM : CoversGood M L g)
    (hEL : L ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hn_eq; subst hn_eq; simp [Nat.Abundant] at hn_ab)
  have hn0 : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hM0 (pow_pos hp.pos e)
  have h45_lt : 45 < M := by
    have hg1 := hcM.1
    omega
  set E := sigma 1 n - 2 * n
  set K := sigma 1 M - M
  have hM_sig : sigma 1 M < 2 * M := sigma_lt_two_mul_of_deficient hM_def
  have h2L : 2 * L ≤ K := by omega
  have hE_bound : E + 2 * p ≤ sigma 1 M := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
    have hdiv_eq : n / p = M * p ^ e' := by
      rw [hn_eq, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
    have hcop1 : Nat.Coprime M (p ^ (e' + 1)) := (hp.coprime_iff_not_dvd.mpr hpM).symm.pow_right _
    have hcop2 : Nat.Coprime M (p ^ e') := (hp.coprime_iff_not_dvd.mpr hpM).symm.pow_right _
    have hsig_n : sigma 1 n = p * sigma 1 (n / p) + sigma 1 M := by
      rw [hdiv_eq, hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop1,
          isMultiplicative_sigma.map_mul_of_coprime hcop2, sigma_prime_pow_succ hp e']
      ring
    have h2n : 2 * n = p * (2 * (n / p)) := by
      rw [hdiv_eq, hn_eq, pow_succ]; ring
    have hdef_lt : sigma 1 (n / p) < 2 * (n / p) := sigma_lt_two_mul_of_deficient hdiv_def
    have hdef_2 : sigma 1 (n / p) + 2 ≤ 2 * (n / p) := by
      obtain ⟨k, hk⟩ := hdiv_even; omega
    have h2n_lt : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hn_ab
    have hmul : p * sigma 1 (n / p) + 2 * p ≤ p * (2 * (n / p)) := by
      have := Nat.mul_le_mul_left p hdef_2; linarith
    have hE_eq : E = sigma 1 n - 2 * n := rfl
    omega
  have hMp_sub : (M * p).properDivisors ⊆ n.properDivisors := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
    have : n = (M * p) * p ^ e' := by rw [hn_eq, pow_succ]; ring
    rw [this]; exact properDivisors_subset_mul (pow_pos hp.pos e')
  have hM_sub : M.properDivisors ⊆ n.properDivisors :=
    (properDivisors_subset_mul hp.pos).trans hMp_sub
  refine pseudoperfect_of_subSum_E hn0 hn_ab ?_
  by_cases h1 : g * p ≤ K - 2 * L + 1
  · have hE_le : E ≤ K * p + K - L := by
      have hKp : K * 11 ≤ K * p := Nat.mul_le_mul_left K hp11
      omega
    exact subSum_mono hMp_sub (coversGood_step_one hp hM0 hpM dvd_rfl hcM hcM h2L h2L hgL h1 E hEL hE_le)
  · by_cases h2 : 2 * p ≤ K - 2 * L + 1
    · have hE_top : E ≤ 15 * p + K - L := by
        have hgp : K - 2 * L + 1 < 8 * p := by
          have : g * p ≤ 8 * p := Nat.mul_le_mul_right p hg8
          omega
        omega
      by_cases hEK : E ≤ K - L
      · exact subSum_mono hM_sub (hcM.2.1 E hEL hEK)
      · by_cases hE15 : 15 * p + L ≤ E
        · obtain ⟨T1, hT1, hsum1⟩ := subSum_45_small h45 h45_lt 15 (by simp)
          obtain ⟨T2, hT2, hsum2⟩ := hcM.2.1 (E - 15 * p) (by omega) (by omega)
          have hdisj := disjoint_image_mul_of_not_dvd hpM T1 (hT2.trans Nat.properDivisors_subset_divisors)
          refine subSum_mono hMp_sub ⟨T1.image (p * ·) ∪ T2,
            Finset.union_subset (image_mul_subset_properDivisors hp.pos hT1)
              (hT2.trans (properDivisors_subset_mul hp.pos)), ?_⟩
          rw [Finset.sum_union hdisj, sum_image_mul hp.pos, hsum1, hsum2]; omega
        · set t := (E - L) / p
          set r := (E - L) % p
          have htr : p * t + r = E - L := Nat.div_add_mod (E - L) p
          have hr_lt : r < p := Nat.mod_lt (E - L) hp.pos
          have ht15 : t ≤ 15 := by
            have hlt16 : p * t < p * 16 := by
              have : E - L < 15 * p := by omega
              have : 15 * p < p * 16 := by omega
              omega
            have : t < 16 := Nat.lt_of_mul_lt_mul_left hlt16
            omega
          obtain ⟨q, hq_mem, hq_le, ht_le⟩ := exists_q45_in_step ht15
          obtain ⟨T1, hT1, hsum1⟩ := subSum_45_small h45 h45_lt q hq_mem
          set s := E - p * q
          have hs_eq : p * q + s = E := by
            have : p * q ≤ p * t := Nat.mul_le_mul_left p hq_le
            omega
          have hsL : L ≤ s := by
            have : p * q ≤ p * t := Nat.mul_le_mul_left p hq_le
            omega
          have hsR : s ≤ K - L := by
            have hpt : p * t ≤ p * q + p := by
              have := Nat.mul_le_mul_left p ht_le; linarith
            omega
          obtain ⟨T2, hT2, hsum2⟩ := hcM.2.1 s hsL hsR
          have hdisj := disjoint_image_mul_of_not_dvd hpM T1 (hT2.trans Nat.properDivisors_subset_divisors)
          refine subSum_mono hMp_sub ⟨T1.image (p * ·) ∪ T2,
            Finset.union_subset (image_mul_subset_properDivisors hp.pos hT1)
              (hT2.trans (properDivisors_subset_mul hp.pos)), ?_⟩
          rw [Finset.sum_union hdisj, sum_image_mul hp.pos, hsum1, hsum2]; exact hs_eq
    · by_cases h3 : p ≤ K - 2 * L
      · -- Case 3: [L, K-L] union [p+L, p+K-L] union complement in M.divisors
        by_cases hEK : E ≤ K - L
        · exact subSum_mono hM_sub (hcM.2.1 E hEL hEK)
        · by_cases hEpK : E ≤ p + K - L
          · obtain ⟨T, hT, hsum⟩ := hcM.2.1 (E - p) (by omega) (by omega)
            have hp_not_T : p ∉ T := fun hpT => hpM (Nat.mem_properDivisors.mp (hT hpT)).1
            have hp_mem_n : p ∈ n.properDivisors := by
              refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
              · rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) M
              · rw [hn_eq]
                calc p = 1 * p := (one_mul p).symm
                  _ < M * p := Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
                  _ ≤ M * p ^ e := Nat.mul_le_mul_left M (Nat.le_self_pow (by omega) p)
            refine ⟨insert p T, Finset.insert_subset hp_mem_n (hT.trans hM_sub), ?_⟩
            rw [Finset.sum_insert hp_not_T, id_eq, hsum]; omega
          · set w := sigma 1 M - E
            have hwL : L ≤ w := by omega
            have hwR : w ≤ K - L := by omega
            obtain ⟨T, hT, hsum⟩ := hcM.2.1 w hwL hwR
            have hT_div : T ⊆ M.divisors := hT.trans Nat.properDivisors_subset_divisors
            have hM_div_n : M.divisors ⊆ n.properDivisors := by
              rw [hn_eq]
              refine divisors_subset_properDivisors_mul hM0 ?_
              have : 11 ≤ p ^ e := le_trans hp11 (Nat.le_self_pow (by omega) p)
              omega
            have hcomp := subSum_complement (D := M.divisors) ⟨T, hT_div, hsum⟩
            have hsum_M : M.divisors.sum id = sigma 1 M := by simp [sigma_apply]
            rw [hsum_M] at hcomp
            have heq : sigma 1 M - w = E := by omega
            rw [heq] at hcomp
            exact subSum_mono hM_div_n hcomp
      · -- Case 4: p > K - 2*L implies E <= K - L
        have hEK : E ≤ K - L := by omega
        exact subSum_mono hM_sub (hcM.2.1 E hEL hEK)

/- ### Section 4: Kernel-verified bitmask tables & residue tables -/

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | x :: xs =>
    let m := subsetMask xs
    m ||| (m <<< x)

private lemma subsetMask_sound :
    ∀ (L : List ℕ), L.Nodup → ∀ z, (subsetMask L).testBit z = true →
      SubSum L.toFinset z := by
  intro L
  induction L with
  | nil =>
    intro _ z hz
    simp only [subsetMask] at hz
    have hz0 : z = 0 := by
      cases z with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
    exact ⟨∅, Finset.empty_subset _, by simp [hz0]⟩
  | cons x xs ih =>
    intro hnodup z hz
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at hz
    rcases hz with h1 | h2
    · obtain ⟨T, hT, hsum⟩ := ih hxs_nd z h1
      refine ⟨T, hT.trans ?_, hsum⟩
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hy))
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hxz, hbit⟩ := h2
      obtain ⟨T, hT, hsum⟩ := ih hxs_nd (z - x) hbit
      have hx_not_T : x ∉ T := fun hxT => hx_not (List.mem_toFinset.mp (hT hxT))
      refine ⟨insert x T, ?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | hyT
        · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp (hT hyT)))
      · rw [Finset.sum_insert hx_not_T, id_eq, hsum]; omega

private def allBitsFast (mask lo cnt : ℕ) : Bool :=
  let ones := (1 <<< cnt) - 1
  Nat.beq ((mask >>> lo) &&& ones) ones

private lemma allBitsFast_sound {mask lo cnt : ℕ} (h : allBitsFast mask lo cnt = true) :
    ∀ i < cnt, mask.testBit (lo + i) = true := by
  intro i hi
  simp only [allBitsFast, Nat.beq_eq] at h
  have h1 : 1 <<< cnt = 2 ^ cnt := by rw [Nat.shiftLeft_eq, one_mul]
  have hbit := congrArg (fun x => x.testBit i) h
  rw [Nat.testBit_and, Nat.testBit_shiftRight, h1, Nat.testBit_two_pow_sub_one] at hbit
  simp only [decide_eq_true hi, Bool.and_true] at hbit
  exact hbit

private def hasGapLEAux (mask k : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 =>
    if Nat.ble j k && mask.testBit (k - j) then true
    else hasGapLEAux mask k j

private lemma hasGapLEAux_sound {mask k g : ℕ} (h : hasGapLEAux mask k g = true) :
    ∃ j < g, j ≤ k ∧ mask.testBit (k - j) = true := by
  induction g with
  | zero => simp [hasGapLEAux] at h
  | succ j ih =>
    simp only [hasGapLEAux] at h
    split_ifs at h with hc
    · rw [Bool.and_eq_true, Nat.ble_eq] at hc
      exact ⟨j, Nat.lt_succ_self j, hc.1, hc.2⟩
    · obtain ⟨j', hj', hj'k, hbit⟩ := ih h
      exact ⟨j', Nat.lt_succ_of_lt hj', hj'k, hbit⟩

private def noGapExceeds (mask g : ℕ) : ℕ → Bool
  | 0 => hasGapLEAux mask 0 g
  | k + 1 => hasGapLEAux mask (k + 1) g && noGapExceeds mask g k

private lemma noGapExceeds_sound {mask g L : ℕ} (h : noGapExceeds mask g L = true) :
    ∀ k ≤ L, ∃ j < g, j ≤ k ∧ mask.testBit (k - j) = true := by
  induction L with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; exact hasGapLEAux_sound h
  | succ L ih =>
    simp only [noGapExceeds, Bool.and_eq_true] at h
    intro k hk
    by_cases hkeq : k = L + 1
    · subst hkeq; exact hasGapLEAux_sound h.1
    · exact ih h.2 k (by omega)

private def checkMod4Holes (mask : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      if Nat.beq ((k + 1) % 4) 2 && !Nat.beq (k + 1) 2 && !Nat.beq (k + 1) 22 then
        mask.testBit (k + 1)
      else true
    ok && checkMod4Holes mask k

private lemma checkMod4Holes_sound {mask L : ℕ} (h : checkMod4Holes mask L = true) :
    ∀ z ≤ L, z % 4 = 2 → z ≠ 2 → z ≠ 22 → mask.testBit z = true := by
  induction L with
  | zero => intro z hz hmod; omega
  | succ L ih =>
    simp only [checkMod4Holes, Bool.and_eq_true] at h
    intro z hz hmod h2 h22
    by_cases hzeq : z = L + 1
    · subst hzeq
      have h1 := h.1
      have hm : Nat.beq ((L + 1) % 4) 2 = true := Nat.beq_eq.mpr hmod
      have h2f : Nat.beq (L + 1) 2 = false := Bool.eq_false_iff.mpr (fun hb => h2 (Nat.beq_eq.mp hb))
      have h22f : Nat.beq (L + 1) 22 = false := Bool.eq_false_iff.mpr (fun hb => h22 (Nat.beq_eq.mp hb))
      rw [hm, h2f, h22f] at h1
      simpa using h1
    · exact ih h.2 z (by omega) hmod h2 h22

private def checkMod12Holes (mask : ℕ) (exc42 : Bool) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      if Nat.beq ((k + 1) % 12) 6 && !(exc42 && Nat.beq (k + 1) 42) then
        mask.testBit (k + 1)
      else true
    ok && checkMod12Holes mask exc42 k

private lemma checkMod12Holes_sound {mask : ℕ} {exc42 : Bool} {L : ℕ}
    (h : checkMod12Holes mask exc42 L = true) :
    ∀ z ≤ L, z % 12 = 6 → (exc42 = true → z ≠ 42) → mask.testBit z = true := by
  induction L with
  | zero => intro z hz hmod; omega
  | succ L ih =>
    simp only [checkMod12Holes, Bool.and_eq_true] at h
    intro z hz hmod h42
    by_cases hzeq : z = L + 1
    · subst hzeq
      have h1 := h.1
      have hm : Nat.beq ((L + 1) % 12) 6 = true := Nat.beq_eq.mpr hmod
      cases exc42
      · rw [hm] at h1; simpa using h1
      · have hne : L + 1 ≠ 42 := h42 rfl
        have h42f : Nat.beq (L + 1) 42 = false := Bool.eq_false_iff.mpr (fun hb => hne (Nat.beq_eq.mp hb))
        rw [hm, h42f] at h1; simpa using h1
    · exact ih h.2 z (by omega) hmod h42

private def hasResUpTo (mask p r : ℕ) : ℕ → Bool
  | 0 => Nat.beq (0 % p) r && mask.testBit 0
  | s + 1 => (Nat.beq ((s + 1) % p) r && mask.testBit (s + 1)) || hasResUpTo mask p r s

private lemma hasResUpTo_sound {mask p r B : ℕ} (h : hasResUpTo mask p r B = true) :
    ∃ s ≤ B, s % p = r ∧ mask.testBit s = true := by
  induction B with
  | zero =>
    simp only [hasResUpTo, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨0, le_rfl, h.1, h.2⟩
  | succ B ih =>
    simp only [hasResUpTo, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨hmod, hbit⟩ | hrec
    · exact ⟨B + 1, le_rfl, hmod, hbit⟩
    · obtain ⟨s, hsB, hmod, hbit⟩ := ih hrec
      exact ⟨s, Nat.le_succ_of_le hsB, hmod, hbit⟩

private def checkAllResAux (mask p B : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 => hasResUpTo mask p r B && checkAllResAux mask p B r

private lemma checkAllResAux_sound {mask p B k : ℕ} (h : checkAllResAux mask p B k = true) :
    ∀ r < k, ∃ s ≤ B, s % p = r ∧ mask.testBit s = true := by
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    simp only [checkAllResAux, Bool.and_eq_true] at h
    intro r hr
    by_cases hreq : r = k
    · subst hreq; exact hasResUpTo_sound h.1
    · exact ih h.2 r (by omega)

private def prodDivs (xs ys : List ℕ) : List ℕ :=
  xs.flatMap (fun x => ys.map (x * ·))

private def divs45 : List ℕ := [1, 3, 9, 5, 15, 45]
private def divs225 : List ℕ := [1, 3, 9, 5, 15, 45, 25, 75, 225]
private def divs9 : List ℕ := [1, 3, 9]

private def propDivs225p (p : ℕ) : List ℕ :=
  (prodDivs divs225 [1, p]).filter (fun d => Nat.blt d (225 * p))

private def propDivs45p (p : ℕ) : List ℕ :=
  (prodDivs divs45 [1, p]).filter (fun d => Nat.blt d (45 * p))

private def propDivs45pp (p1 p2 : ℕ) : List ℕ :=
  (prodDivs (prodDivs divs45 [1, p1]) [1, p2]).filter (fun d => Nat.blt d (45 * p1 * p2))

private def checkA2 (p K L g : ℕ) : Bool :=
  let ds := propDivs225p p
  let m := subsetMask ds
  ds.Nodup &&
  Nat.ble 1 g && Nat.ble g L && Nat.ble (2 * L) K &&
  allBitsFast m L (K - 2 * L + 1) && noGapExceeds m g L && checkMod4Holes m L

private def checkA1s (p K L g : ℕ) : Bool :=
  let ds := propDivs45p p
  let m := subsetMask ds
  ds.Nodup &&
  Nat.ble 1 g && Nat.ble g L && Nat.ble (2 * L) K &&
  allBitsFast m L (K - 2 * L + 1) && noGapExceeds m g L && checkMod12Holes m false L

private def checkA1p (p1 p2 K L g : ℕ) (exc42 : Bool) : Bool :=
  let ds := propDivs45pp p1 p2
  let m := subsetMask ds
  ds.Nodup &&
  Nat.ble 1 g && Nat.ble g L && Nat.ble (2 * L) K &&
  allBitsFast m L (K - 2 * L + 1) && noGapExceeds m g L && checkMod12Holes m exc42 L

private def a2Table : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 2361, 23, 2), (13, 2717, 12, 2), (17, 3429, 12, 2), (19, 3785, 12, 2),
   (23, 4497, 23, 2), (29, 5565, 37, 2), (31, 5921, 68, 2), (37, 6989, 37, 2),
   (41, 7701, 37, 2), (43, 8057, 37, 2), (47, 8769, 37, 2), (53, 9837, 196, 2),
   (59, 10905, 57, 2), (61, 11261, 57, 2)]

private def a1sTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 441, 23, 2), (13, 507, 36, 2), (17, 639, 193, 2), (19, 705, 57, 2), (23, 837, 311, 2)]

private def a1pTable : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool) :=
  [(29, 31, 34425, 72, 2, false), (29, 37, 40635, 119, 2, false),
   (29, 41, 44775, 82, 2, false), (29, 43, 46845, 41, 2, false),
   (29, 47, 50985, 124, 2, false), (29, 53, 57195, 41, 2, false),
   (31, 37, 43233, 27, 2, false), (31, 41, 47637, 84, 2, false),
   (31, 43, 49839, 43, 2, true), (31, 47, 54243, 43, 2, true),
   (37, 41, 56223, 146, 4, false), (37, 43, 58821, 123, 4, false),
   (37, 47, 64017, 119, 4, false), (41, 43, 64809, 164, 8, false)]

private lemma a2Table_ok :
    a2Table.all (fun t => checkA2 t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide +kernel

private lemma a1sTable_ok :
    a1sTable.all (fun t => checkA1s t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide +kernel

private lemma a1pTable_ok :
    a1pTable.all (fun t => checkA1p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

-- Residue covering checks (all verified in < 0.1s)
private lemma res9_mod5_ok :
    (divs9.Nodup && checkAllResAux (subsetMask divs9) 5 12 5) = true := by
  decide +kernel

private lemma res225_ok :
    (divs225.Nodup &&
     ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ).all
       (fun p => checkAllResAux (subsetMask divs225) p 120 p)) = true := by
  decide +kernel

private lemma res45_ok :
    (divs45.Nodup &&
     ([11, 13, 17, 19, 23, 29, 31] : List ℕ).all
       (fun p => checkAllResAux (subsetMask divs45) p 75 p)) = true := by
  decide +kernel

private def divs45p (p : ℕ) : List ℕ := prodDivs divs45 [1, p]

private lemma res45p_for_p1_ok :
    ([(37, 41), (37, 43), (37, 47), (41, 43)] : List (ℕ × ℕ)).all
      (fun t => (divs45p t.2).Nodup && checkAllResAux (subsetMask (divs45p t.2)) t.1 210 t.1) = true := by
  decide +kernel

private lemma res45p_for_p2_ok :
    a1pTable.all
      (fun t => (divs45p t.1).Nodup && checkAllResAux (subsetMask (divs45p t.1)) t.2.1 175 t.2.1) = true := by
  decide +kernel

-- Subset soundness for our divisor lists
private lemma divs9_subset (d : ℕ) (hd : d ∈ divs9) : d ∣ 9 := by
  simp only [divs9, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> norm_num

private lemma divs45_subset (d : ℕ) (hd : d ∈ divs45) : d ∣ 45 := by
  simp only [divs45, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma divs225_subset (d : ℕ) (hd : d ∈ divs225) : d ∣ 225 := by
  simp only [divs225, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma divs45p_toFinset_sub {p : ℕ} (hp : 0 < p) :
    (divs45p p).toFinset ⊆ (45 * p).divisors := by
  intro d hd
  simp only [divs45p, prodDivs, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  obtain ⟨x, hx, y, hy, rfl⟩ := hd
  have hx45 := divs45_subset x hx
  have hyp : y ∣ p := by rcases hy with rfl | rfl <;> simp
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hx45 hyp, by positivity⟩

private lemma propDivs225p_toFinset_sub {p : ℕ} :
    (propDivs225p p).toFinset ⊆ (225 * p).properDivisors := by
  intro d hd
  simp only [propDivs225p, prodDivs, List.mem_toFinset, List.mem_filter, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Nat.blt_eq] at hd
  obtain ⟨⟨x, hx, y, hy, rfl⟩, hlt⟩ := hd
  have hx225 := divs225_subset x hx
  have hyp : y ∣ p := by rcases hy with rfl | rfl <;> simp
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx225 hyp, hlt⟩

private lemma propDivs45p_toFinset_sub {p : ℕ} :
    (propDivs45p p).toFinset ⊆ (45 * p).properDivisors := by
  intro d hd
  simp only [propDivs45p, prodDivs, List.mem_toFinset, List.mem_filter, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Nat.blt_eq] at hd
  obtain ⟨⟨x, hx, y, hy, rfl⟩, hlt⟩ := hd
  have hx45 := divs45_subset x hx
  have hyp : y ∣ p := by rcases hy with rfl | rfl <;> simp
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx45 hyp, hlt⟩

private lemma propDivs45pp_toFinset_sub {p1 p2 : ℕ} :
    (propDivs45pp p1 p2).toFinset ⊆ (45 * p1 * p2).properDivisors := by
  intro d hd
  simp only [propDivs45pp, prodDivs, List.mem_toFinset, List.mem_filter, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Nat.blt_eq] at hd
  obtain ⟨⟨z, ⟨x, hx, y1, hy1, rfl⟩, y2, hy2, rfl⟩, hlt⟩ := hd
  have hx45 := divs45_subset x hx
  have hyp1 : y1 ∣ p1 := by rcases hy1 with rfl | rfl <;> simp
  have hyp2 : y2 ∣ p2 := by rcases hy2 with rfl | rfl <;> simp
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (Nat.mul_dvd_mul hx45 hyp1) hyp2, hlt⟩

private lemma sigma_225p_sub {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    sigma 1 (225 * p) - 225 * p = 178 * p + 403 := by
  have hcop : Nat.Coprime 225 p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have h1 : p ∣ 9 * 25 := by simpa using h
    rcases hp.dvd_mul.mp h1 with h9 | h25
    · have h32 : p ∣ 3 ^ 2 := by simpa using h9
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h32); omega
    · have h52 : p ∣ 5 ^ 2 := by simpa using h25
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h52); omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_225, sigma_one_prime hp]
  omega

private lemma sigma_45p_sub {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    sigma 1 (45 * p) - 45 * p = 33 * p + 78 := by
  have hcop : Nat.Coprime 45 p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have h1 : p ∣ 9 * 5 := by simpa using h
    rcases hp.dvd_mul.mp h1 with h9 | h5
    · have h32 : p ∣ 3 ^ 2 := by simpa using h9
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h32); omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_45, sigma_one_prime hp]
  omega

private lemma sigma_45pp_sub {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1_11 : 11 ≤ p1) (hlt : p1 < p2) :
    sigma 1 (45 * p1 * p2) - 45 * p1 * p2 = 78 * (p1 + 1) * (p2 + 1) - 45 * p1 * p2 := by
  have hcop1 : Nat.Coprime 45 p1 := by
    refine (hp1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have h1 : p1 ∣ 9 * 5 := by simpa using h
    rcases hp1.dvd_mul.mp h1 with h9 | h5
    · have h32 : p1 ∣ 3 ^ 2 := by simpa using h9
      have := Nat.le_of_dvd (by norm_num) (hp1.dvd_of_dvd_pow h32); omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  have hcop2 : Nat.Coprime (45 * p1) p2 := by
    refine (hp2.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    rcases hp2.dvd_mul.mp h with h45 | hp1d
    · have h1 : p2 ∣ 9 * 5 := by simpa using h45
      rcases hp2.dvd_mul.mp h1 with h9 | h5
      · have h32 : p2 ∣ 3 ^ 2 := by simpa using h9
        have := Nat.le_of_dvd (by norm_num) (hp2.dvd_of_dvd_pow h32); omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd hp1.pos hp1d; omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop2,
      isMultiplicative_sigma.map_mul_of_coprime hcop1,
      sigma_45, sigma_one_prime hp1, sigma_one_prime hp2]

private lemma checkA2_sound {p K L g : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hK : K = 178 * p + 403) (h : checkA2 p K L g = true) :
    CoversGood (225 * p) L g ∧ g ≤ L ∧ 2 * L ≤ K ∧
    (∀ z ≤ L, z % 4 = 2 → z ≠ 2 → z ≠ 22 → SubSum (225 * p).properDivisors z) := by
  simp only [checkA2, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hnd, hg1⟩, hgL⟩, h2L⟩, hfast⟩, hgap⟩, hmod4⟩ := h
  have hKeq : sigma 1 (225 * p) - 225 * p = K := by rw [sigma_225p_sub hp hp11, hK]
  refine ⟨⟨hg1, ?_, ?_⟩, hgL, h2L, ?_⟩
  · intro z hzL hzR
    rw [hKeq] at hzR
    have hbit := allBitsFast_sound hfast (z - L) (by omega)
    rw [show L + (z - L) = z by omega] at hbit
    exact subSum_mono propDivs225p_toFinset_sub (subsetMask_sound _ hnd z hbit)
  · intro k hk
    obtain ⟨j, hjg, hjk, hbit⟩ := noGapExceeds_sound hgap k hk
    exact ⟨j, hjg, hjk, subSum_mono propDivs225p_toFinset_sub (subsetMask_sound _ hnd (k - j) hbit)⟩
  · intro z hzL hmod h2 h22
    have hbit := checkMod4Holes_sound hmod4 z hzL hmod h2 h22
    exact subSum_mono propDivs225p_toFinset_sub (subsetMask_sound _ hnd z hbit)

private lemma checkA1s_sound {p K L g : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hK : K = 33 * p + 78) (h : checkA1s p K L g = true) :
    CoversGood (45 * p) L g ∧ g ≤ L ∧ 2 * L ≤ K ∧
    (∀ z ≤ L, z % 12 = 6 → SubSum (45 * p).properDivisors z) := by
  simp only [checkA1s, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hnd, hg1⟩, hgL⟩, h2L⟩, hfast⟩, hgap⟩, hmod12⟩ := h
  have hKeq : sigma 1 (45 * p) - 45 * p = K := by rw [sigma_45p_sub hp hp11, hK]
  refine ⟨⟨hg1, ?_, ?_⟩, hgL, h2L, ?_⟩
  · intro z hzL hzR
    rw [hKeq] at hzR
    have hbit := allBitsFast_sound hfast (z - L) (by omega)
    rw [show L + (z - L) = z by omega] at hbit
    exact subSum_mono propDivs45p_toFinset_sub (subsetMask_sound _ hnd z hbit)
  · intro k hk
    obtain ⟨j, hjg, hjk, hbit⟩ := noGapExceeds_sound hgap k hk
    exact ⟨j, hjg, hjk, subSum_mono propDivs45p_toFinset_sub (subsetMask_sound _ hnd (k - j) hbit)⟩
  · intro z hzL hmod
    have hbit := checkMod12Holes_sound hmod12 z hzL hmod (by simp)
    exact subSum_mono propDivs45p_toFinset_sub (subsetMask_sound _ hnd z hbit)

private lemma checkA1p_sound {p1 p2 K L g : ℕ} {exc42 : Bool}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp1_11 : 11 ≤ p1) (hlt : p1 < p2)
    (hK : K = 78 * (p1 + 1) * (p2 + 1) - 45 * p1 * p2)
    (h : checkA1p p1 p2 K L g exc42 = true) :
    CoversGood (45 * p1 * p2) L g ∧ g ≤ L ∧ 2 * L ≤ K ∧
    (∀ z ≤ L, z % 12 = 6 → (exc42 = true → z ≠ 42) → SubSum (45 * p1 * p2).properDivisors z) := by
  simp only [checkA1p, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hnd, hg1⟩, hgL⟩, h2L⟩, hfast⟩, hgap⟩, hmod12⟩ := h
  have hKeq : sigma 1 (45 * p1 * p2) - 45 * p1 * p2 = K := by
    rw [sigma_45pp_sub hp1 hp2 hp1_11 hlt, hK]
  refine ⟨⟨hg1, ?_, ?_⟩, hgL, h2L, ?_⟩
  · intro z hzL hzR
    rw [hKeq] at hzR
    have hbit := allBitsFast_sound hfast (z - L) (by omega)
    rw [show L + (z - L) = z by omega] at hbit
    exact subSum_mono propDivs45pp_toFinset_sub (subsetMask_sound _ hnd z hbit)
  · intro k hk
    obtain ⟨j, hjg, hjk, hbit⟩ := noGapExceeds_sound hgap k hk
    exact ⟨j, hjg, hjk, subSum_mono propDivs45pp_toFinset_sub (subsetMask_sound _ hnd (k - j) hbit)⟩
  · intro z hzL hmod h42
    have hbit := checkMod12Holes_sound hmod12 z hzL hmod h42
    exact subSum_mono propDivs45pp_toFinset_sub (subsetMask_sound _ hnd z hbit)

/- ### Section 5: Unified `p_3 .. p_7` lifting and `p_8` closure -/

private lemma lift_p3_to_p8 {n M2 p1 p3 p4 p5 p6 p7 p8 e3 e4 e5 e6 e7 e8 L g : ℕ}
    (hn_lt : n < 10 ^ 21) (hn_ab : n.Abundant)
    (hprop : ∀ d ∈ n.properDivisors, d.Deficient)
    (hn_eq : n = M2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (h45p1 : 45 * p1 ∣ M2) (hp1_P : p1.Prime) (hp1_11 : 11 ≤ p1) (hp1_61 : p1 ≤ 61)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (hlt34 : p3 < p4) (hlt45 : p4 < p5) (hlt56 : p5 < p6) (hlt67 : p6 < p7) (hlt78 : p7 < p8)
    (hge3 : 17 ≤ p3) (hge4 : 19 ≤ p4) (hge5 : 23 ≤ p5) (hge6 : 29 ≤ p6) (hge7 : 31 ≤ p7)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hcop3 : ¬ p3 ∣ M2) (hcop4 : ¬ p4 ∣ M2) (hcop5 : ¬ p5 ∣ M2)
    (hcop6 : ¬ p6 ∣ M2) (hcop7 : ¬ p7 ∣ M2) (hcop8 : ¬ p8 ∣ M2)
    (hM2_ge : 6435 ≤ M2) (hM2_g : g ≤ 2 ∨ 68265 ≤ M2)
    (hL_le : L ≤ 311) (hgL : g ≤ L) (hg8 : g ≤ 8)
    (hcM2 : CoversGood M2 L g)
    (hdiv_even : 2 ∣ sigma 1 (n / p8))
    (hEL : L ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hM2_0 : 0 < M2 := by omega
  have hpow_ge : ∀ {p e : ℕ}, 1 ≤ e → p ≤ p ^ e := fun he => Nat.le_self_pow (by omega) _
  have hpow_pos : ∀ {p e : ℕ}, p.Prime → 0 < p ^ e := fun hp => pow_pos hp.pos _
  -- Step 3: M3 = M2 * p3^e3
  set M3 := M2 * p3 ^ e3
  have hM3_0 : 0 < M3 := Nat.mul_pos hM2_0 (hpow_pos hp3)
  have hM3_ge : 109395 ≤ M3 := by
    have : 17 ≤ p3 ^ e3 := le_trans hge3 (hpow_ge he3)
    exact le_trans (by norm_num) (Nat.mul_le_mul hM2_ge this)
  have hp3_le : p3 ≤ 733 := by
    by_contra hgt; push Not at hgt
    have h6 : 6435 * 734 ^ 6 ≤ n := by
      have hp3' : 734 ≤ p3 ^ e3 := le_trans hgt (hpow_ge he3)
      have hp4' : 734 ≤ p4 ^ e4 := le_trans (by omega) (hpow_ge he4)
      have hp5' : 734 ≤ p5 ^ e5 := le_trans (by omega) (hpow_ge he5)
      have hp6' : 734 ≤ p6 ^ e6 := le_trans (by omega) (hpow_ge he6)
      have hp7' : 734 ≤ p7 ^ e7 := le_trans (by omega) (hpow_ge he7)
      have hp8' : 734 ≤ p8 ^ e8 := le_trans (by omega) (hpow_ge he8)
      rw [hn_eq]
      have h12 : 6435 * 734 ≤ M2 * p3 ^ e3 := Nat.mul_le_mul hM2_ge hp3'
      have h34 : 734 * 734 ≤ p4 ^ e4 * p5 ^ e5 := Nat.mul_le_mul hp4' hp5'
      have h56 : 734 * 734 ≤ p6 ^ e6 * p7 ^ e7 := Nat.mul_le_mul hp6' hp7'
      have h14 := Nat.mul_le_mul h12 h34
      have h16 := Nat.mul_le_mul h14 h56
      have h18 := Nat.mul_le_mul h16 hp8'
      have heq : 6435 * 734 ^ 6 = 6435 * 734 * (734 * 734) * (734 * 734) * 734 := by ring
      have heq2 : M2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
          M2 * p3 ^ e3 * (p4 ^ e4 * p5 ^ e5) * (p6 ^ e6 * p7 ^ e7) * p8 ^ e8 := by ring
      rw [heq, heq2]; exact h18
    have hbig : 10 ^ 21 < 6435 * 734 ^ 6 := by norm_num
    clear * - hn_lt h6 hbig; omega
  have hKM2 : 3 * M2 ≤ 4 * (sigma 1 M2 - M2) :=
    four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt hM2_0) hp1_P hp1_11 hp1_61 h45p1
  have hgp3 : g * p3 ≤ sigma 1 M2 - M2 - 2 * L + 1 := by
    rcases hM2_g with hg2 | hM2_big
    · have : g * p3 ≤ 2 * 733 := Nat.mul_le_mul hg2 hp3_le
      omega
    · have : g * p3 ≤ 8 * 733 := Nat.mul_le_mul hg8 hp3_le
      omega
  have hcM3 : CoversGood M3 L g :=
    coversGood_mul_prime_pow hp3 hM2_0 hcop3 hcM2 (by omega) hgL hgp3
      (by have : (sigma 1 M2 - M2) * 17 ≤ (sigma 1 M2 - M2) * p3 := Nat.mul_le_mul_left _ hge3; omega)
  -- Step 4: M4 = M3 * p4^e4
  set M4 := M3 * p4 ^ e4
  have hM4_0 : 0 < M4 := Nat.mul_pos hM3_0 (hpow_pos hp4)
  have hM4_ge : 2078505 ≤ M4 := by
    have : 19 ≤ p4 ^ e4 := le_trans hge4 (hpow_ge he4)
    exact le_trans (by norm_num) (Nat.mul_le_mul hM3_ge this)
  have hcop4_M3 : ¬ p4 ∣ M3 := fun h => by
    rcases hp4.dvd_mul.mp h with h1 | h2
    · exact hcop4 h1
    · have := hp4.dvd_of_dvd_pow h2
      have := Nat.le_of_dvd hp3.pos this; omega
  have hp4_le : p4 ≤ 1556 := by
    by_contra hgt; push Not at hgt
    have h5 : 109395 * 1557 ^ 5 ≤ n := by
      have hp4' : 1557 ≤ p4 ^ e4 := le_trans hgt (hpow_ge he4)
      have hp5' : 1557 ≤ p5 ^ e5 := le_trans (by omega) (hpow_ge he5)
      have hp6' : 1557 ≤ p6 ^ e6 := le_trans (by omega) (hpow_ge he6)
      have hp7' : 1557 ≤ p7 ^ e7 := le_trans (by omega) (hpow_ge he7)
      have hp8' : 1557 ≤ p8 ^ e8 := le_trans (by omega) (hpow_ge he8)
      rw [hn_eq]
      have h12 : 109395 * 1557 ≤ M3 * p4 ^ e4 := Nat.mul_le_mul hM3_ge hp4'
      have h34 : 1557 * 1557 ≤ p5 ^ e5 * p6 ^ e6 := Nat.mul_le_mul hp5' hp6'
      have h56 : 1557 * 1557 ≤ p7 ^ e7 * p8 ^ e8 := Nat.mul_le_mul hp7' hp8'
      have hall := Nat.mul_le_mul (Nat.mul_le_mul h12 h34) h56
      have heq : 109395 * 1557 ^ 5 = 109395 * 1557 * (1557 * 1557) * (1557 * 1557) := by ring
      have heq2 : M2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
          M3 * p4 ^ e4 * (p5 ^ e5 * p6 ^ e6) * (p7 ^ e7 * p8 ^ e8) := by ring
      rw [heq, heq2]; exact hall
    have hbig : 10 ^ 21 < 109395 * 1557 ^ 5 := by norm_num
    clear * - hn_lt h5 hbig; omega
  have hKM3 : 3 * M3 ≤ 4 * (sigma 1 M3 - M3) :=
    four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt hM3_0) hp1_P hp1_11 hp1_61
      (h45p1.trans (dvd_mul_right M2 _))
  have hcM4 : CoversGood M4 L g :=
    coversGood_mul_prime_pow hp4 hM3_0 hcop4_M3 hcM3 (by omega) hgL
      (by have : g * p4 ≤ 8 * 1556 := Nat.mul_le_mul hg8 hp4_le; omega)
      (by have : (sigma 1 M3 - M3) * 19 ≤ (sigma 1 M3 - M3) * p4 := Nat.mul_le_mul_left _ hge4; omega)
  -- Step 5: M5 = M4 * p5^e5
  set M5 := M4 * p5 ^ e5
  have hM5_0 : 0 < M5 := Nat.mul_pos hM4_0 (hpow_pos hp5)
  have hM5_ge : 47805615 ≤ M5 := by
    have : 23 ≤ p5 ^ e5 := le_trans hge5 (hpow_ge he5)
    exact le_trans (by norm_num) (Nat.mul_le_mul hM4_ge this)
  have hcop5_M4 : ¬ p5 ∣ M4 := fun h => by
    rcases hp5.dvd_mul.mp h with h1 | h2
    · rcases hp5.dvd_mul.mp h1 with h1a | h1b
      · exact hcop5 h1a
      · have := Nat.le_of_dvd hp3.pos (hp5.dvd_of_dvd_pow h1b); omega
    · have := Nat.le_of_dvd hp4.pos (hp5.dvd_of_dvd_pow h2); omega
  have hp5_le : p5 ≤ 4683 := by
    by_contra hgt; push Not at hgt
    have h4 : 2078505 * 4684 ^ 4 ≤ n := by
      have hp5' : 4684 ≤ p5 ^ e5 := le_trans hgt (hpow_ge he5)
      have hp6' : 4684 ≤ p6 ^ e6 := le_trans (by omega) (hpow_ge he6)
      have hp7' : 4684 ≤ p7 ^ e7 := le_trans (by omega) (hpow_ge he7)
      have hp8' : 4684 ≤ p8 ^ e8 := le_trans (by omega) (hpow_ge he8)
      rw [hn_eq]
      have h12 : 2078505 * 4684 ≤ M4 * p5 ^ e5 := Nat.mul_le_mul hM4_ge hp5'
      have h34 : 4684 * 4684 ≤ p6 ^ e6 * p7 ^ e7 := Nat.mul_le_mul hp6' hp7'
      have hall := Nat.mul_le_mul (Nat.mul_le_mul h12 h34) hp8'
      have heq : 2078505 * 4684 ^ 4 = 2078505 * 4684 * (4684 * 4684) * 4684 := by ring
      have heq2 : M2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
          M4 * p5 ^ e5 * (p6 ^ e6 * p7 ^ e7) * p8 ^ e8 := by ring
      rw [heq, heq2]; exact hall
    have hbig : 10 ^ 21 < 2078505 * 4684 ^ 4 := by norm_num
    clear * - hn_lt h4 hbig; omega
  have hKM4 : 3 * M4 ≤ 4 * (sigma 1 M4 - M4) :=
    four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt hM4_0) hp1_P hp1_11 hp1_61
      (h45p1.trans ((dvd_mul_right M2 _).trans (dvd_mul_right M3 _)))
  have hcM5 : CoversGood M5 L g :=
    coversGood_mul_prime_pow hp5 hM4_0 hcop5_M4 hcM4 (by omega) hgL
      (by have : g * p5 ≤ 8 * 4683 := Nat.mul_le_mul hg8 hp5_le; omega)
      (by have : (sigma 1 M4 - M4) * 23 ≤ (sigma 1 M4 - M4) * p5 := Nat.mul_le_mul_left _ hge5; omega)
  -- Step 6: M6 = M5 * p6^e6
  set M6 := M5 * p6 ^ e6
  have hM6_0 : 0 < M6 := Nat.mul_pos hM5_0 (hpow_pos hp6)
  have hM6_ge : 1386362835 ≤ M6 := by
    have : 29 ≤ p6 ^ e6 := le_trans hge6 (hpow_ge he6)
    exact le_trans (by norm_num) (Nat.mul_le_mul hM5_ge this)
  have hcop6_M5 : ¬ p6 ∣ M5 := fun h => by
    rcases hp6.dvd_mul.mp h with h1 | h2
    · rcases hp6.dvd_mul.mp h1 with h1a | h1b
      · rcases hp6.dvd_mul.mp h1a with h1aa | h1ab
        · exact hcop6 h1aa
        · have := Nat.le_of_dvd hp3.pos (hp6.dvd_of_dvd_pow h1ab); omega
      · have := Nat.le_of_dvd hp4.pos (hp6.dvd_of_dvd_pow h1b); omega
    · have := Nat.le_of_dvd hp5.pos (hp6.dvd_of_dvd_pow h2); omega
  have hp6_le : p6 ≤ 27553 := by
    by_contra hgt; push Not at hgt
    have h3 : 47805615 * 27554 ^ 3 ≤ n := by
      have hp6' : 27554 ≤ p6 ^ e6 := le_trans hgt (hpow_ge he6)
      have hp7' : 27554 ≤ p7 ^ e7 := le_trans (by omega) (hpow_ge he7)
      have hp8' : 27554 ≤ p8 ^ e8 := le_trans (by omega) (hpow_ge he8)
      rw [hn_eq]
      have h12 : 47805615 * 27554 ≤ M5 * p6 ^ e6 := Nat.mul_le_mul hM5_ge hp6'
      have h34 : 27554 * 27554 ≤ p7 ^ e7 * p8 ^ e8 := Nat.mul_le_mul hp7' hp8'
      have hall := Nat.mul_le_mul h12 h34
      have heq : 47805615 * 27554 ^ 3 = 47805615 * 27554 * (27554 * 27554) := by ring
      have heq2 : M2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
          M5 * p6 ^ e6 * (p7 ^ e7 * p8 ^ e8) := by ring
      rw [heq, heq2]; exact hall
    have hbig : 10 ^ 21 < 47805615 * 27554 ^ 3 := by norm_num
    clear * - hn_lt h3 hbig; omega
  have hKM5 : 3 * M5 ≤ 4 * (sigma 1 M5 - M5) :=
    four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt hM5_0) hp1_P hp1_11 hp1_61
      (h45p1.trans (((dvd_mul_right M2 _).trans (dvd_mul_right M3 _)).trans (dvd_mul_right M4 _)))
  have hcM6 : CoversGood M6 L g :=
    coversGood_mul_prime_pow hp6 hM5_0 hcop6_M5 hcM5 (by omega) hgL
      (by have : g * p6 ≤ 8 * 27553 := Nat.mul_le_mul hg8 hp6_le; omega)
      (by have : (sigma 1 M5 - M5) * 29 ≤ (sigma 1 M5 - M5) * p6 := Nat.mul_le_mul_left _ hge6; omega)
  -- Step 7: M7 = M6 * p7^e7
  set M7 := M6 * p7 ^ e7
  have hM7_0 : 0 < M7 := Nat.mul_pos hM6_0 (hpow_pos hp7)
  have hM7_ge : 42977247885 ≤ M7 := by
    have : 31 ≤ p7 ^ e7 := le_trans hge7 (hpow_ge he7)
    exact le_trans (by norm_num) (Nat.mul_le_mul hM6_ge this)
  have hcop7_M6 : ¬ p7 ∣ M6 := fun h => by
    rcases hp7.dvd_mul.mp h with h1 | h2
    · rcases hp7.dvd_mul.mp h1 with h1a | h1b
      · rcases hp7.dvd_mul.mp h1a with h1aa | h1ab
        · rcases hp7.dvd_mul.mp h1aa with h1aaa | h1aab
          · exact hcop7 h1aaa
          · have := Nat.le_of_dvd hp3.pos (hp7.dvd_of_dvd_pow h1aab); omega
        · have := Nat.le_of_dvd hp4.pos (hp7.dvd_of_dvd_pow h1ab); omega
      · have := Nat.le_of_dvd hp5.pos (hp7.dvd_of_dvd_pow h1b); omega
    · have := Nat.le_of_dvd hp6.pos (hp7.dvd_of_dvd_pow h2); omega
  have hp7_le : p7 ≤ 849300 := by
    by_contra hgt; push Not at hgt
    have h2 : 1386362835 * 849301 ^ 2 ≤ n := by
      have hp7' : 849301 ≤ p7 ^ e7 := le_trans hgt (hpow_ge he7)
      have hp8' : 849301 ≤ p8 ^ e8 := le_trans (by omega) (hpow_ge he8)
      rw [hn_eq]
      have h12 : 1386362835 * 849301 ≤ M6 * p7 ^ e7 := Nat.mul_le_mul hM6_ge hp7'
      have hall := Nat.mul_le_mul h12 hp8'
      have heq : 1386362835 * 849301 ^ 2 = 1386362835 * 849301 * 849301 := by ring
      have heq2 : M2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
          M6 * p7 ^ e7 * p8 ^ e8 := by ring
      rw [heq, heq2]; exact hall
    have hbig : 10 ^ 21 < 1386362835 * 849301 ^ 2 := by norm_num
    clear * - hn_lt h2 hbig; omega
  have hKM6 : 3 * M6 ≤ 4 * (sigma 1 M6 - M6) :=
    four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt hM6_0) hp1_P hp1_11 hp1_61
      (h45p1.trans ((((dvd_mul_right M2 _).trans (dvd_mul_right M3 _)).trans (dvd_mul_right M4 _)).trans (dvd_mul_right M5 _)))
  have hcM7 : CoversGood M7 L g :=
    coversGood_mul_prime_pow hp7 hM6_0 hcop7_M6 hcM6 (by omega) hgL
      (by have : g * p7 ≤ 8 * 849300 := Nat.mul_le_mul hg8 hp7_le; omega)
      (by have : (sigma 1 M6 - M6) * 31 ≤ (sigma 1 M6 - M6) * p7 := Nat.mul_le_mul_left _ hge7; omega)
  -- Step 8: close p8!
  have hcop8_M7 : ¬ p8 ∣ M7 := fun h => by
    rcases hp8.dvd_mul.mp h with h1 | h2
    · rcases hp8.dvd_mul.mp h1 with h1a | h1b
      · rcases hp8.dvd_mul.mp h1a with h1aa | h1ab
        · rcases hp8.dvd_mul.mp h1aa with h1aaa | h1aab
          · rcases hp8.dvd_mul.mp h1aaa with h1aaaa | h1aaab
            · exact hcop8 h1aaaa
            · have := Nat.le_of_dvd hp3.pos (hp8.dvd_of_dvd_pow h1aaab); omega
          · have := Nat.le_of_dvd hp4.pos (hp8.dvd_of_dvd_pow h1aab); omega
        · have := Nat.le_of_dvd hp5.pos (hp8.dvd_of_dvd_pow h1ab); omega
      · have := Nat.le_of_dvd hp6.pos (hp8.dvd_of_dvd_pow h1b); omega
    · have := Nat.le_of_dvd hp7.pos (hp8.dvd_of_dvd_pow h2); omega
  have h45p1_M7 : 45 * p1 ∣ M7 :=
    h45p1.trans (((((dvd_mul_right M2 _).trans (dvd_mul_right M3 _)).trans (dvd_mul_right M4 _)).trans (dvd_mul_right M5 _)).trans (dvd_mul_right M6 _))
  have h45_M7 : 45 ∣ M7 := (dvd_mul_right 45 p1).trans h45p1_M7
  have hKM7 : 3 * M7 ≤ 4 * (sigma 1 M7 - M7) :=
    four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt hM7_0) hp1_P hp1_11 hp1_61 h45p1_M7
  have hM7_lt_n : M7 < n := by
    rw [hn_eq]
    have h1 : 1 < p8 ^ e8 := by
      have : 31 < p8 := by omega
      have := @hpow_ge p8 e8 he8; omega
    calc M7 = M7 * 1 := (mul_one M7).symm
      _ < M7 * p8 ^ e8 := Nat.mul_lt_mul_of_pos_left h1 hM7_0
  have hM7_def : M7.Deficient := deficient_of_dvd_proper hprop (hn_eq ▸ dvd_mul_right M7 _) hM7_lt_n
  have hdiv_def : (n / p8).Deficient := by
    have hdvd : p8 ∣ n := hn_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self p8 (by omega)) M7
    refine deficient_of_dvd_proper hprop (Nat.div_dvd_of_dvd hdvd) ?_
    exact Nat.div_lt_self (lt_trans hM7_0 hM7_lt_n) hp8.one_lt
  exact close_last_prime hp8 (by omega) he8 hn_eq hcop8_M7 h45_M7 hn_ab hM7_def hdiv_def
    hdiv_even hKM7 (by omega) hgL hg8 hcM7 hEL

/- ### Section 6: Unified Kernel DFS (`E ∈ {2, 22}` and `a = 1, p1 = 31, E = 42`) -/

private def primeList : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637]

private def smallDivs : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds =>
    if Nat.blt n (d * d) then false
    else if Nat.beq (n % d) 0 then true
    else hasSmallDiv n ds

private lemma hasSmallDiv_false_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ ds : List ℕ, (∀ d ∈ ds, 2 ≤ d) → hasSmallDiv p ds = false := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons d ds ih =>
    intro hds
    simp only [hasSmallDiv]
    by_cases hlt : Nat.blt p (d * d) = true
    · simp [hlt]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      have hd2 : 2 ≤ d := hds d (List.mem_cons_self ..)
      have hdd : d * d ≤ p := by rw [Nat.blt_eq] at hlt; omega
      have hne : Nat.beq (p % d) 0 = false := by
        rw [Bool.eq_false_iff]
        intro hbeq
        rw [Nat.beq_eq] at hbeq
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hbeq
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · subst hself; nlinarith
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hds x (List.mem_cons_of_mem d hx))

private def checkPrimesUpTo : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      if Nat.ble 11 (k + 1) && !hasSmallDiv (k + 1) [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] then
        primeList.contains (k + 1)
      else true
    ok && checkPrimesUpTo k

private lemma checkPrimesUpTo_ok : checkPrimesUpTo 1637 = true := by decide +kernel

private lemma primeList_sorted : primeList.Pairwise (· < ·) := by decide +kernel

private lemma primeList_complete {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (hle : p ≤ 1637) :
    p ∈ primeList := by
  have haux : ∀ N, checkPrimesUpTo N = true → ∀ q ≤ N, q.Prime → 11 ≤ q → q ∈ primeList := by
    intro N
    induction N with
    | zero => intro _ q hq _ h11; omega
    | succ N ih =>
      intro hN q hq hqP hq11
      simp only [checkPrimesUpTo, Bool.and_eq_true] at hN
      by_cases hqeq : q = N + 1
      · subst hqeq
        have hnd := hasSmallDiv_false_of_prime hqP [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] (by decide)
        have h1 := hN.1
        simp only [Nat.ble_eq, hq11, hnd, Bool.not_false, and_self, ↓reduceIte,
          List.contains_iff_mem] at h1
        exact h1
      · exact ih hN.2 q (by omega) hqP hq11
  exact haux 1637 checkPrimesUpTo_ok p hle hp h11

private def prodRem : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | _ + 1, [] => (1, 0)
  | k + 1, p :: ps =>
    let r := prodRem k ps
    (p * r.1, (p - 1) * r.2)

private def powNat : ℕ → ℕ → ℕ
  | _, 0 => 1
  | a, k + 1 => a * powNat a k

private lemma powNat_eq (a k : ℕ) : powNat a k = a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powNat, ih, pow_succ']

private def kkBound (rem m s D : ℕ) : Bool :=
  match rem with
  | 2 => Nat.ble (LIMIT * D * D) (4 * m * s * s)
  | 3 => Nat.ble (LIMIT * D * D * D) (27 * m * s * s * s)
  | 4 => Nat.ble (LIMIT * powNat D 4) (256 * m * powNat s 4)
  | _ => false

private def checkSqLeaf (m s p pe sp : ℕ) (mode : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if Nat.ble LIMIT (m * pe) then true
    else
      let okCur :=
        if Nat.beq mode 2 then
          !Nat.beq (s * sp) (2 * m * pe + 42)
        else if Nat.beq (s * sp) (2 * m * pe + 2) then false
        else if Nat.beq mode 1 && Nat.beq (s * sp) (2 * m * pe + 22) then false
        else true
      if okCur then checkSqLeaf m s p (pe * p) (sp * p + 1) mode fuel
      else false

private def checkLeaf (m s p_lo : ℕ) (mode : ℕ) : Bool :=
  let D := 2 * m - s
  let emax := if Nat.beq mode 2 then 42 else 22
  if Nat.ble (LIMIT * D) (m * (s - emax)) then true
  else
    let ok2 :=
      if Nat.beq mode 2 then true
      else if Nat.blt 2 s then
        let num := s - 2
        if Nat.beq (num % D) 0 then
          let p := num / D
          if Nat.ble p_lo p && Nat.blt (m * p) LIMIT then
            Nat.beq ((p + 1) % 3) 0 || Nat.beq ((p + 1) % 5) 0 || hasSmallDiv p smallDivs
          else true
        else true
      else true
    let ok22 :=
      if !Nat.beq mode 1 then true
      else if Nat.blt 22 s then
        let num := s - 22
        if Nat.beq (num % D) 0 then
          let p := num / D
          if Nat.ble p_lo p && Nat.blt (m * p) LIMIT then
            Nat.beq ((p + 1) % 3) 0 || Nat.beq ((p + 1) % 5) 0 || hasSmallDiv p smallDivs
          else true
        else true
      else true
    let ok42 :=
      if !Nat.beq mode 2 then true
      else if Nat.blt 42 s then
        let num := s - 42
        if Nat.beq (num % D) 0 then
          let p := num / D
          if Nat.ble p_lo p && Nat.blt (m * p) LIMIT then
            Nat.beq ((p + 1) % 3) 0 || Nat.beq ((p + 1) % 5) 0 || hasSmallDiv p smallDivs
          else true
        else true
      else true
    let okSq :=
      let p := s / D + 1
      if Nat.ble p_lo p && Nat.blt (m * p * p) LIMIT then
        if hasSmallDiv p smallDivs then true
        else checkSqLeaf m s p (p * p) (p * p + p + 1) mode 20
      else true
    ok2 && ok22 && ok42 && okSq

private def checkPows (rec : ℕ → ℕ → List ℕ → ℕ → Bool)
    (m s p : ℕ) (rest : List ℕ) (rem1 : ℕ) (mode : ℕ)
    (qnext : ℕ) (pe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if Nat.ble LIMIT (m * pe * powNat qnext rem1) then true
    else
      let okCur :=
        if Nat.beq (sp % 3) 0 || Nat.beq (sp % 5) 0 then true
        else if Nat.ble (2 * m * pe) (s * sp) then true
        else
          let m' := m * pe
          let s' := s * sp
          let D' := 2 * m' - s'
          let emax := if Nat.beq mode 2 then 42 else 22
          if Nat.beq rem1 1 && Nat.ble (LIMIT * D') (m' * (s' - emax)) then true
          else if kkBound rem1 m' s' D' then true
          else
            let g := Nat.gcd sp m
            if Nat.beq g 1 || (Nat.beq mode 1 && Nat.beq g 11) then
              let nmode :=
                if Nat.beq mode 1 && (Nat.beq p 17 || Nat.beq p 19) then 0 else mode
              rec m' s' rest nmode
            else true
      if okCur then
        checkPows rec m s p rest rem1 mode qnext (pe * p) (sp * p + 1) fuel
      else false

private def dfsLoop (rec : ℕ → ℕ → List ℕ → ℕ → Bool)
    (m s p_lo rem : ℕ) (mode : ℕ) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    if Nat.blt p p_lo then
      dfsLoop rec m s p_lo rem mode rest
    else if Nat.ble LIMIT (m * powNat p rem) then true
    else
      let ab := prodRem rem (p :: rest)
      if Nat.ble (s * ab.1) (2 * m * ab.2) then true
      else
        let skipP := Nat.beq (s % p) 0 && !(Nat.beq mode 1 && Nat.beq p 11)
        let okThis :=
          if skipP then true
          else
            match rest with
            | [] => false
            | qnext :: _ =>
              checkPows rec m s p rest (rem - 1) mode qnext p (p + 1) 20
        if okThis then dfsLoop rec m s p_lo rem mode rest
        else false

private def checkDFS : ℕ → ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, m, s, ps, mode =>
    match ps with
    | [] => false
    | p0 :: _ => checkLeaf m s p0 mode
  | rem + 1, m, s, ps, mode =>
    if Nat.ble (2 * m) s then true
    else
      let D := 2 * m - s
      let p_lo := s / D + 1
      if kkBound (rem + 1) m s D then true
      else if Nat.ble LIMIT (m * powNat p_lo (rem + 1)) then true
      else if Nat.ble (s * powNat p_lo (rem + 1)) (2 * m * powNat (p_lo - 1) (rem + 1)) then true
      else dfsLoop (checkDFS rem) m s p_lo (rem + 1) mode ps

-- Soundness of DFS: a valid remaining factorization `(p_i, e_i)` with `E` in mode
private def ModeAllows (mode E : ℕ) : Prop :=
  (mode = 0 ∧ E = 2) ∨ (mode = 1 ∧ (E = 2 ∨ E = 22)) ∨ (mode = 2 ∧ E = 42)

private def ValidTail (m s E mode : ℕ) : List (ℕ × ℕ) → Prop
  | [] => s = 2 * m + E
  | (p, e) :: rest =>
    p.Prime ∧ 11 ≤ p ∧ 1 ≤ e ∧ Nat.Coprime m p ∧
    (∀ q ∈ rest, p < q.1) ∧
    (∀ q ∈ rest, ¬ q.1 ∣ m) ∧
    ¬ 3 ∣ sigma 1 (p ^ e) ∧ ¬ 5 ∣ sigma 1 (p ^ e) ∧
    m * p ^ e < LIMIT ∧
    (rest ≠ [] → s * sigma 1 (p ^ e) < 2 * (m * p ^ e)) ∧
    (mode = 1 → p = 17 ∨ p = 19 → E ≠ 22) ∧
    ValidTail (m * p ^ e) (s * sigma 1 (p ^ e)) E
      (if mode = 1 ∧ (p = 17 ∨ p = 19) then 0 else mode) rest

private lemma validTail_prod_lt {m s E mode : ℕ} {L : List (ℕ × ℕ)}
    (hv : ValidTail m s E mode L) (hne : L ≠ []) :
    m * (L.map (fun x => x.1 ^ x.2)).prod < LIMIT := by
  induction L generalizing m s mode with
  | nil => exact absurd rfl hne
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    obtain ⟨_, _, _, _, _, _, _, _, hlt, _, _, hrec⟩ := hv
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hlt
    | cons pe2 rest2 =>
      have h1 := ih hrec (by simp)
      simp only [List.map_cons, List.prod_cons] at h1 ⊢
      simpa [mul_assoc] using h1

private lemma validTail_abundant {m s E mode : ℕ} {L : List (ℕ × ℕ)}
    (hv : ValidTail m s E mode L) (hE : 0 < E) :
    2 * (m * (L.map (fun x => x.1 ^ x.2)).prod) <
      s * (L.map (fun x => sigma 1 (x.1 ^ x.2))).prod := by
  induction L generalizing m s mode with
  | nil => simp only [ValidTail] at hv; simp; omega
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrec⟩ := hv
    have h1 := ih hrec
    simp only [List.map_cons, List.prod_cons]
    linarith [h1]

private lemma validTail_end_eq {m s E mode : ℕ} {L : List (ℕ × ℕ)}
    (hv : ValidTail m s E mode L) :
    s * (L.map (fun x => sigma 1 (x.1 ^ x.2))).prod =
      2 * (m * (L.map (fun x => x.1 ^ x.2)).prod) + E := by
  induction L generalizing m s mode with
  | nil => simp only [ValidTail] at hv; simp [hv]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrec⟩ := hv
    have h1 := ih hrec
    simp only [List.map_cons, List.prod_cons]
    linarith [h1]

private lemma validTail_dvd_E {m s E mode : ℕ} {L : List (ℕ × ℕ)}
    (hv : ValidTail m s E mode L) {q : ℕ} (hqm : q ∣ m) (hqs : q ∣ s) : q ∣ E := by
  have heq := validTail_end_eq hv
  have hd1 : q ∣ s * (L.map (fun x => sigma 1 (x.1 ^ x.2))).prod := dvd_mul_of_dvd_left hqs _
  have hd2 : q ∣ 2 * (m * (L.map (fun x => x.1 ^ x.2)).prod) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqm _) 2
  rw [heq] at hd1
  exact (Nat.dvd_add_right hd2).mp hd1

private lemma modeAllows_step {mode E p : ℕ} (hma : ModeAllows mode E)
    (h1719 : mode = 1 → p = 17 ∨ p = 19 → E ≠ 22) :
    ModeAllows (if mode = 1 ∧ (p = 17 ∨ p = 19) then 0 else mode) E := by
  by_cases hc : mode = 1 ∧ (p = 17 ∨ p = 19)
  · rw [if_pos hc]
    have hne22 := h1719 hc.1 hc.2
    rcases hma with ⟨h0, _⟩ | ⟨_, h2 | h22⟩ | ⟨h2, _⟩
    · omega
    · exact Or.inl ⟨rfl, h2⟩
    · exact absurd h22 hne22
    · omega
  · rw [if_neg hc]; exact hma

private lemma validTail_bound1 {m s E mode p e : ℕ}
    (hv : ValidTail m s E mode [(p, e)]) (hdef : s < 2 * m) (_hE : 0 < E) :
    m * (s - E) < LIMIT * (2 * m - s) := by
  obtain ⟨hp, _, he, _, _, _, _, _, hlt, _, _, hend⟩ := hv
  simp only [ValidTail] at hend
  set D := 2 * m - s
  have hDp : s - E ≤ D * p ^ e := by
    have hge := sigma_prime_pow_ge_add_one hp he
    have h1 : s * p ^ e + s ≤ s * sigma 1 (p ^ e) := by
      have := Nat.mul_le_mul_left s hge; linarith
    have h2 : D * p ^ e + s * p ^ e = 2 * m * p ^ e := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h3 : 2 * (m * p ^ e) = 2 * m * p ^ e := by ring
    omega
  calc m * (s - E) ≤ m * (D * p ^ e) := Nat.mul_le_mul_left m hDp
    _ = (m * p ^ e) * D := by ring
    _ < LIMIT * D := Nat.mul_lt_mul_of_pos_right hlt (by omega)

private lemma validTail_bound2 {m s E mode p1 e1 p2 e2 : ℕ}
    (hv : ValidTail m s E mode [(p1, e1), (p2, e2)]) (hdef : s < 2 * m)
    (hE : 0 < E) (hsE : E ≤ s) :
    4 * m * s * s < LIMIT * (2 * m - s) * (2 * m - s) := by
  obtain ⟨hp1, _, he1, _, _, _, _, _, _, hdef1, _, hrec⟩ := hv
  have hdef1' : s * sigma 1 (p1 ^ e1) < 2 * (m * p1 ^ e1) := hdef1 (by simp)
  have hb1 := validTail_bound1 hrec hdef1' hE
  set D := 2 * m - s
  set m1 := m * p1 ^ e1
  set s1 := s * sigma 1 (p1 ^ e1)
  set D1 := 2 * m1 - s1
  have hge1 := sigma_prime_pow_ge_add_pred hp1 he1
  have hge1' := sigma_prime_pow_ge_add_one hp1 he1
  have hs1_sub : s * p1 ^ e1 ≤ s1 - E := by
    have : s * p1 ^ e1 + s ≤ s1 := by
      calc s * p1 ^ e1 + s = s * (p1 ^ e1 + 1) := by ring
        _ ≤ s * sigma 1 (p1 ^ e1) := Nat.mul_le_mul_left s hge1'
    omega
  have hp1_pow : p1 ^ e1 = p1 ^ (e1 - 1) * p1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he1
    simp [pow_succ]
  have hD_p1_gt : s < D * p1 := by
    have h1 : s * (p1 ^ e1 + p1 ^ (e1 - 1)) < 2 * m * p1 ^ e1 := by
      calc s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ s1 := Nat.mul_le_mul_left s hge1
        _ < 2 * m1 := hdef1'
        _ = 2 * m * p1 ^ e1 := by ring
    have h2 : p1 ^ (e1 - 1) * (s * p1 + s) < p1 ^ (e1 - 1) * (2 * m * p1) := by
      have : p1 ^ (e1 - 1) * (s * p1 + s) = s * (p1 ^ e1 + p1 ^ (e1 - 1)) := by rw [hp1_pow]; ring
      have : p1 ^ (e1 - 1) * (2 * m * p1) = 2 * m * p1 ^ e1 := by rw [hp1_pow]; ring
      linarith
    have h3 : s * p1 + s < 2 * m * p1 := Nat.lt_of_mul_lt_mul_left h2
    have h4 : D * p1 + s * p1 = 2 * m * p1 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    omega
  set u := D * p1 - s
  have hu_pos : 0 < u := by omega
  have hD1_le : D1 ≤ p1 ^ (e1 - 1) * u := by
    have h1 : s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ s1 := Nat.mul_le_mul_left s hge1
    have h2 : D1 + s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ 2 * m * p1 ^ e1 := by
      have : D1 + s1 = 2 * m * p1 ^ e1 := by rw [Nat.sub_add_cancel (le_of_lt hdef1')]; ring
      omega
    have h3 : p1 ^ (e1 - 1) * u + s * (p1 ^ e1 + p1 ^ (e1 - 1)) = 2 * m * p1 ^ e1 := by
      have h4 : u + s = D * p1 := Nat.sub_add_cancel (le_of_lt hD_p1_gt)
      have h5 : D * p1 + s * p1 = 2 * m * p1 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      rw [hp1_pow]
      have : p1 ^ (e1 - 1) * (u + s) + p1 ^ (e1 - 1) * (s * p1) = p1 ^ (e1 - 1) * (2 * m * p1) := by
        rw [h4, ← Nat.mul_add, h5]
      linarith
    omega
  have hms_p2 : m * s * p1 ^ 2 < LIMIT * u := by
    have hpow_pos : 0 < p1 ^ (e1 - 1) := pow_pos hp1.pos _
    have h1 : p1 ^ (e1 - 1) * (m * s * p1 ^ 2) ≤ m1 * (s1 - E) := by
      have hle_e : p1 ^ (e1 - 1) * p1 ^ 2 ≤ p1 ^ e1 * p1 ^ e1 := by
        rw [hp1_pow]
        have h1le : 1 ≤ p1 ^ (e1 - 1) := Nat.one_le_pow _ _ hp1.pos
        have : p1 ^ (e1 - 1) * p1 ^ 2 = (p1 ^ (e1 - 1) * p1) * (1 * p1) := by ring
        rw [this]
        exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul h1le le_rfl)
      calc p1 ^ (e1 - 1) * (m * s * p1 ^ 2)
          = m * s * (p1 ^ (e1 - 1) * p1 ^ 2) := by ring
        _ ≤ m * s * (p1 ^ e1 * p1 ^ e1) := Nat.mul_le_mul_left (m * s) hle_e
        _ = m1 * (s * p1 ^ e1) := by ring
        _ ≤ m1 * (s1 - E) := Nat.mul_le_mul_left m1 hs1_sub
    have h2 : m1 * (s1 - E) < p1 ^ (e1 - 1) * (LIMIT * u) := by
      calc m1 * (s1 - E) < LIMIT * D1 := hb1
        _ ≤ LIMIT * (p1 ^ (e1 - 1) * u) := Nat.mul_le_mul_left LIMIT hD1_le
        _ = p1 ^ (e1 - 1) * (LIMIT * u) := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
  have hus : D * p1 = u + s := (Nat.sub_add_cancel (le_of_lt hD_p1_gt)).symm
  have hamgm : 4 * u * s ≤ (u + s) ^ 2 := by
    zify; nlinarith [sq_nonneg ((u : ℤ) - (s : ℤ))]
  have hmul_u : u * (4 * m * s * s) < u * (LIMIT * D * D) := by
    calc u * (4 * m * s * s)
        = m * s * (4 * u * s) := by ring
      _ ≤ m * s * (u + s) ^ 2 := Nat.mul_le_mul_left (m * s) hamgm
      _ = m * s * (D * p1) ^ 2 := by rw [hus]
      _ = (m * s * p1 ^ 2) * D ^ 2 := by ring
      _ < (LIMIT * u) * D ^ 2 := Nat.mul_lt_mul_of_pos_right hms_p2 (pow_pos (by omega) 2)
      _ = u * (LIMIT * D * D) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul_u

private lemma validTail_bound3 {m s E mode p1 e1 p2 e2 p3 e3 : ℕ}
    (hv : ValidTail m s E mode [(p1, e1), (p2, e2), (p3, e3)]) (hdef : s < 2 * m)
    (hE : 0 < E) (hsE : E ≤ s) :
    27 * m * s * s * s < LIMIT * (2 * m - s) * (2 * m - s) * (2 * m - s) := by
  obtain ⟨hp1, _, he1, _, _, _, _, _, _, hdef1, _, hrec⟩ := hv
  have hdef1' : s * sigma 1 (p1 ^ e1) < 2 * (m * p1 ^ e1) := hdef1 (by simp)
  have hs1E : E ≤ s * sigma 1 (p1 ^ e1) :=
    le_trans hsE (Nat.le_mul_of_pos_right s (by have := sigma_prime_pow_ge_add_one hp1 he1; omega))
  have hb2 := validTail_bound2 hrec hdef1' hE hs1E
  set D := 2 * m - s
  set m1 := m * p1 ^ e1
  set s1 := s * sigma 1 (p1 ^ e1)
  set D1 := 2 * m1 - s1
  have hge1 := sigma_prime_pow_ge_add_pred hp1 he1
  have hge1' := sigma_prime_pow_ge_add_one hp1 he1
  have hs1_ge : s * p1 ^ e1 ≤ s1 :=
    Nat.mul_le_mul_left s (by omega)
  have hp1_pow : p1 ^ e1 = p1 ^ (e1 - 1) * p1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he1; simp [pow_succ]
  have hD_p1_gt : s < D * p1 := by
    have h1 : s * (p1 ^ e1 + p1 ^ (e1 - 1)) < 2 * m * p1 ^ e1 := by
      calc s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ s1 := Nat.mul_le_mul_left s hge1
        _ < 2 * m1 := hdef1'
        _ = 2 * m * p1 ^ e1 := by ring
    have h2 : p1 ^ (e1 - 1) * (s * p1 + s) < p1 ^ (e1 - 1) * (2 * m * p1) := by
      have : p1 ^ (e1 - 1) * (s * p1 + s) = s * (p1 ^ e1 + p1 ^ (e1 - 1)) := by rw [hp1_pow]; ring
      have : p1 ^ (e1 - 1) * (2 * m * p1) = 2 * m * p1 ^ e1 := by rw [hp1_pow]; ring
      linarith
    have h3 : s * p1 + s < 2 * m * p1 := Nat.lt_of_mul_lt_mul_left h2
    have h4 : D * p1 + s * p1 = 2 * m * p1 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    omega
  set u := D * p1 - s
  have hu_pos : 0 < u := by omega
  have hD1_le : D1 ≤ p1 ^ (e1 - 1) * u := by
    have h1 : s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ s1 := Nat.mul_le_mul_left s hge1
    have h2 : D1 + s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ 2 * m * p1 ^ e1 := by
      have : D1 + s1 = 2 * m * p1 ^ e1 := by rw [Nat.sub_add_cancel (le_of_lt hdef1')]; ring
      omega
    have h3 : p1 ^ (e1 - 1) * u + s * (p1 ^ e1 + p1 ^ (e1 - 1)) = 2 * m * p1 ^ e1 := by
      have h4 : u + s = D * p1 := Nat.sub_add_cancel (le_of_lt hD_p1_gt)
      have h5 : D * p1 + s * p1 = 2 * m * p1 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      rw [hp1_pow]
      have : p1 ^ (e1 - 1) * (u + s) + p1 ^ (e1 - 1) * (s * p1) = p1 ^ (e1 - 1) * (2 * m * p1) := by
        rw [h4, ← Nat.mul_add, h5]
      linarith
    omega
  have h4ms : 4 * m * s * s * p1 ^ 3 < LIMIT * u ^ 2 := by
    have hpow2 : (p1 ^ (e1 - 1)) ^ 2 * p1 ^ 3 ≤ (p1 ^ e1) ^ 3 := by
      rw [hp1_pow]
      have h1le : 1 ≤ p1 ^ (e1 - 1) := Nat.one_le_pow _ _ hp1.pos
      have hLHS : (p1 ^ (e1 - 1)) ^ 2 * p1 ^ 3 = (p1 ^ (e1 - 1)) ^ 2 * 1 * p1 ^ 3 := by ring
      have hRHS : (p1 ^ (e1 - 1) * p1) ^ 3 = (p1 ^ (e1 - 1)) ^ 2 * p1 ^ (e1 - 1) * p1 ^ 3 := by ring
      rw [hLHS, hRHS]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1le)
    have h1 : (p1 ^ (e1 - 1)) ^ 2 * (4 * m * s * s * p1 ^ 3) ≤ 4 * m1 * s1 * s1 := by
      calc (p1 ^ (e1 - 1)) ^ 2 * (4 * m * s * s * p1 ^ 3)
          = 4 * m * s * s * ((p1 ^ (e1 - 1)) ^ 2 * p1 ^ 3) := by ring
        _ ≤ 4 * m * s * s * (p1 ^ e1) ^ 3 := Nat.mul_le_mul_left _ hpow2
        _ = 4 * m1 * (s * p1 ^ e1) * (s * p1 ^ e1) := by ring
        _ ≤ 4 * m1 * s1 * s1 := Nat.mul_le_mul (Nat.mul_le_mul_left (4 * m1) hs1_ge) hs1_ge
    have h2 : 4 * m1 * s1 * s1 < (p1 ^ (e1 - 1)) ^ 2 * (LIMIT * u ^ 2) := by
      calc 4 * m1 * s1 * s1 < LIMIT * D1 * D1 := hb2
        _ ≤ LIMIT * (p1 ^ (e1 - 1) * u) * (p1 ^ (e1 - 1) * u) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left LIMIT hD1_le) hD1_le
        _ = (p1 ^ (e1 - 1)) ^ 2 * (LIMIT * u ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
  have hus : D * p1 = u + s := (Nat.sub_add_cancel (le_of_lt hD_p1_gt)).symm
  have hamgm : 27 * u ^ 2 * s ≤ 4 * (u + s) ^ 3 := by
    zify
    have : 4 * ((u : ℤ) + s) ^ 3 - 27 * (u : ℤ) ^ 2 * s = (u - 2 * s) ^ 2 * (4 * u + s) := by ring
    have hnn : 0 ≤ ((u : ℤ) - 2 * s) ^ 2 * (4 * u + s) := by positivity
    linarith
  have hmul_u2 : u ^ 2 * (27 * m * s * s * s) < u ^ 2 * (LIMIT * D * D * D) := by
    have hD_pos : 0 < D := by omega
    calc u ^ 2 * (27 * m * s * s * s)
        = m * s * s * (27 * u ^ 2 * s) := by ring
      _ ≤ m * s * s * (4 * (u + s) ^ 3) := Nat.mul_le_mul_left _ hamgm
      _ = m * s * s * (4 * (D * p1) ^ 3) := by rw [hus]
      _ = (4 * m * s * s * p1 ^ 3) * D ^ 3 := by ring
      _ < (LIMIT * u ^ 2) * D ^ 3 := Nat.mul_lt_mul_of_pos_right h4ms (pow_pos hD_pos 3)
      _ = u ^ 2 * (LIMIT * D * D * D) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul_u2

private lemma validTail_bound4 {m s E mode p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hv : ValidTail m s E mode [(p1, e1), (p2, e2), (p3, e3), (p4, e4)]) (hdef : s < 2 * m)
    (hE : 0 < E) (hsE : E ≤ s) :
    256 * m * s ^ 4 < LIMIT * (2 * m - s) ^ 4 := by
  obtain ⟨hp1, _, he1, _, _, _, _, _, _, hdef1, _, hrec⟩ := hv
  have hdef1' : s * sigma 1 (p1 ^ e1) < 2 * (m * p1 ^ e1) := hdef1 (by simp)
  have hs1E : E ≤ s * sigma 1 (p1 ^ e1) :=
    le_trans hsE (Nat.le_mul_of_pos_right s (by have := sigma_prime_pow_ge_add_one hp1 he1; omega))
  have hb3 := validTail_bound3 hrec hdef1' hE hs1E
  set D := 2 * m - s
  set m1 := m * p1 ^ e1
  set s1 := s * sigma 1 (p1 ^ e1)
  set D1 := 2 * m1 - s1
  have hge1 := sigma_prime_pow_ge_add_pred hp1 he1
  have hge1' := sigma_prime_pow_ge_add_one hp1 he1
  have hs1_ge : s * p1 ^ e1 ≤ s1 := Nat.mul_le_mul_left s (by omega)
  have hp1_pow : p1 ^ e1 = p1 ^ (e1 - 1) * p1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he1; simp [pow_succ]
  have hD_p1_gt : s < D * p1 := by
    have h1 : s * (p1 ^ e1 + p1 ^ (e1 - 1)) < 2 * m * p1 ^ e1 := by
      calc s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ s1 := Nat.mul_le_mul_left s hge1
        _ < 2 * m1 := hdef1'
        _ = 2 * m * p1 ^ e1 := by ring
    have h2 : p1 ^ (e1 - 1) * (s * p1 + s) < p1 ^ (e1 - 1) * (2 * m * p1) := by
      have : p1 ^ (e1 - 1) * (s * p1 + s) = s * (p1 ^ e1 + p1 ^ (e1 - 1)) := by rw [hp1_pow]; ring
      have : p1 ^ (e1 - 1) * (2 * m * p1) = 2 * m * p1 ^ e1 := by rw [hp1_pow]; ring
      linarith
    have h3 : s * p1 + s < 2 * m * p1 := Nat.lt_of_mul_lt_mul_left h2
    have h4 : D * p1 + s * p1 = 2 * m * p1 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    omega
  set u := D * p1 - s
  have hu_pos : 0 < u := by omega
  have hD1_le : D1 ≤ p1 ^ (e1 - 1) * u := by
    have h1 : s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ s1 := Nat.mul_le_mul_left s hge1
    have h2 : D1 + s * (p1 ^ e1 + p1 ^ (e1 - 1)) ≤ 2 * m * p1 ^ e1 := by
      have : D1 + s1 = 2 * m * p1 ^ e1 := by rw [Nat.sub_add_cancel (le_of_lt hdef1')]; ring
      omega
    have h3 : p1 ^ (e1 - 1) * u + s * (p1 ^ e1 + p1 ^ (e1 - 1)) = 2 * m * p1 ^ e1 := by
      have h4 : u + s = D * p1 := Nat.sub_add_cancel (le_of_lt hD_p1_gt)
      have h5 : D * p1 + s * p1 = 2 * m * p1 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      rw [hp1_pow]
      have : p1 ^ (e1 - 1) * (u + s) + p1 ^ (e1 - 1) * (s * p1) = p1 ^ (e1 - 1) * (2 * m * p1) := by
        rw [h4, ← Nat.mul_add, h5]
      linarith
    omega
  have h27ms : 27 * m * s ^ 3 * p1 ^ 4 < LIMIT * u ^ 3 := by
    have hpow3 : (p1 ^ (e1 - 1)) ^ 3 * p1 ^ 4 ≤ (p1 ^ e1) ^ 4 := by
      rw [hp1_pow]
      have h1le : 1 ≤ p1 ^ (e1 - 1) := Nat.one_le_pow _ _ hp1.pos
      have hLHS : (p1 ^ (e1 - 1)) ^ 3 * p1 ^ 4 = (p1 ^ (e1 - 1)) ^ 3 * 1 * p1 ^ 4 := by ring
      have hRHS : (p1 ^ (e1 - 1) * p1) ^ 4 = (p1 ^ (e1 - 1)) ^ 3 * p1 ^ (e1 - 1) * p1 ^ 4 := by ring
      rw [hLHS, hRHS]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1le)
    have h1 : (p1 ^ (e1 - 1)) ^ 3 * (27 * m * s ^ 3 * p1 ^ 4) ≤ 27 * m1 * s1 * s1 * s1 := by
      have hs3 : (s * p1 ^ e1) ^ 3 ≤ s1 ^ 3 := Nat.pow_le_pow_left hs1_ge 3
      calc (p1 ^ (e1 - 1)) ^ 3 * (27 * m * s ^ 3 * p1 ^ 4)
          = 27 * m * s ^ 3 * ((p1 ^ (e1 - 1)) ^ 3 * p1 ^ 4) := by ring
        _ ≤ 27 * m * s ^ 3 * (p1 ^ e1) ^ 4 := Nat.mul_le_mul_left _ hpow3
        _ = 27 * m1 * (s * p1 ^ e1) ^ 3 := by ring
        _ ≤ 27 * m1 * s1 ^ 3 := Nat.mul_le_mul_left _ hs3
        _ = 27 * m1 * s1 * s1 * s1 := by ring
    have h2 : 27 * m1 * s1 * s1 * s1 < (p1 ^ (e1 - 1)) ^ 3 * (LIMIT * u ^ 3) := by
      have hD3 : D1 ^ 3 ≤ (p1 ^ (e1 - 1) * u) ^ 3 := Nat.pow_le_pow_left hD1_le 3
      calc 27 * m1 * s1 * s1 * s1 < LIMIT * D1 * D1 * D1 := hb3
        _ = LIMIT * D1 ^ 3 := by ring
        _ ≤ LIMIT * (p1 ^ (e1 - 1) * u) ^ 3 := Nat.mul_le_mul_left LIMIT hD3
        _ = (p1 ^ (e1 - 1)) ^ 3 * (LIMIT * u ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
  have hus : D * p1 = u + s := (Nat.sub_add_cancel (le_of_lt hD_p1_gt)).symm
  have hamgm : 256 * u ^ 3 * s ≤ 27 * (u + s) ^ 4 := by
    zify
    have : 27 * ((u : ℤ) + s) ^ 4 - 256 * (u : ℤ) ^ 3 * s =
        (u - 3 * s) ^ 2 * (27 * u ^ 2 + 14 * u * s + 3 * s ^ 2) := by ring
    have hnn : 0 ≤ ((u : ℤ) - 3 * s) ^ 2 * (27 * u ^ 2 + 14 * u * s + 3 * s ^ 2) := by positivity
    linarith
  have hmul_u3 : u ^ 3 * (256 * m * s ^ 4) < u ^ 3 * (LIMIT * D ^ 4) := by
    have hD_pos : 0 < D := by omega
    calc u ^ 3 * (256 * m * s ^ 4)
        = m * s ^ 3 * (256 * u ^ 3 * s) := by ring
      _ ≤ m * s ^ 3 * (27 * (u + s) ^ 4) := Nat.mul_le_mul_left _ hamgm
      _ = m * s ^ 3 * (27 * (D * p1) ^ 4) := by rw [hus]
      _ = (27 * m * s ^ 3 * p1 ^ 4) * D ^ 4 := by ring
      _ < (LIMIT * u ^ 3) * D ^ 4 := Nat.mul_lt_mul_of_pos_right h27ms (pow_pos hD_pos 4)
      _ = u ^ 3 * (LIMIT * D ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul_u3

private lemma kkBound_false_of_valid {rem m s E mode : ℕ} {L : List (ℕ × ℕ)}
    (hlen : L.length = rem) (hv : ValidTail m s E mode L) (hdef : s < 2 * m)
    (hE : 0 < E) (hsE : E ≤ s) :
    kkBound rem m s (2 * m - s) = false := by
  unfold kkBound
  split
  · rcases L with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | _⟩⟩ <;> simp at hlen
    have h2 := validTail_bound2 hv hdef hE hsE
    rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; omega
  · rcases L with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | _⟩⟩⟩ <;> simp at hlen
    have h3 := validTail_bound3 hv hdef hE hsE
    rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; omega
  · rcases L with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
    have h4 := validTail_bound4 hv hdef hE hsE
    rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq, powNat_eq, powNat_eq] at h; omega
  · rfl

private lemma checkSqLeaf_sound {m s p e0 E mode fuel : ℕ}
    (hp : p.Prime) (hmode : ModeAllows mode E)
    (hfuel : ∀ e, e0 + fuel ≤ e → LIMIT ≤ m * p ^ e)
    (hcheck : checkSqLeaf m s p (p ^ e0) (sigma 1 (p ^ e0)) mode fuel = true) :
    ∀ e, e0 ≤ e → m * p ^ e < LIMIT → s * sigma 1 (p ^ e) ≠ 2 * m * p ^ e + E := by
  induction fuel generalizing e0 with
  | zero =>
    intro e he hlt
    exact absurd (hfuel e (by omega)) (not_le_of_gt hlt)
  | succ fuel ih =>
    intro e he hlt
    simp only [checkSqLeaf] at hcheck
    by_cases hlim : Nat.ble LIMIT (m * p ^ e0) = true
    · rw [Nat.ble_eq] at hlim
      have : m * p ^ e0 ≤ m * p ^ e := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos he)
      omega
    · rw [Bool.not_eq_true] at hlim
      rw [hlim] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases heq : e = e0
      · subst heq
        intro hbad
        have hok_false :
            (if Nat.beq mode 2 then !Nat.beq (s * sigma 1 (p ^ e)) (2 * m * p ^ e + 42)
             else if Nat.beq (s * sigma 1 (p ^ e)) (2 * m * p ^ e + 2) then false
             else if Nat.beq mode 1 && Nat.beq (s * sigma 1 (p ^ e)) (2 * m * p ^ e + 22) then false
             else true) = false := by
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [Nat.beq_eq, hbad]
        rw [hok_false] at hcheck; simp at hcheck
      · have hok_true :
            (if Nat.beq mode 2 then !Nat.beq (s * sigma 1 (p ^ e0)) (2 * m * p ^ e0 + 42)
             else if Nat.beq (s * sigma 1 (p ^ e0)) (2 * m * p ^ e0 + 2) then false
             else if Nat.beq mode 1 && Nat.beq (s * sigma 1 (p ^ e0)) (2 * m * p ^ e0 + 22) then false
             else true) = true := by
          cases hok : (if Nat.beq mode 2 then !Nat.beq (s * sigma 1 (p ^ e0)) (2 * m * p ^ e0 + 42)
             else if Nat.beq (s * sigma 1 (p ^ e0)) (2 * m * p ^ e0 + 2) then false
             else if Nat.beq mode 1 && Nat.beq (s * sigma 1 (p ^ e0)) (2 * m * p ^ e0 + 22) then false
             else true)
          · rw [hok] at hcheck; simp at hcheck
          · rfl
        rw [hok_true] at hcheck
        simp only [↓reduceIte] at hcheck
        rw [← pow_succ, ← sigma_prime_pow_succ hp e0] at hcheck
        exact ih (fun e' he' => hfuel e' (by omega)) hcheck e (by omega) hlt

private lemma checkLeaf_sound {m s p0 E mode p e : ℕ}
    (hm : 0 < m) (hdef : s < 2 * m) (hs42 : 42 < s) (hmode : ModeAllows mode E) (hp0 : p0 ≤ p)
    (hv : ValidTail m s E mode [(p, e)])
    (hcheck : checkLeaf m s p0 mode = true) : False := by
  have hE_pos : 0 < E := by rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hE_le : E ≤ (if Nat.beq mode 2 then 42 else 22) := by
    rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hb1 := validTail_bound1 hv hdef hE_pos
  have hb1' : m * (s - (if Nat.beq mode 2 then 42 else 22)) < LIMIT * (2 * m - s) := by
    have : s - (if Nat.beq mode 2 then 42 else 22) ≤ s - E := Nat.sub_le_sub_left hE_le s
    exact lt_of_le_of_lt (Nat.mul_le_mul_left m this) hb1
  simp only [checkLeaf] at hcheck
  have hnot_lim : Nat.ble (LIMIT * (2 * m - s)) (m * (s - if Nat.beq mode 2 then 42 else 22)) = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; omega
  rw [hnot_lim] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨hok2, hok22⟩, hok42⟩, hokSq⟩ := hcheck
  obtain ⟨hp, hp11, he, _, _, _, hnot3, hnot5, hlt, _, _, hend⟩ := hv
  simp only [ValidTail] at hend
  set D := 2 * m - s
  have hD_pos : 0 < D := by omega
  have hndiv : hasSmallDiv p smallDivs = false :=
    hasSmallDiv_false_of_prime hp smallDivs (by decide)
  by_cases he1 : e = 1
  · subst he1
    rw [pow_one] at hend hlt hnot3 hnot5
    rw [sigma_one_prime hp] at hend hnot3 hnot5
    have hDp : D * p = s - E := by
      have : D * p + s * p = 2 * m * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have : 2 * (m * p) = 2 * m * p := by ring
      have : s * (p + 1) = s * p + s := by ring
      omega
    have hEs : E < s := by
      have : 0 < D * p := Nat.mul_pos hD_pos hp.pos
      omega
    have hmod0 : (s - E) % D = 0 := by rw [← hDp, mul_comm]; exact Nat.mul_mod_left p D
    have hdivp : (s - E) / D = p := by rw [← hDp, Nat.mul_div_cancel_left p hD_pos]
    have hnot3' : Nat.beq ((p + 1) % 3) 0 = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; exact hnot3 (Nat.dvd_of_mod_eq_zero h)
    have hnot5' : Nat.beq ((p + 1) % 5) 0 = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; exact hnot5 (Nat.dvd_of_mod_eq_zero h)
    rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · simp [Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, hEs, hmod0, hdivp, hp0, hlt, hnot3', hnot5', hndiv] at hok2
    · simp [Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, hEs, hmod0, hdivp, hp0, hlt, hnot3', hnot5', hndiv] at hok2
    · simp [Nat.blt_eq, Nat.ble_eq, hEs, hmod0, hdivp, hp0, hlt, hnot3', hnot5', hndiv] at hok22
    · simp [Nat.blt_eq, Nat.ble_eq, hEs, hmod0, hdivp, hp0, hlt, hnot3', hnot5', hndiv] at hok42
  · have he2 : 2 ≤ e := by omega
    have hsp_lt : s * (p + 1) < 2 * m * p := by
      by_contra hge; push Not at hge
      have hge_sig : p ^ e + p ^ (e - 1) + 1 ≤ sigma 1 (p ^ e) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he2
        rw [sigma_prime_pow_succ hp (k + 1)]
        have h2 := sigma_prime_pow_ge_add_pred hp (by omega : 1 ≤ k + 1)
        have h3 : k + 1 - 1 = k := by omega
        have h4 : k + 2 - 1 = k + 1 := by omega
        rw [h3] at h2; rw [h4]
        have h5 : (p ^ (k + 1) + p ^ k) * p = p ^ (k + 2) + p ^ (k + 1) := by rw [pow_succ, pow_succ]; ring
        have := Nat.mul_le_mul_right p h2
        omega
      have hmul_pe : 2 * m * p ^ e ≤ s * (p ^ e + p ^ (e - 1)) := by
        have hpow : p ^ e = p * p ^ (e - 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he2; simp [pow_succ']
        calc 2 * m * p ^ e = (2 * m * p) * p ^ (e - 1) := by rw [hpow]; ring
          _ ≤ (s * (p + 1)) * p ^ (e - 1) := Nat.mul_le_mul_right _ hge
          _ = s * (p ^ e + p ^ (e - 1)) := by rw [hpow]; ring
      have hEs : s ≤ E := by
        have h1 : s * (p ^ e + p ^ (e - 1)) + s ≤ s * sigma 1 (p ^ e) := by
          have := Nat.mul_le_mul_left s hge_sig; linarith
        have h2 : 2 * (m * p ^ e) = 2 * m * p ^ e := by ring
        omega
      have hE42 : E ≤ 42 := by rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega
      omega
    have hDp_gt : s < D * p := by
      have h1 : D * p + s * p = 2 * m * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have h2 : s * (p + 1) = s * p + s := by ring
      omega
    have hDp_lt : D * (p - 1) < s := by
      have hlt_sig := sigma_prime_pow_mul_pred_lt hp e
      have h1 : 2 * m * p ^ e * (p - 1) < s * (p * p ^ e) := by
        calc 2 * m * p ^ e * (p - 1) < (2 * m * p ^ e + E) * (p - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = (2 * (m * p ^ e) + E) * (p - 1) := by ring
          _ = s * sigma 1 (p ^ e) * (p - 1) := by rw [hend]
          _ = s * (sigma 1 (p ^ e) * (p - 1)) := by ring
          _ < s * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left hlt_sig (by omega)
      have h2 : (2 * m * (p - 1)) * p ^ e < (s * p) * p ^ e := by linarith
      have h3 : 2 * m * (p - 1) < s * p := Nat.lt_of_mul_lt_mul_right h2
      have h4 : D * (p - 1) + s * (p - 1) = 2 * m * (p - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have h5 : s * (p - 1) + s = s * p := by
        have := Nat.sub_add_cancel hp.pos; nlinarith
      omega
    have hp_eq : p = s / D + 1 := by
      have h1 : s / D < p := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact hDp_gt)
      have h2 : p - 1 ≤ s / D := (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact le_of_lt hDp_lt)
      omega
    have hmpp_lt : m * p * p < LIMIT := by
      have hsq : p * p ≤ p ^ e := by
        rw [← sq]; exact Nat.pow_le_pow_right hp.pos he2
      calc m * p * p = m * (p * p) := by ring
        _ ≤ m * p ^ e := Nat.mul_le_mul_left m hsq
        _ < LIMIT := hlt
    rw [← hp_eq] at hokSq
    simp only [Nat.ble_eq, Nat.blt_eq, hp0, hmpp_lt, and_self, ↓reduceIte, hndiv, Bool.false_eq_true] at hokSq
    have hsq_eq : p ^ 2 = p * p := sq p
    have hsig_sq : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
      rw [sigma_one_apply_prime_pow hp]; norm_num [Finset.sum_range_succ]; ring
    rw [← hsq_eq, ← hsig_sq] at hokSq
    have hfuel : ∀ e', 2 + 20 ≤ e' → LIMIT ≤ m * p ^ e' := by
      intro e' he'
      have h1 : 11 ^ 22 ≤ p ^ e' :=
        le_trans (Nat.pow_le_pow_left hp11 22) (Nat.pow_le_pow_right hp.pos he')
      have h2 : LIMIT ≤ 11 ^ 22 := by norm_num [LIMIT]
      calc LIMIT ≤ 11 ^ 22 := h2
        _ = 1 * 11 ^ 22 := (one_mul _).symm
        _ ≤ m * p ^ e' := Nat.mul_le_mul hm h1
    exact checkSqLeaf_sound hp hmode hfuel hokSq e he2 hlt (by linarith [hend])

private def ListComp (ps : List ℕ) : Prop :=
  ∀ r, r.Prime → (match ps with | [] => False | p0 :: _ => p0 ≤ r) → r ≤ 1637 → r ∈ ps

private def HeadLe (L : List (ℕ × ℕ)) (ps : List ℕ) : Prop :=
  match L, ps with | (p, _) :: _, p0 :: _ => p0 ≤ p | _, _ => True

private lemma prodRem_le_tail {rem : ℕ} :
    ∀ (ps : List ℕ) (L : List (ℕ × ℕ)),
      L.length = rem →
      ps.Pairwise (· < ·) →
      (L.map Prod.fst).Pairwise (· < ·) →
      (∀ x ∈ L, x.1.Prime) →
      ListComp ps →
      HeadLe L ps →
      (∀ q ∈ ps, 2 ≤ q ∧ q ≤ 1637) →
      (L.map (fun x => sigma 1 (x.1 ^ x.2))).prod * (prodRem rem ps).2 ≤
        (prodRem rem ps).1 * (L.map (fun x => x.1 ^ x.2)).prod := by
  induction rem with
  | zero =>
    intro ps L hlen
    cases L <;> simp at hlen ⊢
    simp [prodRem]
  | succ rem ih =>
    intro ps L hlen hps_lt hL_lt hL_pr hps_comp hle0 hps2
    rcases L with _ | ⟨⟨p, e⟩, rest⟩
    · simp at hlen
    · cases ps with
      | nil =>
        simp [prodRem]
      | cons q qs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.pairwise_cons] at hps_lt
        simp only [List.map_cons, List.pairwise_cons, List.mem_map, Prod.exists] at hL_lt
        have hpP : p.Prime := hL_pr (p, e) (List.mem_cons_self ..)
        have hqp : q ≤ p := hle0
        have hq2 : 2 ≤ q := (hps2 q (List.mem_cons_self ..)).1
        have h1 : sigma 1 (p ^ e) * (q - 1) ≤ q * p ^ e :=
          le_of_lt (sigma_prime_pow_mul_pred_le_of_le hpP hqp hq2)
        have hqs_comp : ListComp qs := by
          intro r hr hq0 hr1637
          cases qs with
          | nil => exact False.elim hq0
          | cons q0 qs' =>
            have hqr : q < r := lt_of_lt_of_le (hps_lt.1 q0 (List.mem_cons_self ..)) hq0
            have hr_in := hps_comp r hr (le_of_lt hqr) hr1637
            rcases List.mem_cons.mp hr_in with rfl | hin
            · omega
            · exact hin
        have hrest_le : HeadLe rest qs := by
          cases rest with
          | nil => trivial
          | cons pe' rest' =>
            cases qs with
            | nil => trivial
            | cons q0 qs' =>
              have hp_lt_p' : p < pe'.1 := hL_lt.1 pe'.1 ⟨pe'.1, pe'.2, List.mem_cons_self .., rfl⟩
              have hq_lt_p' : q < pe'.1 := lt_of_le_of_lt hqp hp_lt_p'
              by_cases h1637 : pe'.1 ≤ 1637
              · have hin := hps_comp pe'.1 (hL_pr pe' (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                  (le_of_lt hq_lt_p') h1637
                rcases List.mem_cons.mp hin with heq | hin'
                · omega
                · rcases List.mem_cons.mp hin' with rfl | hin''
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp hps_lt.2).1 pe'.1 hin'')
              · have hq0_le : q0 ≤ 1637 := (hps2 q0 (List.mem_cons_of_mem q (List.mem_cons_self ..))).2
                simp only [HeadLe]; omega
        have hih := ih qs rest hlen hps_lt.2 hL_lt.2
          (fun x hx => hL_pr x (List.mem_cons_of_mem _ hx)) hqs_comp hrest_le
          (fun x hx => hps2 x (List.mem_cons_of_mem _ hx))
        simp only [prodRem, List.map_cons, List.prod_cons]
        calc sigma 1 (p ^ e) * (rest.map (fun x => sigma 1 (x.1 ^ x.2))).prod * ((q - 1) * (prodRem rem qs).2)
            = (sigma 1 (p ^ e) * (q - 1)) * ((rest.map (fun x => sigma 1 (x.1 ^ x.2))).prod * (prodRem rem qs).2) := by ring
          _ ≤ (q * p ^ e) * ((prodRem rem qs).1 * (rest.map (fun x => x.1 ^ x.2)).prod) :=
              Nat.mul_le_mul h1 hih
          _ = q * (prodRem rem qs).1 * (p ^ e * (rest.map (fun x => x.1 ^ x.2)).prod) := by ring

private lemma validTail_pairwise {m s E mode : ℕ} {L : List (ℕ × ℕ)}
    (hv : ValidTail m s E mode L) : (L.map Prod.fst).Pairwise (· < ·) := by
  induction L generalizing m s mode with
  | nil => simp
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    obtain ⟨_, _, _, _, hlt, _, _, _, _, _, _, hrec⟩ := hv
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, Prod.exists]
    exact ⟨fun q ⟨q', e', hmem, hq⟩ => hq ▸ hlt (q', e') hmem, ih hrec⟩

private lemma validTail_primes {m s E mode : ℕ} {L : List (ℕ × ℕ)}
    (hv : ValidTail m s E mode L) : ∀ x ∈ L, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 := by
  induction L generalizing m s mode with
  | nil => intro x hx; cases hx
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    obtain ⟨hp, hp11, he, _, _, _, _, _, _, _, _, hrec⟩ := hv
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨hp, hp11, he⟩
    · exact ih hrec x hmem

private lemma pow_le_list_prod {p : ℕ} :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, p ≤ x.1 ∧ 1 ≤ x.2) →
      p ^ L.length ≤ (L.map (fun x => x.1 ^ x.2)).prod := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons pe rest ih =>
    intro h
    rcases pe with ⟨q, e⟩
    have hq := h (q, e) (List.mem_cons_self ..)
    have h1 : p ≤ q ^ e := le_trans hq.1 (Nat.le_self_pow (by omega) q)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul h1 h2

private lemma sigma_prod_le_uniform {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1.Prime ∧ p ≤ x.1) →
      (L.map (fun x => sigma 1 (x.1 ^ x.2))).prod * (p - 1) ^ L.length ≤
        p ^ L.length * (L.map (fun x => x.1 ^ x.2)).prod := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons pe rest ih =>
    intro h
    rcases pe with ⟨q, e⟩
    have hq := h (q, e) (List.mem_cons_self ..)
    have h1 : sigma 1 (q ^ e) * (p - 1) ≤ p * q ^ e :=
      le_of_lt (sigma_prime_pow_mul_pred_le_of_le hq.1 hq.2 hp2)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    calc sigma 1 (q ^ e) * (rest.map (fun x => sigma 1 (x.1 ^ x.2))).prod * ((p - 1) * (p - 1) ^ rest.length)
        = (sigma 1 (q ^ e) * (p - 1)) * ((rest.map (fun x => sigma 1 (x.1 ^ x.2))).prod * (p - 1) ^ rest.length) := by ring
      _ ≤ (p * q ^ e) * (p ^ rest.length * (rest.map (fun x => x.1 ^ x.2)).prod) := Nat.mul_le_mul h1 h2
      _ = p * p ^ rest.length * (q ^ e * (rest.map (fun x => x.1 ^ x.2)).prod) := by ring

private lemma checkPows_sound {rec : ℕ → ℕ → List ℕ → ℕ → Bool}
    {m s p : ℕ} {rest : List ℕ} {rem1 mode qnext e0 E fuel : ℕ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hm : 0 < m) (hm_odd : Odd m) (hm_not7 : ¬ 7 ∣ m)
    (hs42 : 42 < s) (hmode : ModeAllows mode E) (hrem1 : 1 ≤ rem1)
    (hrec_sound : ∀ m' s' mode' Lrest,
      0 < m' → Odd m' → ¬ 7 ∣ m' → s' < 2 * m' → 42 < s' → ModeAllows mode' E →
      Lrest.length = rem1 → ValidTail m' s' E mode' Lrest → HeadLe Lrest rest →
      rec m' s' rest mode' = true → False)
    (hfuel : ∀ e, e0 + fuel ≤ e → LIMIT ≤ m * p ^ e * qnext ^ rem1)
    (hcheck : checkPows rec m s p rest rem1 mode qnext (p ^ e0) (sigma 1 (p ^ e0)) fuel = true) :
    ∀ e Lrest, e0 ≤ e → Lrest.length = rem1 →
      (match Lrest with | [] => True | (q, _) :: _ => qnext ≤ q) →
      HeadLe Lrest rest →
      ValidTail m s E mode ((p, e) :: Lrest) → False := by
  have hE_pos : 0 < E := by rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hE_le42 : E ≤ 42 := by rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hE_le_mode : E ≤ (if Nat.beq mode 2 then 42 else 22) := by
    rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  induction fuel generalizing e0 with
  | zero =>
    intro e Lrest he hlen hqnext _ hv
    have hlt := validTail_prod_lt hv (by simp)
    simp only [List.map_cons, List.prod_cons] at hlt
    have hpw := pow_le_list_prod Lrest (fun x hx => by
      have hpr := validTail_primes hv x (List.mem_cons_of_mem _ hx)
      have hpw_lt := validTail_pairwise hv
      simp only [List.map_cons, List.pairwise_cons, List.mem_map, Prod.exists] at hpw_lt
      cases Lrest with
      | nil => cases hx
      | cons y ys =>
        rcases List.mem_cons.mp hx with rfl | hy
        · exact ⟨hqnext, hpr.2.2⟩
        · have hylt := (List.pairwise_cons.mp hpw_lt.2).1 x.1 (List.mem_map.mpr ⟨x, hy, rfl⟩)
          exact ⟨le_trans hqnext (le_of_lt hylt), hpr.2.2⟩)
    rw [hlen] at hpw
    have hbig := hfuel e (by omega)
    have hmul : m * p ^ e * qnext ^ rem1 ≤ m * (p ^ e * (Lrest.map (fun x => x.1 ^ x.2)).prod) := by
      have : m * p ^ e * qnext ^ rem1 ≤ m * p ^ e * (Lrest.map (fun x => x.1 ^ x.2)).prod :=
        Nat.mul_le_mul_left _ hpw
      linarith
    omega
  | succ fuel ih =>
    intro e Lrest he hlen hqnext hhead hv
    simp only [checkPows] at hcheck
    have hlt := validTail_prod_lt hv (by simp)
    simp only [List.map_cons, List.prod_cons] at hlt
    have hpw : qnext ^ rem1 ≤ (Lrest.map (fun x => x.1 ^ x.2)).prod := by
      rw [← hlen]
      refine pow_le_list_prod Lrest (fun x hx => ?_)
      have hpr := validTail_primes hv x (List.mem_cons_of_mem _ hx)
      have hpw_lt := validTail_pairwise hv
      simp only [List.map_cons, List.pairwise_cons, List.mem_map, Prod.exists] at hpw_lt
      cases Lrest with
      | nil => cases hx
      | cons y ys =>
        rcases List.mem_cons.mp hx with rfl | hy
        · exact ⟨hqnext, hpr.2.2⟩
        · have hylt := (List.pairwise_cons.mp hpw_lt.2).1 x.1 (List.mem_map.mpr ⟨x, hy, rfl⟩)
          exact ⟨le_trans hqnext (le_of_lt hylt), hpr.2.2⟩
    by_cases hlim : Nat.ble LIMIT (m * p ^ e0 * powNat qnext rem1) = true
    · rw [Nat.ble_eq, powNat_eq] at hlim
      have hpe : p ^ e0 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hmul : m * p ^ e0 * qnext ^ rem1 ≤ m * (p ^ e * (Lrest.map (fun x => x.1 ^ x.2)).prod) := by
        calc m * p ^ e0 * qnext ^ rem1
            ≤ m * p ^ e * (Lrest.map (fun x => x.1 ^ x.2)).prod :=
              Nat.mul_le_mul (Nat.mul_le_mul_left m hpe) hpw
          _ = m * (p ^ e * (Lrest.map (fun x => x.1 ^ x.2)).prod) := by ring
      omega
    · rw [Bool.not_eq_true] at hlim
      rw [hlim] at hcheck
      simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases heq : e = e0
      · subst heq
        obtain ⟨_, _, he1, _, _, _, hnot3, hnot5, _, hdef1, h1719, hrec⟩ := hv
        have hLne : Lrest ≠ [] := by intro h0; subst h0; simp at hlen; omega
        have hdef1' : s * sigma 1 (p ^ e) < 2 * (m * p ^ e) := hdef1 hLne
        have hnot3' : Nat.beq (sigma 1 (p ^ e) % 3) 0 = false := by
          rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; exact hnot3 (Nat.dvd_of_mod_eq_zero h)
        have hnot5' : Nat.beq (sigma 1 (p ^ e) % 5) 0 = false := by
          rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; exact hnot5 (Nat.dvd_of_mod_eq_zero h)
        have hdef_b : Nat.ble (2 * m * p ^ e) (s * sigma 1 (p ^ e)) = false := by
          rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h
          have : 2 * m * p ^ e = 2 * (m * p ^ e) := by ring
          omega
        have hs'42 : 42 < s * sigma 1 (p ^ e) := by
          have : 1 ≤ sigma 1 (p ^ e) := by have := sigma_prime_pow_ge_add_one hp he1; omega
          nlinarith
        have hkk : kkBound rem1 (m * p ^ e) (s * sigma 1 (p ^ e)) (2 * (m * p ^ e) - s * sigma 1 (p ^ e)) = false :=
          kkBound_false_of_valid hlen hrec hdef1' hE_pos (by omega)
        have hrem1_lim : (Nat.beq rem1 1 &&
            Nat.ble (LIMIT * (2 * (m * p ^ e) - s * sigma 1 (p ^ e)))
              (m * p ^ e * (s * sigma 1 (p ^ e) - if Nat.beq mode 2 then 42 else 22))) = false := by
          rw [Bool.eq_false_iff]; intro h
          rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
          rcases Lrest with _ | ⟨⟨q, eq_⟩, _ | _⟩ <;> simp at hlen
          · omega
          · have hb1 := validTail_bound1 hrec hdef1' hE_pos
            have hsub : s * sigma 1 (p ^ e) - (if Nat.beq mode 2 then 42 else 22) ≤
                s * sigma 1 (p ^ e) - E := Nat.sub_le_sub_left hE_le_mode _
            have hmul := Nat.mul_le_mul_left (m * p ^ e) hsub
            omega
          · omega
        -- Check gcd(sigma 1 (p^e), m) divides E!
        set g := Nat.gcd (sigma 1 (p ^ e)) m
        have hg_dvd_E : g ∣ E := by
          have hgm : g ∣ m * p ^ e := (Nat.gcd_dvd_right _ _).trans (dvd_mul_right m _)
          have hgs : g ∣ s * sigma 1 (p ^ e) := (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ s)
          exact validTail_dvd_E hrec hgm hgs
        have hg_odd : Odd g := Odd.of_dvd_nat hm_odd (Nat.gcd_dvd_right _ _)
        have hg_cond : (Nat.beq g 1 || (Nat.beq mode 1 && Nat.beq g 11)) = true := by
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
          · have hle : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd_E
            have hg1 : g = 1 := by obtain ⟨k, hk⟩ := hg_odd; omega
            simp [hg1]
          · have hle : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd_E
            have hg1 : g = 1 := by obtain ⟨k, hk⟩ := hg_odd; omega
            simp [hg1]
          · have hle : g ≤ 22 := Nat.le_of_dvd (by norm_num) hg_dvd_E
            have hg111 : g = 1 ∨ g = 11 := by
              obtain ⟨k, hk⟩ := hg_odd
              interval_cases g <;> (try norm_num at hg_dvd_E) <;> omega
            rcases hg111 with hg | hg <;> simp [hg]
          · have hg_not3 : ¬ 3 ∣ g := fun h3 => hnot3 (h3.trans (Nat.gcd_dvd_left _ _))
            have hg_not7 : ¬ 7 ∣ g := fun h7 => hm_not7 (h7.trans (Nat.gcd_dvd_right _ _))
            have hle : g ≤ 42 := Nat.le_of_dvd (by norm_num) hg_dvd_E
            have hg1 : g = 1 := by
              obtain ⟨k, hk⟩ := hg_odd
              interval_cases g <;> (try norm_num at hg_dvd_E hg_not3 hg_not7) <;> omega
            simp [hg1]
        have hok_true :
            rec (m * p ^ e) (s * sigma 1 (p ^ e)) rest
              (if Nat.beq mode 1 && (Nat.beq p 17 || Nat.beq p 19) then 0 else mode) = true := by
          simp only [hnot3', hnot5', Bool.or_self, Bool.false_eq_true, ↓reduceIte, hdef_b,
            hrem1_lim, hkk, hg_cond] at hcheck
          cases hr : rec (m * p ^ e) (s * sigma 1 (p ^ e)) rest
              (if Nat.beq mode 1 && (Nat.beq p 17 || Nat.beq p 19) then 0 else mode)
          · rw [hr] at hcheck; simp at hcheck
          · rfl
        have hmode_eq : (if Nat.beq mode 1 && (Nat.beq p 17 || Nat.beq p 19) then 0 else mode) =
            (if mode = 1 ∧ (p = 17 ∨ p = 19) then 0 else mode) := by
          by_cases hc : mode = 1 ∧ (p = 17 ∨ p = 19)
          · rw [if_pos hc]; rcases hc with ⟨rfl, rfl | rfl⟩ <;> rfl
          · rw [if_neg hc]; rw [if_neg]
            intro hb; simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hb; exact hc hb
        rw [hmode_eq] at hok_true
        have hm'_odd : Odd (m * p ^ e) :=
          hm_odd.mul ((hp.odd_of_ne_two (by omega)).pow)
        have hm'_not7 : ¬ 7 ∣ m * p ^ e := fun h7 => by
          rcases (by norm_num : Nat.Prime 7).dvd_mul.mp h7 with hm7 | hp7
          · exact hm_not7 hm7
          · have : 7 ∣ p := (by norm_num : Nat.Prime 7).dvd_of_dvd_pow hp7
            rcases hp.eq_one_or_self_of_dvd 7 this with h1 | h7p <;> omega
        exact hrec_sound (m * p ^ e) (s * sigma 1 (p ^ e)) _ Lrest
          (Nat.mul_pos hm (pow_pos hp.pos e)) hm'_odd hm'_not7 hdef1' hs'42
          (modeAllows_step hmode h1719) hlen hrec hhead hok_true
      · have hnext : checkPows rec m s p rest rem1 mode qnext (p ^ e0 * p) (sigma 1 (p ^ e0) * p + 1) fuel = true := by
          cases hok : (if Nat.beq (sigma 1 (p ^ e0) % 3) 0 || Nat.beq (sigma 1 (p ^ e0) % 5) 0 then true
              else if Nat.ble (2 * m * p ^ e0) (s * sigma 1 (p ^ e0)) then true
              else
                let m' := m * p ^ e0
                let s' := s * sigma 1 (p ^ e0)
                let D' := 2 * m' - s'
                let emax := if Nat.beq mode 2 then 42 else 22
                if Nat.beq rem1 1 && Nat.ble (LIMIT * D') (m' * (s' - emax)) then true
                else if kkBound rem1 m' s' D' then true
                else
                  let g := Nat.gcd (sigma 1 (p ^ e0)) m
                  if Nat.beq g 1 || (Nat.beq mode 1 && Nat.beq g 11) then
                    let nmode := if Nat.beq mode 1 && (Nat.beq p 17 || Nat.beq p 19) then 0 else mode
                    rec m' s' rest nmode
                  else true)
          · rw [hok] at hcheck; simp at hcheck
          · rw [hok] at hcheck; simpa using hcheck
        rw [← pow_succ, ← sigma_prime_pow_succ hp e0] at hnext
        exact ih (fun e' he' => hfuel e' (by omega)) hnext e Lrest (by omega) hlen hqnext hhead hv

private def HeadGe (p_lo : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  match L with | [] => True | (p, _) :: _ => p_lo ≤ p

private lemma ite_false_eq_true {b c : Bool} (h : (if b = true then c else false) = true) :
    b = true ∧ c = true := by
  cases b <;> cases c <;> simp at h ⊢

private lemma dfsLoop_sound {rec : ℕ → ℕ → List ℕ → ℕ → Bool}
    {m s p_lo rem mode E : ℕ} {ps : List ℕ}
    (hm : 0 < m) (hm_odd : Odd m) (hm_not7 : ¬ 7 ∣ m)
    (_hdef : s < 2 * m) (hs42 : 42 < s) (hmode : ModeAllows mode E) (hrem2 : 2 ≤ rem)
    (hps_lt : ps.Pairwise (· < ·)) (hps_comp : ListComp ps)
    (hps2 : ∀ q ∈ ps, 2 ≤ q ∧ q ≤ 1637)
    (hrec_sound : ∀ m' s' mode' ps' Lrest,
      0 < m' → Odd m' → ¬ 7 ∣ m' → s' < 2 * m' → 42 < s' → ModeAllows mode' E →
      ps'.Pairwise (· < ·) → ListComp ps' → (∀ q ∈ ps', 2 ≤ q ∧ q ≤ 1637) →
      Lrest.length = rem - 1 → ValidTail m' s' E mode' Lrest → HeadLe Lrest ps' →
      rec m' s' ps' mode' = true → False)
    (hcheck : dfsLoop rec m s p_lo rem mode ps = true) :
    ∀ L, L.length = rem → ValidTail m s E mode L → HeadGe p_lo L → HeadLe L ps → False := by
  have hE_pos : 0 < E := by rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega
  induction ps with
  | nil => simp [dfsLoop] at hcheck
  | cons p rest ih =>
    intro L hlen hv hplo hhead
    rcases L with _ | ⟨⟨pL, eL⟩, Lrest⟩
    · simp at hlen; omega
    · simp only [dfsLoop] at hcheck
      simp only [List.pairwise_cons] at hps_lt
      have hrest_comp : ListComp rest := by
        intro r hr hr0 hr1637
        cases rest with
        | nil => exact False.elim hr0
        | cons q0 qs' =>
          have hpr : p < r := lt_of_lt_of_le (hps_lt.1 q0 (List.mem_cons_self ..)) hr0
          rcases List.mem_cons.mp (hps_comp r hr (le_of_lt hpr) hr1637) with rfl | hin
          · omega
          · exact hin
      have hrest2 : ∀ q ∈ rest, 2 ≤ q ∧ q ≤ 1637 := fun q hq => hps2 q (List.mem_cons_of_mem p hq)
      have hL_pr : ∀ x ∈ ((pL, eL) :: Lrest), x.1.Prime := fun x hx => (validTail_primes hv x hx).1
      have hpL_P : pL.Prime := hL_pr (pL, eL) (List.mem_cons_self ..)
      have hpL11 : 11 ≤ pL := (validTail_primes hv (pL, eL) (List.mem_cons_self ..)).2.1
      have hL_pw := validTail_pairwise hv
      have hhead_rest_of_lt : p < pL → HeadLe ((pL, eL) :: Lrest) rest := by
        intro hplt
        cases rest with
        | nil => trivial
        | cons q0 qs' =>
          by_cases h1637 : pL ≤ 1637
          · rcases List.mem_cons.mp (hps_comp pL hpL_P (le_of_lt hplt) h1637) with heq | hin
            · omega
            · rcases List.mem_cons.mp hin with rfl | hin'
              · exact le_rfl
              · exact le_of_lt ((List.pairwise_cons.mp hps_lt.2).1 pL hin')
          · have hq0 := (hrest2 q0 (List.mem_cons_self ..)).2; simp only [HeadLe]; omega
      by_cases hlt_lo : Nat.blt p p_lo = true
      · rw [hlt_lo] at hcheck; simp only [↓reduceIte] at hcheck
        rw [Nat.blt_eq] at hlt_lo
        have hplt : p < pL := lt_of_lt_of_le hlt_lo hplo
        exact ih hps_lt.2 hrest_comp hrest2 hcheck ((pL, eL) :: Lrest) hlen hv hplo (hhead_rest_of_lt hplt)
      · rw [Bool.not_eq_true] at hlt_lo
        rw [hlt_lo] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
        have hp_le_pL : p ≤ pL := hhead
        -- Size check: m * p^rem < LIMIT
        have hlim_false : Nat.ble LIMIT (m * powNat p rem) = false := by
          rw [Bool.eq_false_iff]; intro h
          rw [Nat.ble_eq, powNat_eq] at h
          have hlt := validTail_prod_lt hv (by simp)
          have hpw := pow_le_list_prod ((pL, eL) :: Lrest) (fun x hx => by
            have hpr := validTail_primes hv x hx
            rcases List.mem_cons.mp hx with rfl | hm'
            · exact ⟨hp_le_pL, hpr.2.2⟩
            · simp only [List.map_cons, List.pairwise_cons, List.mem_map, Prod.exists] at hL_pw
              have hlt' := hL_pw.1 x.1 ⟨x.1, x.2, hm', rfl⟩
              exact ⟨le_trans hp_le_pL (le_of_lt hlt'), hpr.2.2⟩)
          rw [hlen] at hpw
          have := Nat.mul_le_mul_left m hpw
          omega
        rw [hlim_false] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
        -- Abundancy check: prodRem rem (p :: rest)
        have hab_false : Nat.ble (s * (prodRem rem (p :: rest)).1) (2 * m * (prodRem rem (p :: rest)).2) = false := by
          rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h
          have hpr_le := prodRem_le_tail (p :: rest) ((pL, eL) :: Lrest) hlen
            (List.pairwise_cons.mpr hps_lt) hL_pw hL_pr hps_comp hhead hps2
          have hab := validTail_abundant hv hE_pos
          set P := (((pL, eL) :: Lrest).map (fun x => x.1 ^ x.2)).prod
          set S := (((pL, eL) :: Lrest).map (fun x => sigma 1 (x.1 ^ x.2))).prod
          set a1 := (prodRem rem (p :: rest)).1
          set a2 := (prodRem rem (p :: rest)).2
          have hP_pos : 0 < P := by
            have : 1 ≤ p ^ rem := Nat.one_le_pow rem p (by have := (hps2 p (List.mem_cons_self ..)).1; omega)
            have hpw := pow_le_list_prod ((pL, eL) :: Lrest) (fun x hx => by
              have hpr := validTail_primes hv x hx
              rcases List.mem_cons.mp hx with rfl | hm'
              · exact ⟨hp_le_pL, hpr.2.2⟩
              · simp only [List.map_cons, List.pairwise_cons, List.mem_map, Prod.exists] at hL_pw
                exact ⟨le_trans hp_le_pL (le_of_lt (hL_pw.1 x.1 ⟨x.1, x.2, hm', rfl⟩)), hpr.2.2⟩)
            rw [hlen] at hpw; omega
          have h1 : 2 * m * P * a2 < s * S * a2 := by
            by_cases ha2 : a2 = 0
            · -- Wait: if a2 = 0, then h says s * a1 <= 0, impossible since s > 42 and a1 >= 1!
              have ha1_pos : 0 < a1 := by
                have : ∀ k l, (∀ x ∈ l, 0 < x) → 0 < (prodRem k l).1 := by
                  intro k; induction k with
                  | zero => intro _ _; simp [prodRem]
                  | succ k ihk =>
                    intro l hl; cases l with
                    | nil => simp [prodRem]
                    | cons x xs =>
                      simp only [prodRem]
                      exact Nat.mul_pos (hl x (List.mem_cons_self ..)) (ihk xs (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
                exact this rem (p :: rest) (fun q hq => by have := (hps2 q hq).1; omega)
              have hpos_sa1 : 0 < s * a1 := Nat.mul_pos (by omega) ha1_pos
              rw [ha2] at h; omega
            · have hlt_a2 : 2 * (m * P) * a2 < s * S * a2 :=
                Nat.mul_lt_mul_of_pos_right hab (Nat.pos_of_ne_zero ha2)
              have : 2 * m * P * a2 = 2 * (m * P) * a2 := by ring
              omega
          have h2 : s * S * a2 ≤ s * a1 * P := by
            calc s * S * a2 = s * (S * a2) := by ring
              _ ≤ s * (a1 * P) := Nat.mul_le_mul_left s hpr_le
              _ = s * a1 * P := by ring
          have h3 : s * a1 * P ≤ 2 * m * a2 * P := Nat.mul_le_mul_right P h
          linarith
        rw [hab_false] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
        obtain ⟨hokThis, hnext⟩ := ite_false_eq_true hcheck
        by_cases heq : p = pL
        · subst heq
          have hnot_skip : (Nat.beq (s % p) 0 && !(Nat.beq mode 1 && Nat.beq p 11)) = false := by
            rw [Bool.eq_false_iff]; intro h
            rw [Bool.and_eq_true, Nat.beq_eq] at h
            have hps : p ∣ s := Nat.dvd_of_mod_eq_zero h.1
            obtain ⟨_, _, heL, _, _, _, _, _, _, _, _, hrec⟩ := hv
            have hp_dvd_E : p ∣ E := validTail_dvd_E hrec (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)
              (dvd_mul_of_dvd_left hps _)
            rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
            · have := Nat.le_of_dvd (by norm_num) hp_dvd_E; omega
            · have := Nat.le_of_dvd (by norm_num) hp_dvd_E; omega
            · have hle := Nat.le_of_dvd (by norm_num) hp_dvd_E
              have hp11' : p = 11 := by
                interval_cases p <;> (try exact absurd hpL_P (by decide)) <;> (try exact absurd hp_dvd_E (by decide))
                rfl
              subst hp11'; simp at h
            · have hle := Nat.le_of_dvd (by norm_num) hp_dvd_E
              interval_cases p <;> (try exact absurd hpL_P (by decide)) <;> exact absurd hp_dvd_E (by decide)
          cases rest with
          | nil =>
            rw [hnot_skip] at hokThis; simp at hokThis
          | cons qnext rest' =>
            rw [hnot_skip] at hokThis; simp only [Bool.false_eq_true, ↓reduceIte] at hokThis
            have hhead_rest : HeadLe Lrest (qnext :: rest') := by
              cases Lrest with
              | nil => trivial
              | cons y ys =>
                simp only [List.map_cons, List.pairwise_cons] at hL_pw
                have hpy : p < y.1 := hL_pw.1 y.1 (List.mem_cons_self ..)
                by_cases h1637 : y.1 ≤ 1637
                · rcases List.mem_cons.mp (hps_comp y.1 (hL_pr y (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                    (le_of_lt hpy) h1637) with heq' | hin
                  · omega
                  · rcases List.mem_cons.mp hin with rfl | hin'
                    · exact le_rfl
                    · exact le_of_lt ((List.pairwise_cons.mp hps_lt.2).1 y.1 hin')
                · have hqn := (hrest2 qnext (List.mem_cons_self ..)).2; simp only [HeadLe]; omega
            have hlen_rest : Lrest.length = rem - 1 := by simp at hlen; omega
            have hfuel : ∀ e', 1 + 20 ≤ e' → LIMIT ≤ m * p ^ e' * qnext ^ (rem - 1) := by
              intro e' he'
              have h1 : 11 ^ 21 ≤ p ^ e' :=
                le_trans (Nat.pow_le_pow_left hpL11 21) (Nat.pow_le_pow_right hpL_P.pos he')
              have h2 : LIMIT ≤ 11 ^ 21 := by norm_num [LIMIT]
              have h3 : 1 ≤ qnext ^ (rem - 1) := Nat.one_le_pow _ _ (by have := (hrest2 qnext (List.mem_cons_self ..)).1; omega)
              calc LIMIT ≤ 11 ^ 21 := h2
                _ = 1 * 11 ^ 21 * 1 := by ring
                _ ≤ m * p ^ e' * qnext ^ (rem - 1) := Nat.mul_le_mul (Nat.mul_le_mul hm h1) h3
            have hpow_1 : p = p ^ 1 := (pow_one p).symm
            have hsig_1 : p + 1 = sigma 1 (p ^ 1) := by rw [pow_one, sigma_one_prime hpL_P]
            have hokThis' : checkPows rec m s p (qnext :: rest') (rem - 1) mode qnext (p ^ 1) (sigma 1 (p ^ 1)) 20 = true := by
              rw [← hsig_1, ← hpow_1]; exact hokThis
            have hhe1 := (validTail_primes hv (p, eL) (List.mem_cons_self ..)).2.2
            exact checkPows_sound hpL_P hpL11 hm hm_odd hm_not7 hs42 hmode (by omega)
              (fun m' s' mode' Lr hm' ho' hn7' hd' hs' hmo' hl' hv' hh' hrc =>
                hrec_sound m' s' mode' (qnext :: rest') Lr hm' ho' hn7' hd' hs' hmo'
                  hps_lt.2 hrest_comp hrest2 hl' hv' hh' hrc)
              hfuel hokThis' eL Lrest hhe1 hlen_rest
              (by cases Lrest with | nil => trivial | cons y ys => exact hhead_rest)
              hhead_rest hv
        · have hplt : p < pL := lt_of_le_of_ne hp_le_pL heq
          exact ih hps_lt.2 hrest_comp hrest2 hnext ((pL, eL) :: Lrest) hlen hv hplo (hhead_rest_of_lt hplt)

private lemma checkDFS_sound :
    ∀ (rem : ℕ) (m s mode E : ℕ) (ps : List ℕ) (L : List (ℕ × ℕ)),
      1 ≤ rem → 0 < m → Odd m → ¬ 7 ∣ m → s < 2 * m → 42 < s → ModeAllows mode E →
      ps.Pairwise (· < ·) → ListComp ps → (∀ q ∈ ps, 2 ≤ q ∧ q ≤ 1637) →
      L.length = rem → ValidTail m s E mode L → HeadLe L ps →
      checkDFS rem m s ps mode = true → False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem ih =>
    intro m s mode E ps L _ hm hm_odd hm_not7 hdef hs42 hmode hps_lt hps_comp hps2 hlen hv hhead hcheck
    cases rem with
    | zero =>
      cases L with
      | nil => simp at hlen
      | cons pe rest =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          rcases pe with ⟨p, e⟩
          cases ps with
          | nil => simp [checkDFS] at hcheck
          | cons p0 rest =>
            change checkLeaf m s p0 mode = true at hcheck
            exact checkLeaf_sound hm hdef hs42 hmode hhead hv hcheck
    | succ rem' =>
      have hE_pos : 0 < E := by rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega
      have hE_le42 : E ≤ 42 := by rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega
      simp only [checkDFS] at hcheck
      have hdef_b : Nat.ble (2 * m) s = false := by
        rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; omega
      rw [hdef_b] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      have hkk := kkBound_false_of_valid hlen hv hdef hE_pos (by omega)
      rw [hkk] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      set D := 2 * m - s
      set p_lo := s / D + 1
      have hD_pos : 0 < D := by omega
      have hp_lo_le : HeadGe p_lo L := by
        rcases L with _ | ⟨⟨p, e⟩, Lrest⟩
        · trivial
        · obtain ⟨hp, _, he, _, _, _, _, _, _, hdef1, _, _⟩ := hv
          have hLne : Lrest ≠ [] := by intro h0; subst h0; simp at hlen
          have hdef1' : s * sigma 1 (p ^ e) < 2 * (m * p ^ e) := hdef1 hLne
          have hge1 := sigma_prime_pow_ge_add_pred hp he
          have hp_pow : p ^ e = p ^ (e - 1) * p := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he; simp [pow_succ]
          have h1 : s * (p ^ e + p ^ (e - 1)) < 2 * m * p ^ e := by
            calc s * (p ^ e + p ^ (e - 1)) ≤ s * sigma 1 (p ^ e) := Nat.mul_le_mul_left s hge1
              _ < 2 * (m * p ^ e) := hdef1'
              _ = 2 * m * p ^ e := by ring
          have h2 : p ^ (e - 1) * (s * p + s) < p ^ (e - 1) * (2 * m * p) := by
            have : p ^ (e - 1) * (s * p + s) = s * (p ^ e + p ^ (e - 1)) := by rw [hp_pow]; ring
            have : p ^ (e - 1) * (2 * m * p) = 2 * m * p ^ e := by rw [hp_pow]; ring
            linarith
          have h3 : s * p + s < 2 * m * p := Nat.lt_of_mul_lt_mul_left h2
          have h4 : D * p + s * p = 2 * m * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
          have h5 : s < D * p := by omega
          have h6 : s / D < p := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact h5)
          simp only [HeadGe]; omega
      have hplo_all : ∀ x ∈ L, p_lo ≤ x.1 ∧ 1 ≤ x.2 := by
        intro x hx
        have hpr := validTail_primes hv x hx
        have hpw := validTail_pairwise hv
        rcases L with _ | ⟨⟨p1, e1⟩, Lrest⟩
        · cases hx
        · rcases List.mem_cons.mp hx with rfl | hm'
          · exact ⟨hp_lo_le, hpr.2.2⟩
          · simp only [List.map_cons, List.pairwise_cons, List.mem_map, Prod.exists] at hpw
            exact ⟨le_trans hp_lo_le (le_of_lt (hpw.1 x.1 ⟨x.1, x.2, hm', rfl⟩)), hpr.2.2⟩
      have hlim_false : Nat.ble LIMIT (m * powNat p_lo (rem' + 2)) = false := by
        rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq, powNat_eq] at h
        have hlt := validTail_prod_lt hv (by intro h0; subst h0; simp at hlen)
        have hpw := pow_le_list_prod L hplo_all
        rw [hlen, show rem' + 1 + 1 = rem' + 2 by omega] at hpw
        have := Nat.mul_le_mul_left m hpw
        omega
      rw [hlim_false] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      have hab_false : Nat.ble (s * powNat p_lo (rem' + 2)) (2 * m * powNat (p_lo - 1) (rem' + 2)) = false := by
        rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq, powNat_eq, powNat_eq] at h
        have hplo2 : 2 ≤ p_lo := by
          by_contra hlt; push Not at hlt
          have hsd : 0 ≤ s / D := Nat.zero_le _
          have hp1 : p_lo = 1 := by simp only [p_lo] at hlt ⊢; omega
          rw [hp1] at h
          simp at h; omega
        have hsig_le := sigma_prod_le_uniform hplo2 L (fun x hx => ⟨(validTail_primes hv x hx).1, (hplo_all x hx).1⟩)
        rw [hlen, show rem' + 1 + 1 = rem' + 2 by omega] at hsig_le
        have hab := validTail_abundant hv hE_pos
        set P := (L.map (fun x => x.1 ^ x.2)).prod
        set S := (L.map (fun x => sigma 1 (x.1 ^ x.2))).prod
        have h1 : 2 * m * P * (p_lo - 1) ^ (rem' + 2) < s * S * (p_lo - 1) ^ (rem' + 2) := by
          have := Nat.mul_lt_mul_of_pos_right hab (pow_pos (by omega : 0 < p_lo - 1) (rem' + 2))
          linarith
        have h2 : s * S * (p_lo - 1) ^ (rem' + 2) ≤ s * p_lo ^ (rem' + 2) * P := by
          calc s * S * (p_lo - 1) ^ (rem' + 2)
              = s * (S * (p_lo - 1) ^ (rem' + 2)) := by ring
            _ ≤ s * (p_lo ^ (rem' + 2) * P) := Nat.mul_le_mul_left s hsig_le
            _ = s * p_lo ^ (rem' + 2) * P := by ring
        have h3 : s * p_lo ^ (rem' + 2) * P ≤ 2 * m * (p_lo - 1) ^ (rem' + 2) * P :=
          Nat.mul_le_mul_right P h
        linarith
      rw [hab_false] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      exact dfsLoop_sound hm hm_odd hm_not7 hdef hs42 hmode (by omega) hps_lt hps_comp hps2
        (fun m' s' mode' ps' Lr hm' ho' hn7' hd' hs' hmo' hlt' hc' h2' hl' hv' hh' hrc =>
          ih m' s' mode' E ps' Lr (by omega) hm' ho' hn7' hd' hs' hmo' hlt' hc' h2'
            (by omega) hv' hh' hrc)
        hcheck L hlen hv hp_lo_le hhead

/- Kernel-verified DFS certificates -/

private def primeList43 : List ℕ := primeList.dropWhile (fun x => Nat.blt x 43)

private lemma primeList_bounds : ∀ q ∈ primeList, 2 ≤ q ∧ q ≤ 1637 := by decide +kernel
private lemma primeList43_sorted : primeList43.Pairwise (· < ·) := by decide +kernel
private lemma primeList43_bounds : ∀ q ∈ primeList43, 2 ≤ q ∧ q ≤ 1637 := by decide +kernel
private lemma primeList_head : primeList.head? = some 11 := by decide
private lemma primeList43_head : primeList43.head? = some 43 := by decide +kernel

private lemma primeList_comp : ListComp primeList := by
  intro r hr hge hle
  have h11 : 11 ≤ r := by
    have hh := primeList_head
    cases h : primeList with
    | nil => rw [h] at hh; simp at hh
    | cons x xs =>
      rw [h] at hh hge
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh; exact hge
  exact primeList_complete hr h11 hle

private lemma primeList43_comp : ListComp primeList43 := by
  intro r hr hge hle
  have h43 : 43 ≤ r := by
    have hh := primeList43_head
    cases h : primeList43 with
    | nil => rw [h] at hh; simp at hh
    | cons x xs =>
      rw [h] at hh hge
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh; exact hge
  have hin := primeList_complete hr (by omega) hle
  have hmem : ∀ q ∈ primeList, 43 ≤ q → q ∈ primeList43 := by
    decide +kernel
  exact hmem r hin h43

private lemma dfs_42_ok :
    checkPows (checkDFS 7) 45 78 31 primeList43 7 2 43 31 32 20 = true := by
  decide +kernel

private lemma dfs_a2_ok :
    checkDFS 8 (9 * 5 ^ 2) (13 * 31) primeList 1 = true := by
  decide +kernel

private lemma dfs_a4_ok :
    checkDFS 8 (9 * 5 ^ 4) (13 * 781) primeList 1 = true := by
  decide +kernel

private lemma dfs_a6_ok :
    checkDFS 8 (9 * 5 ^ 6) (13 * 19531) primeList 1 = true := by
  decide +kernel

private lemma dfs_a8_ok :
    checkDFS 8 (9 * 5 ^ 8) (13 * 488281) primeList 1 = true := by
  decide +kernel

private lemma dfs_a10_ok :
    checkDFS 8 (9 * 5 ^ 10) (13 * 12207031) primeList 1 = true := by
  decide +kernel

private lemma dfs_a12_ok :
    checkDFS 8 (9 * 5 ^ 12) (13 * 305175781) primeList 1 = true := by
  decide +kernel

/- ### Section 7: Abundancy bounds, prime gap helpers, and `OMA.solution` -/

private def noPrimeOpen (a b : ℕ) : Bool :=
  (List.range (b - a - 1)).all (fun i => hasSmallDiv (a + 1 + i) smallDivs)

private lemma next_prime_of_noPrimeOpen {a b p : ℕ} (hp : p.Prime) (ha : a < p)
    (h : noPrimeOpen a b = true) : b ≤ p := by
  by_contra hlt; push Not at hlt
  have hi : p - a - 1 ∈ List.range (b - a - 1) := List.mem_range.mpr (by omega)
  have hdiv := List.all_eq_true.mp h (p - a - 1) hi
  have heq : a + 1 + (p - a - 1) = p := by omega
  rw [heq] at hdiv
  have hnd := hasSmallDiv_false_of_prime hp smallDivs (by decide)
  rw [hnd] at hdiv; simp at hdiv

private lemma tail7_bounds {p2 p3 p4 p5 p6 p7 p8 q2 q3 q4 q5 q6 q7 q8 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8)
    (hge2 : q2 ≤ p2)
    (hg : noPrimeOpen q2 q3 = true ∧ noPrimeOpen q3 q4 = true ∧ noPrimeOpen q4 q5 = true ∧
          noPrimeOpen q5 q6 = true ∧ noPrimeOpen q6 q7 = true ∧ noPrimeOpen q7 q8 = true) :
    q2 ≤ p2 ∧ q3 ≤ p3 ∧ q4 ≤ p4 ∧ q5 ≤ p5 ∧ q6 ≤ p6 ∧ q7 ≤ p7 ∧ q8 ≤ p8 := by
  have g3 : q3 ≤ p3 := next_prime_of_noPrimeOpen hp3 (by omega) hg.1
  have g4 : q4 ≤ p4 := next_prime_of_noPrimeOpen hp4 (by omega) hg.2.1
  have g5 : q5 ≤ p5 := next_prime_of_noPrimeOpen hp5 (by omega) hg.2.2.1
  have g6 : q6 ≤ p6 := next_prime_of_noPrimeOpen hp6 (by omega) hg.2.2.2.1
  have g7 : q7 ≤ p7 := next_prime_of_noPrimeOpen hp7 (by omega) hg.2.2.2.2.1
  have g8 : q8 ≤ p8 := next_prime_of_noPrimeOpen hp8 (by omega) hg.2.2.2.2.2
  exact ⟨hge2, g3, g4, g5, g6, g7, g8⟩

private lemma abundancy_contra {n a c0 d0 p1 p2 p3 p4 p5 p6 p7 p8 e1 e2 e3 e4 e5 e6 e7 e8
    q1 q2 q3 q4 q5 q6 q7 q8 : ℕ}
    (hn_ab : n.Abundant)
    (hn_eq : n = 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hsig_eq : sigma 1 n = sigma 1 (9 * 5 ^ a) * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
      sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) *
      sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8))
    (h0 : sigma 1 (9 * 5 ^ a) * d0 ≤ c0 * (9 * 5 ^ a)) (hd0 : 0 < d0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h1 : q1 ≤ p1) (h2 : q2 ≤ p2) (h3 : q3 ≤ p3) (h4 : q4 ≤ p4)
    (h5 : q5 ≤ p5) (h6 : q6 ≤ p6) (h7 : q7 ≤ p7) (h8 : q8 ≤ p8)
    (hq1 : 2 ≤ q1) (hq2 : 2 ≤ q2) (hq3 : 2 ≤ q3) (hq4 : 2 ≤ q4)
    (hq5 : 2 ≤ q5) (hq6 : 2 ≤ q6) (hq7 : 2 ≤ q7) (hq8 : 2 ≤ q8)
    (hnum : c0 * (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8) ≤
      2 * d0 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1))) :
    False := by
  have f1 := le_of_lt (sigma_prime_pow_mul_pred_le_of_le hp1 h1 hq1 (e := e1))
  have f2 := le_of_lt (sigma_prime_pow_mul_pred_le_of_le hp2 h2 hq2 (e := e2))
  have f3 := le_of_lt (sigma_prime_pow_mul_pred_le_of_le hp3 h3 hq3 (e := e3))
  have f4 := le_of_lt (sigma_prime_pow_mul_pred_le_of_le hp4 h4 hq4 (e := e4))
  have f5 := le_of_lt (sigma_prime_pow_mul_pred_le_of_le hp5 h5 hq5 (e := e5))
  have f6 := le_of_lt (sigma_prime_pow_mul_pred_le_of_le hp6 h6 hq6 (e := e6))
  have f7 := le_of_lt (sigma_prime_pow_mul_pred_le_of_le hp7 h7 hq7 (e := e7))
  have f8 := le_of_lt (sigma_prime_pow_mul_pred_le_of_le hp8 h8 hq8 (e := e8))
  set D := d0 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1))
  have hprod : sigma 1 n * D ≤ c0 * (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8) * n := by
    have m1 := Nat.mul_le_mul h0 f1
    have m2 := Nat.mul_le_mul f2 f3
    have m3 := Nat.mul_le_mul f4 f5
    have m4 := Nat.mul_le_mul f6 f7
    have m12 := Nat.mul_le_mul m1 m2
    have m34 := Nat.mul_le_mul m3 m4
    have m14 := Nat.mul_le_mul m12 m34
    have mAll := Nat.mul_le_mul m14 f8
    have hL : sigma 1 n * D =
        sigma 1 (9 * 5 ^ a) * d0 * (sigma 1 (p1 ^ e1) * (q1 - 1)) *
        (sigma 1 (p2 ^ e2) * (q2 - 1) * (sigma 1 (p3 ^ e3) * (q3 - 1))) *
        (sigma 1 (p4 ^ e4) * (q4 - 1) * (sigma 1 (p5 ^ e5) * (q5 - 1)) *
         (sigma 1 (p6 ^ e6) * (q6 - 1) * (sigma 1 (p7 ^ e7) * (q7 - 1)))) *
        (sigma 1 (p8 ^ e8) * (q8 - 1)) := by rw [hsig_eq]; ring
    have hR : c0 * (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8) * n =
        c0 * (9 * 5 ^ a) * (q1 * p1 ^ e1) *
        (q2 * p2 ^ e2 * (q3 * p3 ^ e3)) *
        (q4 * p4 ^ e4 * (q5 * p5 ^ e5) * (q6 * p6 ^ e6 * (q7 * p7 ^ e7))) *
        (q8 * p8 ^ e8) := by rw [hn_eq]; ring
    rw [hL, hR]; exact mAll
  have h2n := two_mul_lt_sigma_of_abundant hn_ab
  have hD_pos : 0 < D := by
    have : 0 < (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) := by
      have : 0 < q1 - 1 := by omega
      have : 0 < q2 - 1 := by omega
      have : 0 < q3 - 1 := by omega
      have : 0 < q4 - 1 := by omega
      have : 0 < q5 - 1 := by omega
      have : 0 < q6 - 1 := by omega
      have : 0 < q7 - 1 := by omega
      have : 0 < q8 - 1 := by omega
      positivity
    exact Nat.mul_pos hd0 this
  have hstrict : 2 * n * D < sigma 1 n * D := Nat.mul_lt_mul_of_pos_right h2n hD_pos
  have hle : c0 * (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8) * n ≤ 2 * n * D := by
    calc c0 * (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8) * n
        ≤ 2 * d0 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1)) * n :=
          Nat.mul_le_mul_right n hnum
      _ = 2 * n * D := by ring
  omega

private lemma three_dvd_sigma_five_odd {a : ℕ} (hodd : Odd a) : 3 ∣ sigma 1 (5 ^ a) := by
  obtain ⟨k, rfl⟩ := hodd
  induction k with
  | zero => rw [show 2 * 0 + 1 = 1 by omega, pow_one, sigma_five]; norm_num
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, sigma_prime_pow_succ (by norm_num : Nat.Prime 5),
        sigma_prime_pow_succ (by norm_num : Nat.Prime 5)]
    obtain ⟨t, ht⟩ := ih
    refine ⟨25 * t + 2, ?_⟩
    rw [ht]; ring

private lemma sigma_five_pows :
    sigma 1 (5 ^ 2) = 31 ∧ sigma 1 (5 ^ 4) = 781 ∧ sigma 1 (5 ^ 6) = 19531 ∧
    sigma 1 (5 ^ 8) = 488281 ∧ sigma 1 (5 ^ 10) = 12207031 ∧ sigma 1 (5 ^ 12) = 305175781 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]; norm_num [Finset.sum_range_succ])

private lemma res9_mod5 : ∀ r < 5, ∃ s ≤ 12, s % 5 = r ∧ SubSum (9 : ℕ).divisors s := by
  have h := res9_mod5_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro r hr
  obtain ⟨s, hsB, hsmod, hbit⟩ := checkAllResAux_sound h.2 r hr
  refine ⟨s, hsB, hsmod, subSum_mono ?_ (subsetMask_sound _ h.1 s hbit)⟩
  intro x hx
  exact Nat.mem_divisors.mpr ⟨divs9_subset x (List.mem_toFinset.mp hx), by norm_num⟩

private lemma res225_mod {p : ℕ}
    (hp : p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ)) :
    ∀ r < p, ∃ s ≤ 120, s % p = r ∧ SubSum (225 : ℕ).divisors s := by
  have h := res225_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hp_ok := List.all_eq_true.mp h.2 p hp
  intro r hr
  obtain ⟨s, hsB, hsmod, hbit⟩ := checkAllResAux_sound hp_ok r hr
  refine ⟨s, hsB, hsmod, subSum_mono ?_ (subsetMask_sound _ h.1 s hbit)⟩
  intro x hx
  exact Nat.mem_divisors.mpr ⟨divs225_subset x (List.mem_toFinset.mp hx), by norm_num⟩

private lemma res45_mod {p : ℕ}
    (hp : p ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ)) :
    ∀ r < p, ∃ s ≤ 75, s % p = r ∧ SubSum (45 : ℕ).divisors s := by
  have h := res45_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hp_ok := List.all_eq_true.mp h.2 p hp
  intro r hr
  obtain ⟨s, hsB, hsmod, hbit⟩ := checkAllResAux_sound hp_ok r hr
  refine ⟨s, hsB, hsmod, subSum_mono ?_ (subsetMask_sound _ h.1 s hbit)⟩
  intro x hx
  exact Nat.mem_divisors.mpr ⟨divs45_subset x (List.mem_toFinset.mp hx), by norm_num⟩

private lemma res45p_p1_mod {p1 p2 : ℕ} (hp2 : 0 < p2)
    (hmem : (p1, p2) ∈ ([(37, 41), (37, 43), (37, 47), (41, 43)] : List (ℕ × ℕ))) :
    ∀ r < p1, ∃ s ≤ 210, s % p1 = r ∧ SubSum (45 * p2).divisors s := by
  have h := List.all_eq_true.mp res45p_for_p1_ok (p1, p2) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro r hr
  obtain ⟨s, hsB, hsmod, hbit⟩ := checkAllResAux_sound h.2 r hr
  exact ⟨s, hsB, hsmod, subSum_mono (divs45p_toFinset_sub hp2) (subsetMask_sound _ h.1 s hbit)⟩

private lemma res45p_p2_mod {p1 p2 K L g : ℕ} {ex : Bool} (hp1 : 0 < p1)
    (hmem : (p1, p2, K, L, g, ex) ∈ a1pTable) :
    ∀ r < p2, ∃ s ≤ 175, s % p2 = r ∧ SubSum (45 * p1).divisors s := by
  have h := List.all_eq_true.mp res45p_for_p2_ok (p1, p2, K, L, g, ex) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro r hr
  obtain ⟨s, hsB, hsmod, hbit⟩ := checkAllResAux_sound h.2 r hr
  exact ⟨s, hsB, hsmod, subSum_mono (divs45p_toFinset_sub hp1) (subsetMask_sound _ h.1 s hbit)⟩

private lemma divisors_subset_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    a.divisors ⊆ b.divisors := fun _ hx =>
  Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans hab, hb⟩


private lemma build_validTail {n E : ℕ} (hn_lt : n < LIMIT)
    (hprop : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ (L : List (ℕ × ℕ)) (m mode : ℕ),
      0 < m →
      n = m * (L.map (fun x => x.1 ^ x.2)).prod →
      sigma 1 n = sigma 1 m * (L.map (fun x => sigma 1 (x.1 ^ x.2))).prod →
      sigma 1 n = 2 * n + E →
      (L.map Prod.fst).Pairwise (· < ·) →
      (∀ x ∈ L, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 ∧ Nat.Coprime m x.1 ∧
        ¬ 3 ∣ sigma 1 (x.1 ^ x.2) ∧ ¬ 5 ∣ sigma 1 (x.1 ^ x.2) ∧
        (x.1 = 17 ∨ x.1 = 19 → E ≠ 22)) →
      ValidTail m (sigma 1 m) E mode L := by
  intro L
  induction L with
  | nil =>
    intro m mode _ hn_eq hsig_eq hE _ _
    simp only [List.map_nil, List.prod_nil, mul_one] at hn_eq hsig_eq
    simp only [ValidTail]
    rw [← hsig_eq, ← hn_eq]; exact hE
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro m mode hm hn_eq hsig_eq hE hpw hall
    simp only [List.map_cons, List.prod_cons] at hn_eq hsig_eq
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, Prod.exists] at hpw
    obtain ⟨hp, hp11, he, hcop_m, hnot3, hnot5, h1719⟩ := hall (p, e) (List.mem_cons_self ..)
    have hcop_pe : Nat.Coprime m (p ^ e) := hcop_m.pow_right e
    have hsig_m' : sigma 1 (m * p ^ e) = sigma 1 m * sigma 1 (p ^ e) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop_pe
    have hm'_pos : 0 < m * p ^ e := Nat.mul_pos hm (pow_pos hp.pos e)
    have hn_eq' : n = (m * p ^ e) * (rest.map (fun x => x.1 ^ x.2)).prod := by
      rw [hn_eq]; ring
    have hsig_eq' : sigma 1 n = sigma 1 (m * p ^ e) * (rest.map (fun x => sigma 1 (x.1 ^ x.2))).prod := by
      rw [hsig_eq, hsig_m']; ring
    have hrest_lt : ∀ q ∈ rest, p < q.1 :=
      fun q hq => hpw.1 q.1 ⟨q.1, q.2, hq, rfl⟩
    have hrest_not_dvd : ∀ q ∈ rest, ¬ q.1 ∣ m := by
      intro q hq
      have hqinfo := hall q (List.mem_cons_of_mem _ hq)
      exact hqinfo.1.coprime_iff_not_dvd.mp hqinfo.2.2.2.1.symm
    have hrest_prod_pos : 0 < (rest.map (fun x => x.1 ^ x.2)).prod := by
      have hpw0 := pow_le_list_prod (p := 1) rest (fun x hx => by
        have hxinfo := hall x (List.mem_cons_of_mem _ hx)
        exact ⟨by omega, hxinfo.2.2.1⟩)
      simp at hpw0; omega
    have hm'_le_n : m * p ^ e ≤ n := by
      rw [hn_eq']; exact Nat.le_mul_of_pos_right _ hrest_prod_pos
    have hm'_lt_lim : m * p ^ e < LIMIT := lt_of_le_of_lt hm'_le_n hn_lt
    have hdef_step : rest ≠ [] → sigma 1 m * sigma 1 (p ^ e) < 2 * (m * p ^ e) := by
      intro hne
      cases rest with
      | nil => exact absurd rfl hne
      | cons q qs =>
        have hqinfo := hall q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hq_gt1 : 1 < q.1 ^ q.2 := lt_of_lt_of_le hqinfo.1.one_lt (Nat.le_self_pow (by omega) q.1)
        have hqs_pos : 1 ≤ (qs.map (fun x => x.1 ^ x.2)).prod := by
          have hpw0 := pow_le_list_prod (p := 1) qs (fun x hx => by
            have hxinfo := hall x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
            exact ⟨by omega, hxinfo.2.2.1⟩)
          simpa using hpw0
        have hprod_gt1 : 1 < ((q :: qs).map (fun x => x.1 ^ x.2)).prod := by
          simp only [List.map_cons, List.prod_cons]; nlinarith
        have hm'_lt_n : m * p ^ e < n := by
          rw [hn_eq']
          calc m * p ^ e = (m * p ^ e) * 1 := (mul_one _).symm
            _ < (m * p ^ e) * ((q :: qs).map (fun x => x.1 ^ x.2)).prod :=
              Nat.mul_lt_mul_of_pos_left hprod_gt1 hm'_pos
        rw [← hsig_m']
        exact sigma_lt_two_mul_of_deficient (deficient_of_dvd_proper hprop ⟨_, hn_eq'⟩ hm'_lt_n)
    have hrec_all : ∀ x ∈ rest, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 ∧ Nat.Coprime (m * p ^ e) x.1 ∧
        ¬ 3 ∣ sigma 1 (x.1 ^ x.2) ∧ ¬ 5 ∣ sigma 1 (x.1 ^ x.2) ∧
        (x.1 = 17 ∨ x.1 = 19 → E ≠ 22) := by
      intro x hx
      have hxinfo := hall x (List.mem_cons_of_mem _ hx)
      have hpx : p < x.1 := hrest_lt x hx
      have hcop_px : Nat.Coprime (p ^ e) x.1 :=
        ((Nat.coprime_primes hp hxinfo.1).mpr (by omega)).pow_left e
      exact ⟨hxinfo.1, hxinfo.2.1, hxinfo.2.2.1, hxinfo.2.2.2.1.mul_left hcop_px,
        hxinfo.2.2.2.2.1, hxinfo.2.2.2.2.2.1, hxinfo.2.2.2.2.2.2⟩
    refine ⟨hp, hp11, he, hcop_m, hrest_lt, hrest_not_dvd, hnot3, hnot5, hm'_lt_lim, hdef_step,
      fun _ h => h1719 h, ?_⟩
    rw [← hsig_m']
    exact ih (m * p ^ e) _ hm'_pos hn_eq' hsig_eq' hE hpw.2 hrec_all

private structure Ctx where
  n : ℕ
  a : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  p6 : ℕ
  p7 : ℕ
  p8 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ
  e7 : ℕ
  e8 : ℕ
  hn_lt : n < 10 ^ 21
  hn0 : n ≠ 0
  hn_pos : 0 < n
  hodd : Odd n
  hn_ab : n.Abundant
  hprop : ∀ d ∈ n.properDivisors, d.Deficient
  h5dvd : 5 ∣ n
  hnot7 : ¬ 7 ∣ n
  ha1 : 1 ≤ a
  hp1_P : p1.Prime
  hp2_P : p2.Prime
  hp3_P : p3.Prime
  hp4_P : p4.Prime
  hp5_P : p5.Prime
  hp6_P : p6.Prime
  hp7_P : p7.Prime
  hp8_P : p8.Prime
  hp1_11 : 11 ≤ p1
  hp1_le61 : p1 ≤ 61
  hp2_13 : 13 ≤ p2
  hp3_17 : 17 ≤ p3
  hp4_19 : 19 ≤ p4
  hp5_23 : 23 ≤ p5
  hp6_29 : 29 ≤ p6
  hp7_31 : 31 ≤ p7
  hp8_37 : 37 ≤ p8
  hlt12 : p1 < p2
  hlt23 : p2 < p3
  hlt34 : p3 < p4
  hlt45 : p4 < p5
  hlt56 : p5 < p6
  hlt67 : p6 < p7
  hlt78 : p7 < p8
  he1 : 1 ≤ e1
  he2 : 1 ≤ e2
  he3 : 1 ≤ e3
  he4 : 1 ≤ e4
  he5 : 1 ≤ e5
  he6 : 1 ≤ e6
  he7 : 1 ≤ e7
  he8 : 1 ≤ e8
  hn_eq : n = 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  hsig_9_5a : sigma 1 (9 * 5 ^ a) = 13 * sigma 1 (5 ^ a)
  hsig_eq : sigma 1 n = sigma 1 (9 * 5 ^ a) * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
    sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) *
    sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8)
  hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2
  hdiv_even : 2 ∣ sigma 1 (n / p8)
  hcop_M2 : ∀ {q : ℕ}, q.Prime → p2 < q → ¬ q ∣ (9 * 5 ^ a * p1 ^ e1 * p2 ^ e2)

private lemma solve_a1_small (C : Ctx) (ha_eq1 : C.a = 1)
    (hE_mod12 : (sigma 1 C.n - 2 * C.n) % 12 = 6)
    (hsig_45_bound : sigma 1 (9 * 5 ^ C.a) * 15 ≤ 26 * (9 * 5 ^ C.a))
    (hp1_small : C.p1 ∈ ([11, 13, 17, 19, 23] : List ℕ)) : C.n.Pseudoperfect := by
  set E := sigma 1 C.n - 2 * C.n
  have h45_eq : 9 * 5 ^ C.a = 45 := by rw [ha_eq1]; norm_num
  have htab : ∃ K L g, (C.p1, K, L, g) ∈ a1sTable ∧ K = 33 * C.p1 + 78 ∧ g = 2 ∧ L ≤ 311 ∧
      2 * C.p2 ≤ K - 2 * L + 1 ∧ C.p1 * L + 75 ≤ (K * C.p2 + sigma 1 (45 * C.p1)) - L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_small
    rcases hp1_small with h11 | h13 | h17 | h19 | h23
    · have hp2_lt : C.p2 < 137 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 139) (q4 := 149) (q5 := 151) (q6 := 157) (q7 := 163) (q8 := 167)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h11.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      rw [h11]; refine ⟨441, 23, 2, by decide, by norm_num, rfl, by omega, by omega, ?_⟩
      have hsig_c : sigma 1 (45 * 11) = 936 := by have := sigma_45p_sub (by decide) (by omega : 11 ≤ 11); omega
      have hp2_lo : 13 ≤ C.p2 := C.hp2_13
      rw [hsig_c]; omega
    · have hp2_lt : C.p2 < 101 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 103) (q4 := 107) (q5 := 109) (q6 := 113) (q7 := 127) (q8 := 131)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h13.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      rw [h13]; refine ⟨507, 36, 2, by decide, by norm_num, rfl, by omega, by omega, ?_⟩
      have hsig_c : sigma 1 (45 * 13) = 1092 := by have := sigma_45p_sub (by decide) (by omega : 11 ≤ 13); omega
      have hp2_lo : 13 ≤ C.p2 := C.hp2_13
      rw [hsig_c]; omega
    · have hp2_lt : C.p2 < 73 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 79) (q4 := 83) (q5 := 89) (q6 := 97) (q7 := 101) (q8 := 103)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h17.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      rw [h17]; refine ⟨639, 193, 2, by decide, by norm_num, rfl, by omega, by omega, ?_⟩
      have hsig_c : sigma 1 (45 * 17) = 1404 := by have := sigma_45p_sub (by decide) (by omega : 11 ≤ 17); omega
      have hp2_lo : 17 < C.p2 := h17 ▸ C.hlt12
      rw [hsig_c]; omega
    · have hp2_lt : C.p2 < 71 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 73) (q4 := 79) (q5 := 83) (q6 := 89) (q7 := 97) (q8 := 101)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h19.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      rw [h19]; refine ⟨705, 57, 2, by decide, by norm_num, rfl, by omega, by omega, ?_⟩
      have hsig_c : sigma 1 (45 * 19) = 1560 := by have := sigma_45p_sub (by decide) (by omega : 11 ≤ 19); omega
      have hp2_lo : 19 < C.p2 := h19 ▸ C.hlt12
      rw [hsig_c]; omega
    · have hp2_lt : C.p2 < 61 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 67) (q4 := 71) (q5 := 73) (q6 := 79) (q7 := 83) (q8 := 89)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h23.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      rw [h23]; refine ⟨837, 311, 2, by decide, by norm_num, rfl, by omega, by omega, ?_⟩
      have hsig_c : sigma 1 (45 * 23) = 1872 := by have := sigma_45p_sub (by decide) (by omega : 11 ≤ 23); omega
      have hp2_lo : 23 < C.p2 := h23 ▸ C.hlt12
      rw [hsig_c]; omega
  obtain ⟨K, L, g, hmem_tab, hKeq, rfl, hL311, h2p2, hov_p1⟩ := htab
  have hchk := List.all_eq_true.mp a1sTable_ok (C.p1, K, L, 2) hmem_tab
  dsimp only at hchk
  obtain ⟨hc1, hgL, h2L, hlow⟩ := checkA1s_sound C.hp1_P C.hp1_11 hKeq hchk
  have hK_45p1 : sigma 1 (45 * C.p1) - 45 * C.p1 = K := by rw [sigma_45p_sub C.hp1_P C.hp1_11, hKeq]
  by_cases hEL : E ≤ L
  · have hsub : (45 * C.p1).properDivisors ⊆ C.n.properDivisors := by
      have h45p1_dvd : 45 * C.p1 ∣ C.n := by
        rw [C.hn_eq, h45_eq]
        have : 45 * C.p1 ∣ 45 * C.p1 ^ C.e1 := Nat.mul_dvd_mul_left 45 (dvd_pow_self C.p1 (by have := C.he1; omega))
        exact this.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_right _ _) _) _) _) _) _) _)
      obtain ⟨k, hk⟩ := h45p1_dvd
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hp; · simp at hk; exact absurd hk C.hn0
        · exact hp
      rw [hk]; exact properDivisors_subset_mul hk0
    exact pseudoperfect_of_subSum_E C.hn_pos C.hn_ab (subSum_mono hsub (hlow E hEL hE_mod12))
  · have hcop_p2 : ¬ C.p2 ∣ 45 * C.p1 := fun h => by
      rcases C.hp2_P.dvd_mul.mp h with h45 | hp1d
      · have h1 : C.p2 ∣ 9 * 5 := by simpa using h45
        rcases C.hp2_P.dvd_mul.mp h1 with h9 | h5
        · have : C.p2 ∣ 3 ^ 2 := by simpa using h9
          have := Nat.le_of_dvd (by norm_num) (C.hp2_P.dvd_of_dvd_pow this); have := C.hp2_13; omega
        · have := Nat.le_of_dvd (by norm_num) h5; have := C.hp2_13; omega
      · have := Nat.le_of_dvd C.hp1_P.pos hp1d; have := C.hlt12; omega
    have hcomp1 : 45 * C.p1 + 2 * L ≤ K * C.p2 + K := by
      have hp1_23 : C.p1 ≤ 23 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_small
        rcases hp1_small with h | h | h | h | h <;> omega
      have hK441 : 441 ≤ K := by have := C.hp1_11; omega
      have hKp2 : 441 * 13 ≤ K * C.p2 := Nat.mul_le_mul hK441 C.hp2_13
      omega
    have hc_p2 : CoversGood (45 * C.p1 * C.p2 ^ C.e2) L 2 :=
      coversGood_mul_prime_pow C.hp2_P (by have := C.hp1_11; positivity) hcop_p2 hc1
        (by rw [hK_45p1]; exact h2L) hgL (by omega) (by rw [hK_45p1]; exact hcomp1)
    set b := 45 * C.p2 ^ C.e2
    have hb0 : 0 < b := Nat.mul_pos (by norm_num) (pow_pos C.hp2_P.pos C.e2)
    have hcop_p1_b : ¬ C.p1 ∣ b := fun h => by
      rcases C.hp1_P.dvd_mul.mp h with h45 | hp2d
      · have h1 : C.p1 ∣ 9 * 5 := by simpa using h45
        rcases C.hp1_P.dvd_mul.mp h1 with h9 | h5
        · have : C.p1 ∣ 3 ^ 2 := by simpa using h9
          have := Nat.le_of_dvd (by norm_num) (C.hp1_P.dvd_of_dvd_pow this); have := C.hp1_11; omega
        · have := Nat.le_of_dvd (by norm_num) h5; have := C.hp1_11; omega
      · rcases C.hp2_P.eq_one_or_self_of_dvd C.p1 (C.hp1_P.dvd_of_dvd_pow hp2d) with h1 | heq
        · have := C.hp1_11; omega
        · have := C.hlt12; omega
    have hbp1_eq : b * C.p1 ^ 1 = 45 * C.p1 * C.p2 ^ C.e2 := by simp [b]; ring
    have hc_b1 : CoversGood (b * C.p1 ^ 1) L 2 := hbp1_eq ▸ hc_p2
    have hK_bp1_ge : K * C.p2 + sigma 1 (45 * C.p1) ≤ sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 := by
      have hsub : (45 * C.p1 * C.p2).properDivisors ⊆ (b * C.p1 ^ 1).properDivisors := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' C.he2
        have heq : b * C.p1 ^ 1 = (45 * C.p1 * C.p2) * C.p2 ^ k := by simp [b, hk, pow_succ]; ring
        rw [heq]; exact properDivisors_subset_mul (pow_pos C.hp2_P.pos k)
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
      have hK_step := K_mul_prime_pow_succ (b := 45 * C.p1) (p := C.p2) (k := 0) C.hp2_P hcop_p2
      simp only [pow_zero, zero_add, pow_one, mul_one] at hK_step
      rw [hK_45p1] at hK_step; omega
    have hres_b : ∀ r < C.p1, ∃ s ≤ 75, s % C.p1 = r ∧ SubSum b.divisors s := by
      have hp1_in7 : C.p1 ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_small ⊢
        rcases hp1_small with h | h | h | h | h <;> simp [h]
      intro r hr
      obtain ⟨s, hsB, hsmod, hsum⟩ := res45_mod hp1_in7 r hr
      exact ⟨s, hsB, hsmod, subSum_mono (divisors_subset_of_dvd (dvd_mul_right 45 _) (Nat.ne_of_gt hb0)) hsum⟩
    have hb_def : b.Deficient := by
      have hbdvd : b ∣ C.n := by
        rw [C.hn_eq, h45_eq]
        exact ⟨C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8, by simp [b]; ring⟩
      have hblt : b < C.n := by
        rw [C.hn_eq, h45_eq]
        have h1 : 1 < C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 := by
          have hq1 : 11 ≤ C.p1 ^ C.e1 := le_trans C.hp1_11 (Nat.le_self_pow (by have := C.he1; omega) C.p1)
          have hq3 : 1 ≤ C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos C.hp3_P.pos _)
              (pow_pos C.hp4_P.pos _)) (pow_pos C.hp5_P.pos _)) (pow_pos C.hp6_P.pos _))
              (pow_pos C.hp7_P.pos _)) (pow_pos C.hp8_P.pos _)
          have := Nat.mul_le_mul hq1 hq3; linarith
        have heq : 45 * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 =
            b * (C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8) := by simp [b]; ring
        rw [heq]; calc b = b * 1 := (mul_one b).symm
          _ < b * _ := Nat.mul_lt_mul_of_pos_left h1 hb0
      exact deficient_of_dvd_proper C.hprop hbdvd hblt
    have hsig_b_lt : sigma 1 b < 2 * b := sigma_lt_two_mul_of_deficient hb_def
    have hcomp_b : sigma 1 b + C.p1 * L ≤ (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 - L) * C.p1 := by
      have hKM : 3 * (b * C.p1 ^ 1) ≤ 4 * (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) :=
        four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt (Nat.mul_pos hb0 (pow_pos C.hp1_P.pos 1))) C.hp1_P C.hp1_11 C.hp1_le61
          (by rw [hbp1_eq]; exact dvd_mul_right (45 * C.p1) _)
      have hb_ge : 585 ≤ b := by
        have h2 : 13 ≤ C.p2 ^ C.e2 := le_trans C.hp2_13 (Nat.le_self_pow (by have := C.he2; omega) C.p2)
        have := Nat.mul_le_mul_left 45 h2; simp only [b]; omega
      have h1 : 3 * (b * C.p1 * C.p1) ≤ 4 * ((sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) * C.p1) := by
        calc 3 * (b * C.p1 * C.p1) = 3 * (b * C.p1 ^ 1) * C.p1 := by ring
          _ ≤ 4 * (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) * C.p1 := Nat.mul_le_mul_right C.p1 hKM
          _ = 4 * ((sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) * C.p1) := by ring
      have h2 : 121 * b ≤ b * C.p1 * C.p1 := by
        calc 121 * b = b * 11 * 11 := by ring
          _ ≤ b * C.p1 * C.p1 := Nat.mul_le_mul (Nat.mul_le_mul_left b C.hp1_11) C.hp1_11
      have hp1_23 : C.p1 ≤ 23 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_small
        rcases hp1_small with h | h | h | h | h <;> omega
      have hp1L : C.p1 * L ≤ 23 * 311 := Nat.mul_le_mul hp1_23 hL311
      have hcomm : L * C.p1 = C.p1 * L := mul_comm L C.p1
      have hL_le_K : L ≤ sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 := by omega
      have hsub_mul : (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 - L) * C.p1 + L * C.p1 =
          (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) * C.p1 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hL_le_K]
      omega
    have hc_M2 := coversGood_mul_base_pow C.hp1_P hb0 hcop_p1_b (k0 := 1) (e := C.e1 - 1)
      hc_b1 hres_b (by omega) hcomp_b
    have hM2_eq : b * C.p1 ^ (1 + (C.e1 - 1)) = 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 := by
      rw [show 1 + (C.e1 - 1) = C.e1 by have := C.he1; omega, h45_eq]; simp [b]; ring
    rw [hM2_eq] at hc_M2
    set M2 := 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2
    have hM2_ge : 6435 ≤ M2 := by
      rw [show M2 = 45 * C.p1 ^ C.e1 * C.p2 ^ C.e2 by simp [M2, h45_eq]]
      have h1 : 11 ≤ C.p1 ^ C.e1 := le_trans C.hp1_11 (Nat.le_self_pow (by have := C.he1; omega) C.p1)
      have h2 : 13 ≤ C.p2 ^ C.e2 := le_trans C.hp2_13 (Nat.le_self_pow (by have := C.he2; omega) C.p2)
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 45 h1) h2; linarith
    have h45p1_M2 : 45 * C.p1 ∣ M2 := by
      rw [show M2 = 45 * C.p1 ^ C.e1 * C.p2 ^ C.e2 by simp [M2, h45_eq]]
      exact (Nat.mul_dvd_mul_left 45 (dvd_pow_self C.p1 (by have := C.he1; omega))).trans (dvd_mul_right _ _)
    exact lift_p3_to_p8 C.hn_lt C.hn_ab C.hprop C.hn_eq h45p1_M2 C.hp1_P C.hp1_11 C.hp1_le61
      C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78
      C.hp3_17 C.hp4_19 C.hp5_23 C.hp6_29 C.hp7_31 C.he3 C.he4 C.he5 C.he6 C.he7 C.he8
      (C.hcop_M2 C.hp3_P C.hlt23) (C.hcop_M2 C.hp4_P (lt_trans C.hlt23 C.hlt34))
      (C.hcop_M2 C.hp5_P (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45))
      (C.hcop_M2 C.hp6_P (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56))
      (C.hcop_M2 C.hp7_P (lt_trans (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56) C.hlt67))
      (C.hcop_M2 C.hp8_P (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56) C.hlt67) C.hlt78))
      hM2_ge (Or.inl le_rfl) hL311 hgL (by omega) hc_M2 C.hdiv_even (by omega)

private lemma solve_a1_large (C : Ctx) (ha_eq1 : C.a = 1)
    (hE_mod12 : (sigma 1 C.n - 2 * C.n) % 12 = 6)
    (hsig_45_bound : sigma 1 (9 * 5 ^ C.a) * 15 ≤ 26 * (9 * 5 ^ C.a))
    (hp1_large : C.p1 ∈ ([29, 31, 37, 41] : List ℕ)) : C.n.Pseudoperfect := by
  set E := sigma 1 C.n - 2 * C.n
  have h45_eq : 9 * 5 ^ C.a = 45 := by rw [ha_eq1]; norm_num
  have hp1_le41 : C.p1 ≤ 41 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_large
    rcases hp1_large with h | h | h | h <;> omega
  have hpair : ∃ K L g ex, (C.p1, C.p2, K, L, g, ex) ∈ a1pTable ∧
      K = 78 * (C.p1 + 1) * (C.p2 + 1) - 45 * C.p1 * C.p2 ∧ g ≤ 8 ∧ L ≤ 311 ∧
      (g ≤ 2 ∨ 68265 ≤ 45 * C.p1 * C.p2) ∧
      (ex = true → C.p1 = 31 ∧ (C.p2 = 43 ∨ C.p2 = 47)) ∧
      C.p1 * L + 210 ≤ K - L ∧ C.p2 * L + 175 ≤ K - L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_large
    rcases hp1_large with h29 | h31 | h37 | h41
    · have hp2_lt : C.p2 < 59 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 61) (q4 := 67) (q5 := 71) (q6 := 73) (q7 := 79) (q8 := 83)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h29.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      have hp2_gt : 29 < C.p2 := h29 ▸ C.hlt12
      have hp2P := C.hp2_P
      rw [h29]
      interval_cases C.p2 <;> (try exact absurd hp2P (by decide))
      · exact ⟨34425, 72, 2, false, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, by simp, by omega, by omega⟩
      · exact ⟨40635, 119, 2, false, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, by simp, by omega, by omega⟩
      · exact ⟨44775, 82, 2, false, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, by simp, by omega, by omega⟩
      · exact ⟨46845, 41, 2, false, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, by simp, by omega, by omega⟩
      · exact ⟨50985, 124, 2, false, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, by simp, by omega, by omega⟩
      · exact ⟨57195, 41, 2, false, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, by simp, by omega, by omega⟩
    · have hp2_lt : C.p2 < 53 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 59) (q4 := 61) (q5 := 67) (q6 := 71) (q7 := 73) (q8 := 79)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h31.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      have hp2_gt : 31 < C.p2 := h31 ▸ C.hlt12
      have hp2P := C.hp2_P
      rw [h31]
      interval_cases C.p2 <;> (try exact absurd hp2P (by decide))
      · exact ⟨43233, 27, 2, false, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, by simp, by omega, by omega⟩
      · exact ⟨47637, 84, 2, false, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, by simp, by omega, by omega⟩
      · exact ⟨49839, 43, 2, true, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, fun _ => ⟨rfl, Or.inl rfl⟩, by omega, by omega⟩
      · exact ⟨54243, 43, 2, true, by decide, by norm_num, by omega, by omega, Or.inl le_rfl, fun _ => ⟨rfl, Or.inr rfl⟩, by omega, by omega⟩
    · have hp2_lt : C.p2 < 53 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 59) (q4 := 61) (q5 := 67) (q6 := 71) (q7 := 73) (q8 := 79)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h37.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      have hp2_gt : 37 < C.p2 := h37 ▸ C.hlt12
      have hp2P := C.hp2_P
      rw [h37]
      interval_cases C.p2 <;> (try exact absurd hp2P (by decide))
      · exact ⟨56223, 146, 4, false, by decide, by norm_num, by omega, by omega, Or.inr (by norm_num), by simp, by omega, by omega⟩
      · exact ⟨58821, 123, 4, false, by decide, by norm_num, by omega, by omega, Or.inr (by norm_num), by simp, by omega, by omega⟩
      · exact ⟨64017, 119, 4, false, by decide, by norm_num, by omega, by omega, Or.inr (by norm_num), by simp, by omega, by omega⟩
    · have hp2_lt : C.p2 < 47 := by
        by_contra hge; push Not at hge
        obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ :=
          tail7_bounds (q3 := 53) (q4 := 59) (q5 := 61) (q6 := 67) (q7 := 71) (q8 := 73)
            C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
            C.hlt23 C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78 hge (by decide)
        exact abundancy_contra C.hn_ab C.hn_eq C.hsig_eq hsig_45_bound (by norm_num)
          C.hp1_P C.hp2_P C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P
          (le_of_eq h41.symm) g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by norm_num)
      have hp2_gt : 41 < C.p2 := h41 ▸ C.hlt12
      have hp2P := C.hp2_P
      rw [h41]
      interval_cases C.p2 <;> (try exact absurd hp2P (by decide))
      · exact ⟨64809, 164, 8, false, by decide, by norm_num, by omega, by omega, Or.inr (by norm_num), by simp, by omega, by omega⟩
  obtain ⟨K, L, g, ex, hmem_tab, hKeq, hg8, hL311, hM2g, hex_imp, hov_p1, hov_p2⟩ := hpair
  have hchk := List.all_eq_true.mp a1pTable_ok (C.p1, C.p2, K, L, g, ex) hmem_tab
  dsimp only at hchk
  obtain ⟨hc_base, hgL, h2L, hlow⟩ := checkA1p_sound C.hp1_P C.hp2_P C.hp1_11 C.hlt12 hKeq hchk
  by_cases hE42 : ex = true ∧ E = 42
  · exfalso
    obtain ⟨hp1_31, hp2_4347⟩ := hex_imp hE42.1
    have hE_eq42 : E = 42 := hE42.2
    have h2n_lt := two_mul_lt_sigma_of_abundant C.hn_ab
    have hsig_eq42 : sigma 1 C.n = 2 * C.n + 42 := by omega
    have hnot9_sig : ¬ 9 ∣ sigma 1 C.n := fun h9s => by
      have h9n : 9 ∣ C.n := by
        rw [C.hn_eq, h45_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : 9 ∣ 45) _) _) _) _) _) _) _) _
      have h9E : 9 ∣ 42 := by obtain ⟨x, hx⟩ := h9s; obtain ⟨y, hy⟩ := h9n; exact ⟨x - 2 * y, by omega⟩
      norm_num at h9E
    have hnot5_sig : ¬ 5 ∣ sigma 1 C.n := fun h5s => by
      have h5E : 5 ∣ 42 := by obtain ⟨x, hx⟩ := h5s; obtain ⟨y, hy⟩ := C.h5dvd; exact ⟨x - 2 * y, by omega⟩
      norm_num at h5E
    set L8 : List (ℕ × ℕ) := [(C.p1, C.e1), (C.p2, C.e2), (C.p3, C.e3), (C.p4, C.e4),
      (C.p5, C.e5), (C.p6, C.e6), (C.p7, C.e7), (C.p8, C.e8)]
    have hn_L8 : C.n = 45 * (L8.map (fun x => x.1 ^ x.2)).prod := by
      rw [C.hn_eq, h45_eq]; simp [L8]; ring
    have hsig_L8 : sigma 1 C.n = sigma 1 45 * (L8.map (fun x => sigma 1 (x.1 ^ x.2))).prod := by
      rw [C.hsig_eq, h45_eq]; simp [L8]; ring
    have hpw_L8 : (L8.map Prod.fst).Pairwise (· < ·) := by
      have := C.hlt12; have := C.hlt23; have := C.hlt34; have := C.hlt45
      have := C.hlt56; have := C.hlt67; have := C.hlt78
      simp only [L8, List.map_cons, List.map_nil, List.pairwise_cons, List.Pairwise.nil,
        List.mem_cons, List.not_mem_nil, or_false, false_implies, forall_const,
        forall_eq_or_imp, forall_eq, and_true]
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    have hcop_45 : ∀ {q : ℕ}, q.Prime → 11 ≤ q → Nat.Coprime 45 q := fun {q} hq hq11 =>
      (hq.coprime_iff_not_dvd.mpr (fun h => by
        have h1 : q ∣ 9 * 5 := by simpa using h
        rcases hq.dvd_mul.mp h1 with h9 | h5
        · have : q ∣ 3 ^ 2 := by simpa using h9
          have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow this); omega
        · have := Nat.le_of_dvd (by norm_num) h5; omega)).symm
    have htail_valid : ValidTail 45 78 42 2 L8 := by
      rw [← sigma_45]
      refine build_validTail C.hn_lt C.hprop L8 45 2 (by norm_num) hn_L8 hsig_L8 hsig_eq42 hpw_L8 ?_
      intro x hx
      have hdvd_sig : sigma 1 (x.1 ^ x.2) ∣ (L8.map (fun y => sigma 1 (y.1 ^ y.2))).prod :=
        List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
      have hnot3 : ¬ 3 ∣ sigma 1 (x.1 ^ x.2) := fun h3 => hnot9_sig (by
        rw [hsig_L8, sigma_45]
        obtain ⟨k, hk⟩ := h3.trans hdvd_sig
        exact ⟨26 * k, by rw [hk]; ring⟩)
      have hnot5 : ¬ 5 ∣ sigma 1 (x.1 ^ x.2) := fun h5 => hnot5_sig (by
        rw [hsig_L8]; exact dvd_mul_of_dvd_right (h5.trans hdvd_sig) _)
      simp only [L8, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨C.hp1_P, C.hp1_11, C.he1, hcop_45 C.hp1_P C.hp1_11, hnot3, hnot5, by omega⟩
      · exact ⟨C.hp2_P, by have := C.hp2_13; omega, C.he2, hcop_45 C.hp2_P (by have := C.hp2_13; omega), hnot3, hnot5, by omega⟩
      · exact ⟨C.hp3_P, by have := C.hp3_17; omega, C.he3, hcop_45 C.hp3_P (by have := C.hp3_17; omega), hnot3, hnot5, by omega⟩
      · exact ⟨C.hp4_P, by have := C.hp4_19; omega, C.he4, hcop_45 C.hp4_P (by have := C.hp4_19; omega), hnot3, hnot5, by omega⟩
      · exact ⟨C.hp5_P, by have := C.hp5_23; omega, C.he5, hcop_45 C.hp5_P (by have := C.hp5_23; omega), hnot3, hnot5, by omega⟩
      · exact ⟨C.hp6_P, by have := C.hp6_29; omega, C.he6, hcop_45 C.hp6_P (by have := C.hp6_29; omega), hnot3, hnot5, by omega⟩
      · exact ⟨C.hp7_P, by have := C.hp7_31; omega, C.he7, hcop_45 C.hp7_P (by have := C.hp7_31; omega), hnot3, hnot5, by omega⟩
      · exact ⟨C.hp8_P, by have := C.hp8_37; omega, C.he8, hcop_45 C.hp8_P (by have := C.hp8_37; omega), hnot3, hnot5, by omega⟩
    simp only [L8, hp1_31] at htail_valid
    have hhead43 : HeadLe [(C.p2, C.e2), (C.p3, C.e3), (C.p4, C.e4), (C.p5, C.e5), (C.p6, C.e6), (C.p7, C.e7), (C.p8, C.e8)] primeList43 := by
      have hh := primeList43_head
      cases h : primeList43 with
      | nil => rw [h] at hh; simp at hh
      | cons x xs =>
        rw [h] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh; simp only [HeadLe]; omega
    have hfuel42 : ∀ e', 1 + 20 ≤ e' → LIMIT ≤ 45 * 31 ^ e' * 43 ^ 7 := fun e' he' => by
      have h1 : 31 ^ 21 ≤ 31 ^ e' := Nat.pow_le_pow_right (by norm_num) he'
      have h2 : LIMIT ≤ 45 * 31 ^ 21 * 43 ^ 7 := by norm_num [LIMIT]
      have h3 : 45 * 31 ^ 21 * 43 ^ 7 ≤ 45 * 31 ^ e' * 43 ^ 7 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 45 h1)
      exact le_trans h2 h3
    have hdfs : checkPows (checkDFS 7) 45 78 31 primeList43 7 2 43 (31 ^ 1) (sigma 1 (31 ^ 1)) 20 = true := by
      rw [show (31 : ℕ) ^ 1 = 31 by norm_num, show sigma 1 31 = 32 by decide]; exact dfs_42_ok
    exact checkPows_sound (by norm_num) (by omega) (by norm_num) ⟨22, rfl⟩ (by norm_num) (by omega)
      (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega)
      (fun m' s' mode' Lr hm' ho' hn7' hd' hs' hmo' hl' hv' hh' hrc =>
        checkDFS_sound 7 m' s' mode' 42 primeList43 Lr (by omega) hm' ho' hn7' hd' hs' hmo'
          primeList43_sorted primeList43_comp primeList43_bounds hl' hv' hh' hrc)
      hfuel42 hdfs C.e1 [(C.p2, C.e2), (C.p3, C.e3), (C.p4, C.e4), (C.p5, C.e5), (C.p6, C.e6), (C.p7, C.e7), (C.p8, C.e8)]
      C.he1 rfl (by omega) hhead43 htail_valid
  · by_cases hEL : E ≤ L
    · have hsub : (45 * C.p1 * C.p2).properDivisors ⊆ C.n.properDivisors := by
        have hdvd : 45 * C.p1 * C.p2 ∣ C.n := by
          rw [C.hn_eq, h45_eq]
          have h1 : 45 * C.p1 ∣ 45 * C.p1 ^ C.e1 := Nat.mul_dvd_mul_left 45 (dvd_pow_self C.p1 (by have := C.he1; omega))
          have h2 : 45 * C.p1 * C.p2 ∣ 45 * C.p1 ^ C.e1 * C.p2 ^ C.e2 :=
            Nat.mul_dvd_mul h1 (dvd_pow_self C.p2 (by have := C.he2; omega))
          exact h2.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _)
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hp; · simp at hk; exact absurd hk C.hn0
          · exact hp
        rw [hk]; exact properDivisors_subset_mul hk0
      exact pseudoperfect_of_subSum_E C.hn_pos C.hn_ab
        (subSum_mono hsub (hlow E hEL hE_mod12 (fun hex he42 => hE42 ⟨hex, he42⟩)))
    · set b1 := 45 * C.p2
      have hb1_0 : 0 < b1 := by have := C.hp2_13; positivity
      have hcop_p1_b1 : ¬ C.p1 ∣ b1 := fun h => by
        rcases C.hp1_P.dvd_mul.mp h with h45 | hp2d
        · have h1 : C.p1 ∣ 9 * 5 := by simpa using h45
          rcases C.hp1_P.dvd_mul.mp h1 with h9 | h5
          · have : C.p1 ∣ 3 ^ 2 := by simpa using h9
            have := Nat.le_of_dvd (by norm_num) (C.hp1_P.dvd_of_dvd_pow this); have := C.hp1_11; omega
          · have := Nat.le_of_dvd (by norm_num) h5; have := C.hp1_11; omega
        · rcases C.hp2_P.eq_one_or_self_of_dvd C.p1 hp2d with h1 | heq
          · have := C.hp1_11; omega
          · have := C.hlt12; omega
      have hres_b1 : ∀ r < C.p1, ∃ s ≤ 210, s % C.p1 = r ∧ SubSum b1.divisors s := by
        by_cases hp1_31 : C.p1 = 29 ∨ C.p1 = 31
        · intro r hr
          have hmem7 : C.p1 ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
            rcases hp1_31 with h | h <;> simp [h]
          obtain ⟨s, hsB, hsmod, hsum⟩ := res45_mod hmem7 r hr
          exact ⟨s, by omega, hsmod, subSum_mono (divisors_subset_of_dvd (dvd_mul_right 45 C.p2) (Nat.ne_of_gt hb1_0)) hsum⟩
        · have hmem37 : (C.p1, C.p2) ∈ ([(37, 41), (37, 43), (37, 47), (41, 43)] : List (ℕ × ℕ)) := by
            simp only [a1pTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_tab
            rcases hmem_tab with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
              ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
              ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
              ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> (try omega) <;> simp [h1, h2]
          exact res45p_p1_mod C.hp2_P.pos hmem37
      have hK_45pp : sigma 1 (b1 * C.p1 ^ 1) - b1 * C.p1 ^ 1 = K := by
        rw [show b1 * C.p1 ^ 1 = 45 * C.p1 * C.p2 by simp [b1]; ring,
            sigma_45pp_sub C.hp1_P C.hp2_P C.hp1_11 C.hlt12, hKeq]
      have hsig_b1 : sigma 1 b1 = 78 * (C.p2 + 1) := by
        have hcop45p2 : Nat.Coprime 45 C.p2 := (C.hp2_P.coprime_iff_not_dvd.mpr (fun h => by
          have h1 : C.p2 ∣ 9 * 5 := by simpa using h
          rcases C.hp2_P.dvd_mul.mp h1 with h9 | h5
          · have : C.p2 ∣ 3 ^ 2 := by simpa using h9
            have := Nat.le_of_dvd (by norm_num) (C.hp2_P.dvd_of_dvd_pow this); have := C.hp2_13; omega
          · have := Nat.le_of_dvd (by norm_num) h5; have := C.hp2_13; omega)).symm
        rw [show b1 = 45 * C.p2 from rfl, isMultiplicative_sigma.map_mul_of_coprime hcop45p2,
            sigma_45, sigma_one_prime C.hp2_P]
      have htab_nums : 34000 ≤ K ∧ C.p2 ≤ 53 ∧ 29 ≤ C.p1 ∧ 31 ≤ C.p2 := by
        simp only [a1pTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_tab
        rcases hmem_tab with ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ |
          ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ |
          ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ |
          ⟨h1, h2, hK, _⟩ | ⟨h1, h2, hK, _⟩ <;> omega
      have hcomp_b1 : sigma 1 b1 + C.p1 * L ≤ (sigma 1 (b1 * C.p1 ^ 1) - b1 * C.p1 ^ 1 - L) * C.p1 := by
        rw [hsig_b1, hK_45pp]
        have h1 : 33000 * 29 ≤ (K - L) * C.p1 := Nat.mul_le_mul (by omega) htab_nums.2.2.1
        have h2 : C.p1 * L ≤ 41 * 311 := Nat.mul_le_mul hp1_le41 hL311
        omega
      have hc_p1 : CoversGood (45 * C.p1 ^ C.e1 * C.p2) L g := by
        have hc := coversGood_mul_base_pow C.hp1_P hb1_0 hcop_p1_b1 (k0 := 1) (e := C.e1 - 1)
          (by simpa [b1, mul_comm, mul_left_comm, mul_assoc] using hc_base) hres_b1
          (by rw [hK_45pp]; exact hov_p1) hcomp_b1
        rwa [show b1 * C.p1 ^ (1 + (C.e1 - 1)) = 45 * C.p1 ^ C.e1 * C.p2 by
          rw [show 1 + (C.e1 - 1) = C.e1 by have := C.he1; omega]; simp [b1]; ring] at hc
      set b2 := 45 * C.p1 ^ C.e1
      have hb2_0 : 0 < b2 := Nat.mul_pos (by norm_num) (pow_pos C.hp1_P.pos C.e1)
      have hcop_p2_b2 : ¬ C.p2 ∣ b2 := fun h => by
        rcases C.hp2_P.dvd_mul.mp h with h45 | hp1d
        · have h1 : C.p2 ∣ 9 * 5 := by simpa using h45
          rcases C.hp2_P.dvd_mul.mp h1 with h9 | h5
          · have : C.p2 ∣ 3 ^ 2 := by simpa using h9
            have := Nat.le_of_dvd (by norm_num) (C.hp2_P.dvd_of_dvd_pow this); have := C.hp2_13; omega
          · have := Nat.le_of_dvd (by norm_num) h5; have := C.hp2_13; omega
        · have := Nat.le_of_dvd C.hp1_P.pos (C.hp2_P.dvd_of_dvd_pow hp1d); have := C.hlt12; omega
      have hres_b2 : ∀ r < C.p2, ∃ s ≤ 175, s % C.p2 = r ∧ SubSum b2.divisors s := by
        intro r hr
        obtain ⟨s, hsB, hsmod, hsum⟩ := res45p_p2_mod C.hp1_P.pos hmem_tab r hr
        have hdvd_b2 : 45 * C.p1 ∣ b2 := Nat.mul_dvd_mul_left 45 (dvd_pow_self C.p1 (by have := C.he1; omega))
        exact ⟨s, hsB, hsmod, subSum_mono (divisors_subset_of_dvd hdvd_b2 (Nat.ne_of_gt hb2_0)) hsum⟩
      have hK_b2p2_ge : K ≤ sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1 := by
        have hsub : (45 * C.p1 * C.p2).properDivisors ⊆ (b2 * C.p2 ^ 1).properDivisors := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' C.he1
          have heq : b2 * C.p2 ^ 1 = (45 * C.p1 * C.p2) * C.p1 ^ k := by simp [b2, hk, pow_succ]; ring
          rw [heq]; exact properDivisors_subset_mul (pow_pos C.hp1_P.pos k)
        have hle := Finset.sum_le_sum_of_subset (f := id) hsub
        rw [sum_properDivisors_eq, sum_properDivisors_eq, sigma_45pp_sub C.hp1_P C.hp2_P C.hp1_11 C.hlt12, ← hKeq] at hle
        exact hle
      have hb2_def : b2.Deficient := by
        have hbdvd : b2 ∣ C.n := by
          rw [C.hn_eq, h45_eq]
          exact ⟨C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8, by simp [b2]; ring⟩
        have hblt : b2 < C.n := by
          rw [C.hn_eq, h45_eq]
          have h1 : 1 < C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 := by
            have hq2 : 13 ≤ C.p2 ^ C.e2 := le_trans C.hp2_13 (Nat.le_self_pow (by have := C.he2; omega) C.p2)
            have hq3 : 1 ≤ C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos C.hp3_P.pos _)
                (pow_pos C.hp4_P.pos _)) (pow_pos C.hp5_P.pos _)) (pow_pos C.hp6_P.pos _))
                (pow_pos C.hp7_P.pos _)) (pow_pos C.hp8_P.pos _)
            have := Nat.mul_le_mul hq2 hq3; linarith
          have heq : 45 * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 =
              b2 * (C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8) := by simp [b2]; ring
          rw [heq]; calc b2 = b2 * 1 := (mul_one b2).symm
            _ < b2 * _ := Nat.mul_lt_mul_of_pos_left h1 hb2_0
        exact deficient_of_dvd_proper C.hprop hbdvd hblt
      have hsig_b2_lt : sigma 1 b2 < 2 * b2 := sigma_lt_two_mul_of_deficient hb2_def
      have hcomp_b2 : sigma 1 b2 + C.p2 * L ≤ (sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1 - L) * C.p2 := by
        have hKM : 3 * (b2 * C.p2 ^ 1) ≤ 4 * (sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1) :=
          four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt (Nat.mul_pos hb2_0 (pow_pos C.hp2_P.pos 1))) C.hp1_P C.hp1_11 C.hp1_le61
            ((Nat.mul_dvd_mul_left 45 (dvd_pow_self C.p1 (by have := C.he1; omega))).trans (dvd_mul_right b2 _))
        have hb2_ge : 1305 ≤ b2 := by
          have h1 : 29 ≤ C.p1 ^ C.e1 := le_trans htab_nums.2.2.1 (Nat.le_self_pow (by have := C.he1; omega) C.p1)
          have := Nat.mul_le_mul_left 45 h1; simp only [b2]; omega
        have h1 : 3 * (b2 * C.p2 * C.p2) ≤ 4 * ((sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1) * C.p2) := by
          calc 3 * (b2 * C.p2 * C.p2) = 3 * (b2 * C.p2 ^ 1) * C.p2 := by ring
            _ ≤ 4 * (sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1) * C.p2 := Nat.mul_le_mul_right C.p2 hKM
            _ = 4 * ((sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1) * C.p2) := by ring
        have h2 : 961 * b2 ≤ b2 * C.p2 * C.p2 := by
          calc 961 * b2 = b2 * 31 * 31 := by ring
            _ ≤ b2 * C.p2 * C.p2 := Nat.mul_le_mul (Nat.mul_le_mul_left b2 htab_nums.2.2.2) htab_nums.2.2.2
        have hL_le_K : L ≤ sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1 := by omega
        have hsub_mul : (sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1 - L) * C.p2 + L * C.p2 =
            (sigma 1 (b2 * C.p2 ^ 1) - b2 * C.p2 ^ 1) * C.p2 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hL_le_K]
        have hp2L : C.p2 * L ≤ 53 * 311 := Nat.mul_le_mul htab_nums.2.1 hL311
        have hcomm : L * C.p2 = C.p2 * L := mul_comm L C.p2
        omega
      have hc_M2 := coversGood_mul_base_pow C.hp2_P hb2_0 hcop_p2_b2 (k0 := 1) (e := C.e2 - 1)
        (by simpa [b2] using hc_p1) hres_b2 (by omega) hcomp_b2
      have hM2_eq : b2 * C.p2 ^ (1 + (C.e2 - 1)) = 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 := by
        rw [show 1 + (C.e2 - 1) = C.e2 by have := C.he2; omega, h45_eq]
      rw [hM2_eq] at hc_M2
      set M2 := 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2
      have h45pp_le_M2 : 45 * C.p1 * C.p2 ≤ M2 := by
        rw [show M2 = 45 * C.p1 ^ C.e1 * C.p2 ^ C.e2 by simp [M2, h45_eq]]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.le_self_pow (by have := C.he1; omega) C.p1))
          (Nat.le_self_pow (by have := C.he2; omega) C.p2)
      have hM2_ge : 6435 ≤ M2 := by
        have : 45 * 11 * 13 ≤ 45 * C.p1 * C.p2 := Nat.mul_le_mul (Nat.mul_le_mul_left 45 C.hp1_11) C.hp2_13
        omega
      have hM2_g' : g ≤ 2 ∨ 68265 ≤ M2 := hM2g.imp id (fun h => le_trans h h45pp_le_M2)
      have h45p1_M2 : 45 * C.p1 ∣ M2 := by
        rw [show M2 = 45 * C.p1 ^ C.e1 * C.p2 ^ C.e2 by simp [M2, h45_eq]]
        exact (Nat.mul_dvd_mul_left 45 (dvd_pow_self C.p1 (by have := C.he1; omega))).trans (dvd_mul_right _ _)
      exact lift_p3_to_p8 C.hn_lt C.hn_ab C.hprop C.hn_eq h45p1_M2 C.hp1_P C.hp1_11 C.hp1_le61
        C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78
        C.hp3_17 C.hp4_19 C.hp5_23 C.hp6_29 C.hp7_31 C.he3 C.he4 C.he5 C.he6 C.he7 C.he8
        (C.hcop_M2 C.hp3_P C.hlt23) (C.hcop_M2 C.hp4_P (lt_trans C.hlt23 C.hlt34))
        (C.hcop_M2 C.hp5_P (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45))
        (C.hcop_M2 C.hp6_P (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56))
        (C.hcop_M2 C.hp7_P (lt_trans (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56) C.hlt67))
        (C.hcop_M2 C.hp8_P (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56) C.hlt67) C.hlt78))
        hM2_ge hM2_g' hL311 hgL hg8 hc_M2 C.hdiv_even (by omega)

private lemma solve_a_ge2_branch2B (C : Ctx) (ha2 : 2 ≤ C.a)
    (hE222 : sigma 1 C.n - 2 * C.n = 2 ∨ sigma 1 C.n - 2 * C.n = 22) : C.n.Pseudoperfect := by
  set E := sigma 1 C.n - 2 * C.n
  have h225_dvd : 225 ∣ C.n := by
    rw [C.hn_eq]
    have : 9 * 5 ^ 2 ∣ 9 * 5 ^ C.a := Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 5 ha2)
    exact this.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _) _)
  have hn_gt22 : 22 < C.n := by have := Nat.le_of_dvd C.hn_pos h225_dvd; omega
  have h3dvd : 3 ∣ C.n := (by norm_num : 3 ∣ 225).trans h225_dvd
  by_cases h17_22 : E = 22 ∧ 17 ∣ C.n
  · refine pseudoperfect_of_subSum_E C.hn_pos C.hn_ab ⟨{5, 17}, ?_, by change ({5, 17} : Finset ℕ).sum id = E; rw [h17_22.1]; decide⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨C.h5dvd, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨h17_22.2, by omega⟩
  · by_cases h19_22 : E = 22 ∧ 19 ∣ C.n
    · refine pseudoperfect_of_subSum_E C.hn_pos C.hn_ab ⟨{3, 19}, ?_, by change ({3, 19} : Finset ℕ).sum id = E; rw [h19_22.1]; decide⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨h3dvd, by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨h19_22.2, by omega⟩
    · exfalso
      have h2n_lt := two_mul_lt_sigma_of_abundant C.hn_ab
      have hsig_E : sigma 1 C.n = 2 * C.n + E := by omega
      have hnot3_sig : ¬ 3 ∣ sigma 1 C.n := fun h3s => by
        have h3E : 3 ∣ E := by obtain ⟨x, hx⟩ := h3s; obtain ⟨y, hy⟩ := h3dvd; exact ⟨x - 2 * y, by omega⟩
        rcases hE222 with h2 | h2 <;> (rw [h2] at h3E; norm_num at h3E)
      have hnot5_sig : ¬ 5 ∣ sigma 1 C.n := fun h5s => by
        have h5E : 5 ∣ E := by obtain ⟨x, hx⟩ := h5s; obtain ⟨y, hy⟩ := C.h5dvd; exact ⟨x - 2 * y, by omega⟩
        rcases hE222 with h2 | h2 <;> (rw [h2] at h5E; norm_num at h5E)
      have hnot3_5a : ¬ 3 ∣ sigma 1 (5 ^ C.a) := fun h3 => hnot3_sig (by
        rw [C.hsig_eq, C.hsig_9_5a]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 13) _) _) _) _) _) _) _) _)
      have ha_even : Even C.a := by
        rw [← Nat.not_odd_iff_even]; intro ho; exact hnot3_5a (three_dvd_sigma_five_odd ho)
      have ha_lt14 : C.a < 14 := by
        by_contra hge; push Not at hge
        have h5_14 : 5 ^ 14 ≤ 5 ^ C.a := Nat.pow_le_pow_right (by norm_num) hge
        have hbig : 9 * 5 ^ 14 * (11 * 13 * 17 * 19 * 23 * 29 * 31 * 37) ≤ C.n := by
          rw [C.hn_eq]
          have q1 : 11 ≤ C.p1 ^ C.e1 := le_trans C.hp1_11 (Nat.le_self_pow (by have := C.he1; omega) C.p1)
          have q2 : 13 ≤ C.p2 ^ C.e2 := le_trans C.hp2_13 (Nat.le_self_pow (by have := C.he2; omega) C.p2)
          have q3 : 17 ≤ C.p3 ^ C.e3 := le_trans C.hp3_17 (Nat.le_self_pow (by have := C.he3; omega) C.p3)
          have q4 : 19 ≤ C.p4 ^ C.e4 := le_trans C.hp4_19 (Nat.le_self_pow (by have := C.he4; omega) C.p4)
          have q5 : 23 ≤ C.p5 ^ C.e5 := le_trans C.hp5_23 (Nat.le_self_pow (by have := C.he5; omega) C.p5)
          have q6 : 29 ≤ C.p6 ^ C.e6 := le_trans C.hp6_29 (Nat.le_self_pow (by have := C.he6; omega) C.p6)
          have q7 : 31 ≤ C.p7 ^ C.e7 := le_trans C.hp7_31 (Nat.le_self_pow (by have := C.he7; omega) C.p7)
          have q8 : 37 ≤ C.p8 ^ C.e8 := le_trans C.hp8_37 (Nat.le_self_pow (by have := C.he8; omega) C.p8)
          have mAll := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5_14)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q1 q2) (Nat.mul_le_mul q3 q4))
              (Nat.mul_le_mul (Nat.mul_le_mul q5 q6) (Nat.mul_le_mul q7 q8)))
          have hL : 9 * 5 ^ 14 * (11 * 13 * 17 * 19 * 23 * 29 * 31 * 37) =
              9 * 5 ^ 14 * (11 * 13 * (17 * 19) * (23 * 29 * (31 * 37))) := by ring
          have hR : 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 =
              9 * 5 ^ C.a * (C.p1 ^ C.e1 * C.p2 ^ C.e2 * (C.p3 ^ C.e3 * C.p4 ^ C.e4) * (C.p5 ^ C.e5 * C.p6 ^ C.e6 * (C.p7 ^ C.e7 * C.p8 ^ C.e8))) := by ring
          rw [hL, hR]; exact mAll
        have hgt : 10 ^ 21 < 9 * 5 ^ 14 * (11 * 13 * 17 * 19 * 23 * 29 * 31 * 37) := by norm_num
        have := C.hn_lt; clear * - this hbig hgt; omega
      set m0 := 9 * 5 ^ C.a
      set s0 := 13 * sigma 1 (5 ^ C.a)
      have hm0_0 : 0 < m0 := by positivity
      have hm0_odd : Odd m0 := Odd.mul (⟨4, rfl⟩ : Odd 9) (Odd.pow (⟨2, rfl⟩ : Odd 5))
      have hm0_not7 : ¬ 7 ∣ m0 := fun h7 => by
        rcases (by norm_num : Nat.Prime 7).dvd_mul.mp h7 with h9 | h5a
        · norm_num at h9
        · have := (by norm_num : Nat.Prime 7).dvd_of_dvd_pow h5a; norm_num at this
      have hs0_def : s0 < 2 * m0 := by
        have hm0_dvd : m0 ∣ C.n := by
          rw [C.hn_eq]
          exact ⟨C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8, by simp [m0]; ring⟩
        have hm0_lt : m0 < C.n := by
          rw [C.hn_eq]
          have h1 : 1 < C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 := by
            have hq1 : 11 ≤ C.p1 ^ C.e1 := le_trans C.hp1_11 (Nat.le_self_pow (by have := C.he1; omega) C.p1)
            have hq2 : 1 ≤ C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos C.hp2_P.pos _)
                (pow_pos C.hp3_P.pos _)) (pow_pos C.hp4_P.pos _)) (pow_pos C.hp5_P.pos _))
                (pow_pos C.hp6_P.pos _)) (pow_pos C.hp7_P.pos _)) (pow_pos C.hp8_P.pos _)
            have := Nat.mul_le_mul hq1 hq2; linarith
          have heq : 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 =
              m0 * (C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8) := by simp [m0]; ring
          rw [heq]; calc m0 = m0 * 1 := (mul_one m0).symm
            _ < m0 * _ := Nat.mul_lt_mul_of_pos_left h1 hm0_0
        simp only [s0]; rw [← C.hsig_9_5a]
        exact sigma_lt_two_mul_of_deficient (deficient_of_dvd_proper C.hprop hm0_dvd hm0_lt)
      have hs0_42 : 42 < s0 := by
        have : 31 ≤ sigma 1 (5 ^ C.a) := by
          have hsub : (5 ^ 2).divisors ⊆ (5 ^ C.a).divisors :=
            divisors_subset_of_dvd (Nat.pow_dvd_pow 5 ha2) (by positivity)
          have hle : sigma 1 (5 ^ 2) ≤ sigma 1 (5 ^ C.a) := by
            simp only [sigma_apply, pow_one]; exact Finset.sum_le_sum_of_subset hsub
          rw [sigma_five_pows.1] at hle; exact hle
        omega
      set L8 : List (ℕ × ℕ) := [(C.p1, C.e1), (C.p2, C.e2), (C.p3, C.e3), (C.p4, C.e4),
        (C.p5, C.e5), (C.p6, C.e6), (C.p7, C.e7), (C.p8, C.e8)]
      have hn_L8 : C.n = m0 * (L8.map (fun x => x.1 ^ x.2)).prod := by rw [C.hn_eq]; simp [L8, m0]; ring
      have hsig_L8 : sigma 1 C.n = sigma 1 m0 * (L8.map (fun x => sigma 1 (x.1 ^ x.2))).prod := by
        rw [C.hsig_eq]; simp [L8, m0]; ring
      have hpw_L8 : (L8.map Prod.fst).Pairwise (· < ·) := by
        have := C.hlt12; have := C.hlt23; have := C.hlt34; have := C.hlt45
        have := C.hlt56; have := C.hlt67; have := C.hlt78
        simp only [L8, List.map_cons, List.map_nil, List.pairwise_cons, List.Pairwise.nil,
          List.mem_cons, List.not_mem_nil, or_false, false_implies, forall_const,
          forall_eq_or_imp, forall_eq, and_true]
        refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
      have hcop_m0 : ∀ {q : ℕ}, q.Prime → 11 ≤ q → Nat.Coprime m0 q := fun {q} hq hq11 =>
        (hq.coprime_iff_not_dvd.mpr (fun h => by
          rcases hq.dvd_mul.mp h with h9 | h5a
          · have : q ∣ 3 ^ 2 := by simpa using h9
            have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow this); omega
          · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h5a); omega)).symm
      have htail_valid : ValidTail m0 s0 E 1 L8 := by
        simp only [s0]; rw [← C.hsig_9_5a]
        refine build_validTail C.hn_lt C.hprop L8 m0 1 hm0_0 hn_L8 hsig_L8 hsig_E hpw_L8 ?_
        intro x hx
        have hdvd_n : x.1 ^ x.2 ∣ C.n := by
          rw [hn_L8]; exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)) _
        have hdvd_sig : sigma 1 (x.1 ^ x.2) ∣ sigma 1 C.n := by
          rw [hsig_L8]; exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)) _
        have hnot3 : ¬ 3 ∣ sigma 1 (x.1 ^ x.2) := fun h3 => hnot3_sig (h3.trans hdvd_sig)
        have hnot5 : ¬ 5 ∣ sigma 1 (x.1 ^ x.2) := fun h5 => hnot5_sig (h5.trans hdvd_sig)
        have h1719 : 1 ≤ x.2 → x.1 = 17 ∨ x.1 = 19 → E ≠ 22 := fun hx2 h17 hE22 => by
          have hxdvd : x.1 ∣ C.n := (dvd_pow_self x.1 (by omega)).trans hdvd_n
          rcases h17 with h17 | h19
          · exact h17_22 ⟨hE22, h17 ▸ hxdvd⟩
          · exact h19_22 ⟨hE22, h19 ▸ hxdvd⟩
        simp only [L8, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨C.hp1_P, C.hp1_11, C.he1, hcop_m0 C.hp1_P C.hp1_11, hnot3, hnot5, h1719 C.he1⟩
        · exact ⟨C.hp2_P, by have := C.hp2_13; omega, C.he2, hcop_m0 C.hp2_P (by have := C.hp2_13; omega), hnot3, hnot5, h1719 C.he2⟩
        · exact ⟨C.hp3_P, by have := C.hp3_17; omega, C.he3, hcop_m0 C.hp3_P (by have := C.hp3_17; omega), hnot3, hnot5, h1719 C.he3⟩
        · exact ⟨C.hp4_P, by have := C.hp4_19; omega, C.he4, hcop_m0 C.hp4_P (by have := C.hp4_19; omega), hnot3, hnot5, h1719 C.he4⟩
        · exact ⟨C.hp5_P, by have := C.hp5_23; omega, C.he5, hcop_m0 C.hp5_P (by have := C.hp5_23; omega), hnot3, hnot5, h1719 C.he5⟩
        · exact ⟨C.hp6_P, by have := C.hp6_29; omega, C.he6, hcop_m0 C.hp6_P (by have := C.hp6_29; omega), hnot3, hnot5, h1719 C.he6⟩
        · exact ⟨C.hp7_P, by have := C.hp7_31; omega, C.he7, hcop_m0 C.hp7_P (by have := C.hp7_31; omega), hnot3, hnot5, h1719 C.he7⟩
        · exact ⟨C.hp8_P, by have := C.hp8_37; omega, C.he8, hcop_m0 C.hp8_P (by have := C.hp8_37; omega), hnot3, hnot5, h1719 C.he8⟩
      have hhead11 : HeadLe L8 primeList := by
        have hh := primeList_head
        cases h : primeList with
        | nil => rw [h] at hh; simp at hh
        | cons x xs =>
          rw [h] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh; simp only [L8, HeadLe]; exact C.hp1_11
      have hcall : checkDFS 8 m0 s0 primeList 1 = true := by
        obtain ⟨k, hk⟩ := ha_even
        have ha_cases : C.a = 2 ∨ C.a = 4 ∨ C.a = 6 ∨ C.a = 8 ∨ C.a = 10 ∨ C.a = 12 := by omega
        rcases ha_cases with ha' | ha' | ha' | ha' | ha' | ha'
        · simp only [m0, s0, ha', sigma_five_pows.1]; exact dfs_a2_ok
        · simp only [m0, s0, ha', sigma_five_pows.2.1]; exact dfs_a4_ok
        · simp only [m0, s0, ha', sigma_five_pows.2.2.1]; exact dfs_a6_ok
        · simp only [m0, s0, ha', sigma_five_pows.2.2.2.1]; exact dfs_a8_ok
        · simp only [m0, s0, ha', sigma_five_pows.2.2.2.2.1]; exact dfs_a10_ok
        · simp only [m0, s0, ha', sigma_five_pows.2.2.2.2.2]; exact dfs_a12_ok
      exact checkDFS_sound 8 m0 s0 1 E primeList L8 (by omega) hm0_0 hm0_odd hm0_not7 hs0_def hs0_42
        (Or.inr (Or.inl ⟨rfl, hE222⟩)) primeList_sorted primeList_comp primeList_bounds rfl
        htail_valid hhead11 hcall

private lemma solve_a_ge2_cover (C : Ctx) (ha2 : 2 ≤ C.a)
    (hE2 : sigma 1 C.n - 2 * C.n ≠ 2) (hE22 : sigma 1 C.n - 2 * C.n ≠ 22) : C.n.Pseudoperfect := by
  set E := sigma 1 C.n - 2 * C.n
  have htab : ∃ K L, (C.p1, K, L, 2) ∈ a2Table ∧ K = 178 * C.p1 + 403 ∧ L ≤ 196 ∧
      5 * L + 12 ≤ K - L ∧ 13 * (C.p1 + 1) + 5 * L ≤ (K - L) * 5 ∧
      2 * 327 ≤ K - 2 * L + 1 ∧ C.p1 * L + 120 ≤ (K * 13 + 403 * (C.p1 + 1)) - L := by
    have hp1P := C.hp1_P; have := C.hp1_11; have := C.hp1_le61
    interval_cases C.p1 <;> (try exact absurd hp1P (by decide))
    · exact ⟨2361, 23, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2717, 12, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨3429, 12, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨3785, 12, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨4497, 23, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨5565, 37, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨5921, 68, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨6989, 37, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨7701, 37, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨8057, 37, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨8769, 37, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨9837, 196, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨10905, 57, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨11261, 57, by decide, by norm_num, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨K, L, hmem_tab, hKeq, hL196, hov5, hcomp5, h2_327, hov_p1⟩ := htab
  have hchk := List.all_eq_true.mp a2Table_ok (C.p1, K, L, 2) hmem_tab
  dsimp only at hchk
  obtain ⟨hc1, hgL, h2L, hlow⟩ := checkA2_sound C.hp1_P C.hp1_11 hKeq hchk
  have hK_225p1 : sigma 1 (225 * C.p1) - 225 * C.p1 = K := by rw [sigma_225p_sub C.hp1_P C.hp1_11, hKeq]
  by_cases hEL : E ≤ L
  · have hsub : (225 * C.p1).properDivisors ⊆ C.n.properDivisors := by
      have hdvd : 225 * C.p1 ∣ C.n := by
        rw [C.hn_eq]
        have h1 : 9 * 5 ^ 2 ∣ 9 * 5 ^ C.a := Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 5 ha2)
        have h2 : 225 * C.p1 ∣ 9 * 5 ^ C.a * C.p1 ^ C.e1 :=
          Nat.mul_dvd_mul h1 (dvd_pow_self C.p1 (by have := C.he1; omega))
        exact h2.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_right _ _) _) _) _) _) _) _)
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hp; · simp at hk; exact absurd hk C.hn0
        · exact hp
      rw [hk]; exact properDivisors_subset_mul hk0
    exact pseudoperfect_of_subSum_E C.hn_pos C.hn_ab (subSum_mono hsub (hlow E hEL C.hE_mod4 hE2 hE22))
  · set b5 := 9 * C.p1
    have hb5_0 : 0 < b5 := by have := C.hp1_11; positivity
    have hcop_5_b5 : ¬ 5 ∣ b5 := fun h => by
      rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h with h9 | hp1d
      · norm_num at h9
      · rcases C.hp1_P.eq_one_or_self_of_dvd 5 hp1d with h1 | h5
        · norm_num at h1
        · have := C.hp1_11; omega
    have hres_b5 : ∀ r < 5, ∃ s ≤ 12, s % 5 = r ∧ SubSum b5.divisors s := by
      intro r hr
      obtain ⟨s, hsB, hsmod, hsum⟩ := res9_mod5 r hr
      exact ⟨s, hsB, hsmod, subSum_mono (divisors_subset_of_dvd (dvd_mul_right 9 C.p1) (Nat.ne_of_gt hb5_0)) hsum⟩
    have hb5_25 : b5 * 5 ^ 2 = 225 * C.p1 := by simp [b5]; ring
    have hsig_b5 : sigma 1 b5 = 13 * (C.p1 + 1) := by
      have hcop9p1 : Nat.Coprime 9 C.p1 := (C.hp1_P.coprime_iff_not_dvd.mpr (fun h => by
        have : C.p1 ∣ 3 ^ 2 := by simpa using h
        have := Nat.le_of_dvd (by norm_num) (C.hp1_P.dvd_of_dvd_pow this); have := C.hp1_11; omega)).symm
      rw [show b5 = 9 * C.p1 from rfl, isMultiplicative_sigma.map_mul_of_coprime hcop9p1,
          sigma_nine, sigma_one_prime C.hp1_P]
    have hc_5a : CoversGood (9 * 5 ^ C.a * C.p1) L 2 := by
      have hc := coversGood_mul_base_pow (by norm_num : Nat.Prime 5) hb5_0 hcop_5_b5
        (k0 := 2) (e := C.a - 2) (hb5_25 ▸ hc1) hres_b5
        (by rw [hb5_25, hK_225p1]; exact hov5)
        (by rw [hsig_b5, hb5_25, hK_225p1]; exact hcomp5)
      rwa [show b5 * 5 ^ (2 + (C.a - 2)) = 9 * 5 ^ C.a * C.p1 by
        rw [show 2 + (C.a - 2) = C.a by omega]; simp [b5]; ring] at hc
    have hp2_le327 : C.p2 ≤ 327 := by
      by_contra hgt; push Not at hgt
      have h7 : 225 * 11 * 328 ^ 7 ≤ C.n := by
        have h52 : 25 ≤ 5 ^ C.a := by have := Nat.pow_le_pow_right (by norm_num : 0 < 5) ha2; norm_num at this; exact this
        have q1 : 11 ≤ C.p1 ^ C.e1 := le_trans C.hp1_11 (Nat.le_self_pow (by have := C.he1; omega) C.p1)
        have q2 : 328 ≤ C.p2 ^ C.e2 := le_trans hgt (Nat.le_self_pow (by have := C.he2; omega) C.p2)
        have q3 : 328 ≤ C.p3 ^ C.e3 := le_trans (by have := C.hlt23; omega) (Nat.le_self_pow (by have := C.he3; omega) C.p3)
        have q4 : 328 ≤ C.p4 ^ C.e4 := le_trans (by have := C.hlt23; have := C.hlt34; omega) (Nat.le_self_pow (by have := C.he4; omega) C.p4)
        have q5 : 328 ≤ C.p5 ^ C.e5 := le_trans (by have := C.hlt23; have := C.hlt34; have := C.hlt45; omega) (Nat.le_self_pow (by have := C.he5; omega) C.p5)
        have q6 : 328 ≤ C.p6 ^ C.e6 := le_trans (by have := C.hlt23; have := C.hlt34; have := C.hlt45; have := C.hlt56; omega) (Nat.le_self_pow (by have := C.he6; omega) C.p6)
        have q7 : 328 ≤ C.p7 ^ C.e7 := le_trans (by have := C.hlt23; have := C.hlt34; have := C.hlt45; have := C.hlt56; have := C.hlt67; omega) (Nat.le_self_pow (by have := C.he7; omega) C.p7)
        have q8 : 328 ≤ C.p8 ^ C.e8 := le_trans (by have := C.hlt23; have := C.hlt34; have := C.hlt45; have := C.hlt56; have := C.hlt67; have := C.hlt78; omega) (Nat.le_self_pow (by have := C.he8; omega) C.p8)
        rw [C.hn_eq]
        have mAll := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h52) q1)
            (Nat.mul_le_mul (Nat.mul_le_mul q2 q3) (Nat.mul_le_mul q4 q5))) (Nat.mul_le_mul (Nat.mul_le_mul q6 q7) q8)
        have hL : 225 * 11 * 328 ^ 7 = 9 * 25 * 11 * (328 * 328 * (328 * 328)) * (328 * 328 * 328) := by ring
        have hR : 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 =
            9 * 5 ^ C.a * C.p1 ^ C.e1 * (C.p2 ^ C.e2 * C.p3 ^ C.e3 * (C.p4 ^ C.e4 * C.p5 ^ C.e5)) * (C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8) := by ring
        rw [hL, hR]; exact mAll
      have hbig : 10 ^ 21 < 225 * 11 * 328 ^ 7 := by norm_num
      have := C.hn_lt; clear * - this h7 hbig; omega
    have hcop_p2_5a : ¬ C.p2 ∣ 9 * 5 ^ C.a * C.p1 := fun h => by
      rcases C.hp2_P.dvd_mul.mp h with h95 | hp1d
      · rcases C.hp2_P.dvd_mul.mp h95 with h9 | h5a
        · have : C.p2 ∣ 3 ^ 2 := by simpa using h9
          have := Nat.le_of_dvd (by norm_num) (C.hp2_P.dvd_of_dvd_pow this); have := C.hp2_13; omega
        · have := Nat.le_of_dvd (by norm_num) (C.hp2_P.dvd_of_dvd_pow h5a); have := C.hp2_13; omega
      · have := Nat.le_of_dvd C.hp1_P.pos hp1d; have := C.hlt12; omega
    have hK_5a_ge : K ≤ sigma 1 (9 * 5 ^ C.a * C.p1) - 9 * 5 ^ C.a * C.p1 := by
      have hsub : (225 * C.p1).properDivisors ⊆ (9 * 5 ^ C.a * C.p1).properDivisors := by
        have heq : 9 * 5 ^ C.a * C.p1 = (225 * C.p1) * 5 ^ (C.a - 2) := by
          rw [show (225 : ℕ) = 9 * 5 ^ 2 by norm_num]
          have : 5 ^ 2 * 5 ^ (C.a - 2) = 5 ^ C.a := by rw [← pow_add, show 2 + (C.a - 2) = C.a by omega]
          calc 9 * 5 ^ C.a * C.p1 = 9 * (5 ^ 2 * 5 ^ (C.a - 2)) * C.p1 := by rw [this]
            _ = 9 * 5 ^ 2 * C.p1 * 5 ^ (C.a - 2) := by ring
        rw [heq]; exact properDivisors_subset_mul (pow_pos (by norm_num) _)
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [sum_properDivisors_eq, sum_properDivisors_eq, hK_225p1] at hle; exact hle
    have hK_5a_34 : 3 * (9 * 5 ^ C.a * C.p1) ≤ 4 * (sigma 1 (9 * 5 ^ C.a * C.p1) - 9 * 5 ^ C.a * C.p1) :=
      four_mul_K_ge_three_mul_of_45_p1 (by have := C.hp1_11; positivity) C.hp1_P C.hp1_11 C.hp1_le61
        (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left 9 (dvd_pow_self 5 (by omega))) C.p1)
    have hc_p2 : CoversGood (9 * 5 ^ C.a * C.p1 * C.p2 ^ C.e2) L 2 :=
      coversGood_mul_prime_pow C.hp2_P (by have := C.hp1_11; positivity) hcop_p2_5a hc_5a
        (by omega) hgL (by omega) (by
          have : (sigma 1 (9 * 5 ^ C.a * C.p1) - 9 * 5 ^ C.a * C.p1) * 13 ≤
              (sigma 1 (9 * 5 ^ C.a * C.p1) - 9 * 5 ^ C.a * C.p1) * C.p2 := Nat.mul_le_mul_left _ C.hp2_13
          omega)
    set b := 9 * 5 ^ C.a * C.p2 ^ C.e2
    have hb0 : 0 < b := Nat.mul_pos (by positivity) (pow_pos C.hp2_P.pos C.e2)
    have hcop_p1_b : ¬ C.p1 ∣ b := fun h => by
      rcases C.hp1_P.dvd_mul.mp h with h95 | hp2d
      · rcases C.hp1_P.dvd_mul.mp h95 with h9 | h5a
        · have : C.p1 ∣ 3 ^ 2 := by simpa using h9
          have := Nat.le_of_dvd (by norm_num) (C.hp1_P.dvd_of_dvd_pow this); have := C.hp1_11; omega
        · have := Nat.le_of_dvd (by norm_num) (C.hp1_P.dvd_of_dvd_pow h5a); have := C.hp1_11; omega
      · rcases C.hp2_P.eq_one_or_self_of_dvd C.p1 (C.hp1_P.dvd_of_dvd_pow hp2d) with h1 | heq
        · have := C.hp1_11; omega
        · have := C.hlt12; omega
    have h225_dvd_b : 225 ∣ b :=
      (Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 5 ha2)).trans (dvd_mul_right _ _)
    have hp1_in14 : C.p1 ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] : List ℕ) := by
      have hp1P := C.hp1_P; have := C.hp1_11; have := C.hp1_le61
      interval_cases C.p1 <;> (try exact absurd hp1P (by decide)) <;> decide
    have hres_b : ∀ r < C.p1, ∃ s ≤ 120, s % C.p1 = r ∧ SubSum b.divisors s := by
      intro r hr
      obtain ⟨s, hsB, hsmod, hsum⟩ := res225_mod hp1_in14 r hr
      exact ⟨s, hsB, hsmod, subSum_mono (divisors_subset_of_dvd h225_dvd_b (Nat.ne_of_gt hb0)) hsum⟩
    have hbp1_eq : b * C.p1 ^ 1 = 9 * 5 ^ C.a * C.p1 * C.p2 ^ C.e2 := by simp [b]; ring
    have hK_bp1_ge : K * 13 + 403 * (C.p1 + 1) ≤ sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 := by
      have hsub : (225 * C.p1 * C.p2).properDivisors ⊆ (b * C.p1 ^ 1).properDivisors := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' C.he2
        have heq : b * C.p1 ^ 1 = (225 * C.p1 * C.p2) * (5 ^ (C.a - 2) * C.p2 ^ k) := by
          have h5a : 5 ^ 2 * 5 ^ (C.a - 2) = 5 ^ C.a := by rw [← pow_add, show 2 + (C.a - 2) = C.a by omega]
          have hp2e : C.p2 * C.p2 ^ k = C.p2 ^ C.e2 := by rw [hk, pow_succ]; ring
          calc b * C.p1 ^ 1 = 9 * (5 ^ 2 * 5 ^ (C.a - 2)) * (C.p2 * C.p2 ^ k) * C.p1 := by rw [h5a, hp2e]; simp [b]
            _ = 225 * C.p1 * C.p2 * (5 ^ (C.a - 2) * C.p2 ^ k) := by ring
        rw [heq]; exact properDivisors_subset_mul (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos C.hp2_P.pos k))
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
      have hcop_225p1_p2 : ¬ C.p2 ∣ 225 * C.p1 := fun h => hcop_p2_5a (h.trans (
        Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 5 ha2)) C.p1))
      have hK_step := K_mul_prime_pow_succ (b := 225 * C.p1) (p := C.p2) (k := 0) C.hp2_P hcop_225p1_p2
      simp only [pow_zero, zero_add, pow_one, mul_one] at hK_step
      have hsig_225p1 : sigma 1 (225 * C.p1) = 403 * (C.p1 + 1) := by
        have := sigma_225p_sub C.hp1_P C.hp1_11; omega
      rw [hK_225p1, hsig_225p1] at hK_step
      calc K * 13 + 403 * (C.p1 + 1) ≤ K * C.p2 + 403 * (C.p1 + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left K C.hp2_13) _
        _ = sigma 1 (225 * C.p1 * C.p2) - 225 * C.p1 * C.p2 := hK_step.symm
        _ ≤ sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 := hle
    have hb_def : b.Deficient := by
      have hbdvd : b ∣ C.n := by
        rw [C.hn_eq]
        exact ⟨C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8, by simp [b]; ring⟩
      have hblt : b < C.n := by
        rw [C.hn_eq]
        have h1 : 1 < C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 := by
          have hq1 : 11 ≤ C.p1 ^ C.e1 := le_trans C.hp1_11 (Nat.le_self_pow (by have := C.he1; omega) C.p1)
          have hq3 : 1 ≤ C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos C.hp3_P.pos _)
              (pow_pos C.hp4_P.pos _)) (pow_pos C.hp5_P.pos _)) (pow_pos C.hp6_P.pos _))
              (pow_pos C.hp7_P.pos _)) (pow_pos C.hp8_P.pos _)
          have := Nat.mul_le_mul hq1 hq3; linarith
        have heq : 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8 =
            b * (C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 * C.p8 ^ C.e8) := by simp [b]; ring
        rw [heq]; calc b = b * 1 := (mul_one b).symm
          _ < b * _ := Nat.mul_lt_mul_of_pos_left h1 hb0
      exact deficient_of_dvd_proper C.hprop hbdvd hblt
    have hsig_b_lt : sigma 1 b < 2 * b := sigma_lt_two_mul_of_deficient hb_def
    have hcomp_b : sigma 1 b + C.p1 * L ≤ (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 - L) * C.p1 := by
      have hKM : 3 * (b * C.p1 ^ 1) ≤ 4 * (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) :=
        four_mul_K_ge_three_mul_of_45_p1 (Nat.ne_of_gt (Nat.mul_pos hb0 (pow_pos C.hp1_P.pos 1))) C.hp1_P C.hp1_11 C.hp1_le61
          (by rw [hbp1_eq]; exact (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left 9 (dvd_pow_self 5 (by omega))) C.p1).trans (dvd_mul_right _ _))
      have hb_ge : 2925 ≤ b := by
        have h52 : 25 ≤ 5 ^ C.a := by have := Nat.pow_le_pow_right (by norm_num : 0 < 5) ha2; norm_num at this; exact this
        have h2 : 13 ≤ C.p2 ^ C.e2 := le_trans C.hp2_13 (Nat.le_self_pow (by have := C.he2; omega) C.p2)
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 9 h52) h2; simp only [b]; omega
      have h1 : 3 * (b * C.p1 * C.p1) ≤ 4 * ((sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) * C.p1) := by
        calc 3 * (b * C.p1 * C.p1) = 3 * (b * C.p1 ^ 1) * C.p1 := by ring
          _ ≤ 4 * (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) * C.p1 := Nat.mul_le_mul_right C.p1 hKM
          _ = 4 * ((sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) * C.p1) := by ring
      have h2 : 121 * b ≤ b * C.p1 * C.p1 := by
        calc 121 * b = b * 11 * 11 := by ring
          _ ≤ b * C.p1 * C.p1 := Nat.mul_le_mul (Nat.mul_le_mul_left b C.hp1_11) C.hp1_11
      have hL_le_K : L ≤ sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 := by omega
      have hsub_mul : (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1 - L) * C.p1 + L * C.p1 =
          (sigma 1 (b * C.p1 ^ 1) - b * C.p1 ^ 1) * C.p1 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hL_le_K]
      have hp1L : C.p1 * L ≤ 61 * 196 := Nat.mul_le_mul C.hp1_le61 hL196
      have hcomm : L * C.p1 = C.p1 * L := mul_comm L C.p1
      omega
    have hc_M2 := coversGood_mul_base_pow C.hp1_P hb0 hcop_p1_b (k0 := 1) (e := C.e1 - 1)
      (hbp1_eq ▸ hc_p2) hres_b (by omega) hcomp_b
    have hM2_eq : b * C.p1 ^ (1 + (C.e1 - 1)) = 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 := by
      rw [show 1 + (C.e1 - 1) = C.e1 by have := C.he1; omega]; simp [b]; ring
    rw [hM2_eq] at hc_M2
    set M2 := 9 * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2
    have hM2_ge : 6435 ≤ M2 := by
      have h52 : 25 ≤ 5 ^ C.a := by have := Nat.pow_le_pow_right (by norm_num : 0 < 5) ha2; norm_num at this; exact this
      have h1 : 11 ≤ C.p1 ^ C.e1 := le_trans C.hp1_11 (Nat.le_self_pow (by have := C.he1; omega) C.p1)
      have h2 : 13 ≤ C.p2 ^ C.e2 := le_trans C.hp2_13 (Nat.le_self_pow (by have := C.he2; omega) C.p2)
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h52) h1) h2
      exact le_trans (by norm_num : 6435 ≤ 9 * 25 * 11 * 13) hprod
    have h45p1_M2 : 45 * C.p1 ∣ M2 :=
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9 (dvd_pow_self 5 (by omega)))
        (dvd_pow_self C.p1 (by have := C.he1; omega))).trans (dvd_mul_right _ _)
    exact lift_p3_to_p8 C.hn_lt C.hn_ab C.hprop C.hn_eq h45p1_M2 C.hp1_P C.hp1_11 C.hp1_le61
      C.hp3_P C.hp4_P C.hp5_P C.hp6_P C.hp7_P C.hp8_P C.hlt34 C.hlt45 C.hlt56 C.hlt67 C.hlt78
      C.hp3_17 C.hp4_19 C.hp5_23 C.hp6_29 C.hp7_31 C.he3 C.he4 C.he5 C.he6 C.he7 C.he8
      (C.hcop_M2 C.hp3_P C.hlt23) (C.hcop_M2 C.hp4_P (lt_trans C.hlt23 C.hlt34))
      (C.hcop_M2 C.hp5_P (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45))
      (C.hcop_M2 C.hp6_P (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56))
      (C.hcop_M2 C.hp7_P (lt_trans (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56) C.hlt67))
      (C.hcop_M2 C.hp8_P (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans C.hlt23 C.hlt34) C.hlt45) C.hlt56) C.hlt67) C.hlt78))
      hM2_ge (Or.inl le_rfl) (by omega) hgL (by omega) hc_M2 C.hdiv_even (by omega)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.H1 := by
  intro n hn_lt hodd hn_ab hprop hcard hv3 h5dvd hnot7
  have hn0 : n ≠ 0 := by intro h0; subst h0; simp [Nat.Abundant] at hn_ab
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have h3_mem : 3 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by norm_num, (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mpr (by omega), hn0⟩
  have h5_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5dvd, hn0⟩
  set a := n.factorization 5
  have ha1 : 1 ≤ a := (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mp h5dvd
  set S := (n.primeFactors.erase 3).erase 5 with hS_def
  have h5_mem_e3 : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h5_mem⟩
  have hS_card : S.card = 8 := by
    rw [hS_def, Finset.card_erase_of_mem h5_mem_e3, Finset.card_erase_of_mem h3_mem, hcard]
  have hSL_len : (S.sort (· ≤ ·)).length = 8 := by rw [Finset.length_sort, hS_card]
  have hSL_nd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  have hSL_sorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hSL_lt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨hSL_sorted, hSL_nd⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)
  rcases hSL_eq : S.sort (· ≤ ·) with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [hSL_eq, List.length_nil, List.length_cons] at hSL_len <;> try omega
  rw [hSL_eq] at hSL_lt
  have hS_mem_iff : ∀ q, q ∈ S ↔ q ∈ ([p1, p2, p3, p4, p5, p6, p7, p8] : List ℕ) := by
    intro q; rw [← hSL_eq, Finset.mem_sort]
  have hS_pr : ∀ q ∈ ([p1, p2, p3, p4, p5, p6, p7, p8] : List ℕ), q.Prime ∧ 11 ≤ q := by
    intro q hq
    have hqS : q ∈ S := (hS_mem_iff q).mpr hq
    have hq_ne5 : q ≠ 5 := (Finset.mem_erase.mp hqS).1
    have hq_e3 : q ∈ n.primeFactors.erase 3 := (Finset.mem_erase.mp hqS).2
    have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq_e3).1
    have hq_pf : q ∈ n.primeFactors := (Finset.mem_erase.mp hq_e3).2
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_pf
    have hq_ne7 : q ≠ 7 := fun h7 => hnot7 (h7 ▸ hq_dvd)
    have hq_ne2 : q ≠ 2 := fun h2 => by
      subst h2; obtain ⟨k, hk⟩ := hodd; obtain ⟨m, hm⟩ := hq_dvd; omega
    have hq11 : 11 ≤ q := by
      have := hqP.two_le; by_contra hlt; push Not at hlt
      interval_cases q <;> (try exact absurd hqP (by decide)) <;> try omega
    exact ⟨hqP, hq11⟩
  obtain ⟨hp1_P, hp1_11⟩ := hS_pr p1 (by simp)
  obtain ⟨hp2_P, _⟩ := hS_pr p2 (by simp)
  obtain ⟨hp3_P, _⟩ := hS_pr p3 (by simp)
  obtain ⟨hp4_P, _⟩ := hS_pr p4 (by simp)
  obtain ⟨hp5_P, _⟩ := hS_pr p5 (by simp)
  obtain ⟨hp6_P, _⟩ := hS_pr p6 (by simp)
  obtain ⟨hp7_P, _⟩ := hS_pr p7 (by simp)
  obtain ⟨hp8_P, _⟩ := hS_pr p8 (by simp)
  have hlt12 : p1 < p2 := (List.pairwise_cons.mp hSL_lt).1 p2 (by simp)
  have hlt23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hSL_lt).2).1 p3 (by simp)
  have hlt34 : p3 < p4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSL_lt).2).2).1 p4 (by simp)
  have hlt45 : p4 < p5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSL_lt).2).2).2).1 p5 (by simp)
  have hlt56 : p5 < p6 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSL_lt).2).2).2).2).1 p6 (by simp)
  have hlt67 : p6 < p7 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSL_lt).2).2).2).2).2).1 p7 (by simp)
  have hlt78 : p7 < p8 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSL_lt).2).2).2).2).2).2).1 p8 (by simp)
  have hge_all : 13 ≤ p2 ∧ 17 ≤ p3 ∧ 19 ≤ p4 ∧ 23 ≤ p5 ∧ 29 ≤ p6 ∧ 31 ≤ p7 ∧ 37 ≤ p8 := by
    have g2 : 13 ≤ p2 := next_prime_of_noPrimeOpen (a := 11) (b := 13) hp2_P (by omega) (by decide)
    exact tail7_bounds hp3_P hp4_P hp5_P hp6_P hp7_P hp8_P hlt23 hlt34 hlt45 hlt56 hlt67 hlt78 g2 (by decide)
  obtain ⟨hp2_13, hp3_17, hp4_19, hp5_23, hp6_29, hp7_31, hp8_37⟩ := hge_all
  set e1 := n.factorization p1
  set e2 := n.factorization p2
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  set e6 := n.factorization p6
  set e7 := n.factorization p7
  set e8 := n.factorization p8
  have he_pos : ∀ q ∈ S, 1 ≤ n.factorization q := fun q hq => by
    have hqpf := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
    exact (Nat.prime_of_mem_primeFactors hqpf).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqpf)
  have he1 : 1 ≤ e1 := he_pos p1 ((hS_mem_iff p1).mpr (by simp))
  have he2 : 1 ≤ e2 := he_pos p2 ((hS_mem_iff p2).mpr (by simp))
  have he3 : 1 ≤ e3 := he_pos p3 ((hS_mem_iff p3).mpr (by simp))
  have he4 : 1 ≤ e4 := he_pos p4 ((hS_mem_iff p4).mpr (by simp))
  have he5 : 1 ≤ e5 := he_pos p5 ((hS_mem_iff p5).mpr (by simp))
  have he6 : 1 ≤ e6 := he_pos p6 ((hS_mem_iff p6).mpr (by simp))
  have he7 : 1 ≤ e7 := he_pos p7 ((hS_mem_iff p7).mpr (by simp))
  have he8 : 1 ≤ e8 := he_pos p8 ((hS_mem_iff p8).mpr (by simp))
  have hn_eq : n = 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    simp only [Finsupp.prod, Nat.support_factorization] at hprod
    rw [← Finset.mul_prod_erase n.primeFactors _ h3_mem,
        ← Finset.mul_prod_erase (n.primeFactors.erase 3) _ h5_mem_e3, hv3] at hprod
    rw [← hS_def, finset_prod_eq_list_prod, hSL_eq] at hprod
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    calc n = 3 ^ 2 * (5 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * p8 ^ e8)))))))) := hprod.symm
      _ = 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by ring
  have hsig_9_5a : sigma 1 (9 * 5 ^ a) = 13 * sigma 1 (5 ^ a) := by
    have hcop : Nat.Coprime 9 (5 ^ a) := (by norm_num : Nat.Coprime 9 5).pow_right a
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_nine]
  have hsig_eq : sigma 1 n = sigma 1 (9 * 5 ^ a) * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
      sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) *
      sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) := by
    have hs := sigma_eq_prod_primeFactors hn0
    rw [← Finset.mul_prod_erase n.primeFactors _ h3_mem,
        ← Finset.mul_prod_erase (n.primeFactors.erase 3) _ h5_mem_e3, hv3] at hs
    rw [← hS_def, finset_prod_eq_list_prod, hSL_eq] at hs
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hs
    rw [show (3 ^ 2 : ℕ) = 9 by norm_num, sigma_nine] at hs
    rw [hsig_9_5a]
    calc sigma 1 n = 13 * (sigma 1 (5 ^ a) * (sigma 1 (p1 ^ e1) * (sigma 1 (p2 ^ e2) *
          (sigma 1 (p3 ^ e3) * (sigma 1 (p4 ^ e4) * (sigma 1 (p5 ^ e5) *
          (sigma 1 (p6 ^ e6) * (sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8))))))))) := hs
      _ = 13 * sigma 1 (5 ^ a) * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) * sigma 1 (p3 ^ e3) *
          sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) * sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) *
          sigma 1 (p8 ^ e8) := by ring
  have h4dvd : 4 ∣ sigma 1 n := four_dvd_sigma_of_hyps hn_lt hn0 hodd hcard hv3 hnot7
  have h2n_lt : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hn_ab
  have hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2 := by
    obtain ⟨k, hk⟩ := h4dvd; obtain ⟨m, hm⟩ := hodd; omega
  have hp8_mem_e3 : p8 ∈ n.primeFactors.erase 3 :=
    (Finset.mem_erase.mp ((hS_mem_iff p8).mpr (by simp))).2
  have hdiv_even : 2 ∣ sigma 1 (n / p8) :=
    two_dvd_sigma_div_pmax hn_lt hn0 hodd hcard hv3 hnot7 hp8_mem_e3
  have hsig_9_5a_bound : sigma 1 (9 * 5 ^ a) * 36 ≤ 65 * (9 * 5 ^ a) := by
    rw [hsig_9_5a]
    have h5lt := le_of_lt (sigma_prime_pow_mul_pred_lt (by norm_num : Nat.Prime 5) a)
    have h1 : 13 * (sigma 1 (5 ^ a) * 4) ≤ 13 * (5 * 5 ^ a) := Nat.mul_le_mul_left 13 h5lt
    have h2 : 9 * (13 * (sigma 1 (5 ^ a) * 4)) ≤ 9 * (13 * (5 * 5 ^ a)) := Nat.mul_le_mul_left 9 h1
    linarith
  have hp1_le61 : p1 ≤ 61 := by
    by_contra hgt; push Not at hgt
    have g1 : 67 ≤ p1 := next_prime_of_noPrimeOpen (a := 61) (b := 67) hp1_P (by omega) (by decide)
    have g2 : 71 ≤ p2 := next_prime_of_noPrimeOpen (a := 67) (b := 71) hp2_P (by omega) (by decide)
    obtain ⟨_, g3, g4, g5, g6, g7, g8⟩ :=
      tail7_bounds (q3 := 73) (q4 := 79) (q5 := 83) (q6 := 89) (q7 := 97) (q8 := 101)
        hp3_P hp4_P hp5_P hp6_P hp7_P hp8_P hlt23 hlt34 hlt45 hlt56 hlt67 hlt78 g2 (by decide)
    exact abundancy_contra hn_ab hn_eq hsig_eq hsig_9_5a_bound (by norm_num)
      hp1_P hp2_P hp3_P hp4_P hp5_P hp6_P hp7_P hp8_P
      g1 g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by norm_num)
  have hcop_M2 : ∀ {q : ℕ}, q.Prime → p2 < q → ¬ q ∣ (9 * 5 ^ a * p1 ^ e1 * p2 ^ e2) := by
    intro q hq hq_gt hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · rcases hq.dvd_mul.mp h1 with h1a | h1b
      · rcases hq.dvd_mul.mp h1a with h9 | h5a
        · have : q ∣ 3 ^ 2 := by simpa using h9
          have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow this); omega
        · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h5a); omega
      · have := Nat.le_of_dvd hp1_P.pos (hq.dvd_of_dvd_pow h1b); omega
    · have := Nat.le_of_dvd hp2_P.pos (hq.dvd_of_dvd_pow h2); omega
  let C : Ctx := ⟨n, a, p1, p2, p3, p4, p5, p6, p7, p8, e1, e2, e3, e4, e5, e6, e7, e8,
    hn_lt, hn0, hn_pos, hodd, hn_ab, hprop, h5dvd, hnot7, ha1,
    hp1_P, hp2_P, hp3_P, hp4_P, hp5_P, hp6_P, hp7_P, hp8_P,
    hp1_11, hp1_le61, hp2_13, hp3_17, hp4_19, hp5_23, hp6_29, hp7_31, hp8_37,
    hlt12, hlt23, hlt34, hlt45, hlt56, hlt67, hlt78,
    he1, he2, he3, he4, he5, he6, he7, he8,
    hn_eq, hsig_9_5a, hsig_eq, hE_mod4, hdiv_even, @hcop_M2⟩
  by_cases ha_eq1 : a = 1
  · have h45_eq : 9 * 5 ^ a = 45 := by rw [ha_eq1]; norm_num
    have hE_mod12 : (sigma 1 n - 2 * n) % 12 = 6 := by
      have h3sig : 3 ∣ sigma 1 n := by
        rw [hsig_eq, h45_eq, sigma_45]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : 3 ∣ 78) _) _) _) _) _) _) _) _
      have h3n : 3 ∣ n := by
        rw [hn_eq, h45_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : 3 ∣ 45) _) _) _) _) _) _) _) _
      have h3E : 3 ∣ (sigma 1 n - 2 * n) := by
        obtain ⟨x, hx⟩ := h3sig; obtain ⟨y, hy⟩ := h3n; exact ⟨x - 2 * y, by omega⟩
      obtain ⟨t, ht⟩ := h3E; omega
    have hsig_45_bound : sigma 1 (9 * 5 ^ a) * 15 ≤ 26 * (9 * 5 ^ a) := by
      rw [h45_eq, sigma_45]
    have hp1_le41 : p1 ≤ 41 := by
      by_contra hgt; push Not at hgt
      have g1 : 43 ≤ p1 := next_prime_of_noPrimeOpen (a := 41) (b := 43) hp1_P (by omega) (by decide)
      have g2 : 47 ≤ p2 := next_prime_of_noPrimeOpen (a := 43) (b := 47) hp2_P (by omega) (by decide)
      obtain ⟨_, g3, g4, g5, g6, g7, g8⟩ :=
        tail7_bounds (q3 := 53) (q4 := 59) (q5 := 61) (q6 := 67) (q7 := 71) (q8 := 73)
          hp3_P hp4_P hp5_P hp6_P hp7_P hp8_P hlt23 hlt34 hlt45 hlt56 hlt67 hlt78 g2 (by decide)
      exact abundancy_contra hn_ab hn_eq hsig_eq hsig_45_bound (by norm_num)
        hp1_P hp2_P hp3_P hp4_P hp5_P hp6_P hp7_P hp8_P
        g1 g2 g3 g4 g5 g6 g7 g8 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by norm_num)
    have hp1_cases : p1 ∈ ([11, 13, 17, 19, 23] : List ℕ) ∨ p1 ∈ ([29, 31, 37, 41] : List ℕ) := by
      interval_cases p1 <;> (try exact absurd hp1_P (by decide)) <;> simp
    rcases hp1_cases with hs | hl
    · exact solve_a1_small C ha_eq1 hE_mod12 hsig_45_bound hs
    · exact solve_a1_large C ha_eq1 hE_mod12 hsig_45_bound hl
  · have ha2 : 2 ≤ a := by omega
    by_cases hE222 : sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 22
    · exact solve_a_ge2_branch2B C ha2 hE222
    · push Not at hE222
      exact solve_a_ge2_cover C ha2 hE222.1 hE222.2
