import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1

/-!
The even cases of Zhang's shifted-prime-power theorem reduce the composite
core further. The two remaining hypotheses distinguish odd and even largest
entries. The proof uses the half-difference modulo an odd prime power and the
half-sum modulo twice an odd prime power.

Reference: Ying Zhang, Congruence and Uniqueness of Certain Markoff Numbers,
Acta Arithmetica 128 (2007), 295–301, arXiv:math/0612620, Theorem 2.
-/

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1
  (markov_small_two markov_lt_of_gt_two markov_sq_add_lt markov_coprime)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1
  (markov_add_identity markov_sub_identity prime_pow_dvd_sub_or_add eq_of_sub_eq_of_mul_eq)

private theorem size_bounds {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (hc : 4 ≤ c) : 2 * (b : ℤ) < (c : ℤ) ∧ 4 * ((a : ℤ) + b) < 3 * (c : ℤ) := by
  have hbc := markov_lt_of_gt_two (by omega : 2 < c) ht
  obtain ⟨ha, hab, _, heq⟩ := ht
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have hbcZ : (b : ℤ) < c := by exact_mod_cast hbc
  have hcZ : (4 : ℤ) ≤ c := by exact_mod_cast hc
  have heqZ : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = 3 * (a : ℤ) * b * c := by
    exact_mod_cast heq
  by_cases ha1 : a = 1
  · subst a
    norm_num at heqZ
    have hbHalf : 2 * (b : ℤ) < c := by
      by_contra! h
      have hf := mul_nonneg (sub_nonneg.mpr hbcZ.le) (sub_nonneg.mpr h)
      have hs : (b : ℤ)^2 ≤ 1 := by nlinarith only [heqZ, hf]
      have hB : (2 : ℤ) ≤ b := by omega
      have ht := mul_nonneg (show (0 : ℤ) ≤ b - 2 by omega) (show (0 : ℤ) ≤ b + 2 by omega)
      nlinarith only [hs, ht]
    exact ⟨hbHalf, by omega⟩
  · have hs : (a : ℤ)^2 + (b : ℤ)^2 < (c : ℤ)^2 := by
      exact_mod_cast (markov_sq_add_lt ha hab hbc heq)
    have hprod : 3 * (a : ℤ) * b < 2 * c := by
      by_contra! h
      have hp := mul_le_mul_of_nonneg_right h (show (0 : ℤ) ≤ c by omega)
      nlinarith only [heqZ, hs, hp]
    have ha2 : (2 : ℤ) ≤ a := by omega
    have hb2 : (2 : ℤ) ≤ b := by omega
    have h2b : 2 * (b : ℤ) ≤ (a : ℤ) * b := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha2) hbZ.le]
    have hsum : (a : ℤ) + b ≤ (a : ℤ) * b := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2), ha2, hb2]
    exact ⟨by linarith only [hprod, h2b, hcZ], by linarith only [hprod, hsum, hcZ]⟩

private theorem odd_legs {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (hc : 2 ∣ c) : (a : ℤ) % 2 = 1 ∧ (b : ℤ) % 2 = 1 := by
  have hcopp := markov_coprime ht
  have hodd {n : ℕ} (hn : n.Coprime c) : (n : ℤ) % 2 = 1 := by
    by_contra h
    have hn2 : 2 ∣ n := by omega
    have h2 := Nat.dvd_gcd hn2 hc
    rw [Nat.coprime_iff_gcd_eq_one.mp hn] at h2
    omega
  exact ⟨hodd hcopp.2.2, hodd hcopp.2.1⟩

private theorem prime_not_dvd_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ (q : ℤ) ∣ 2 := by
  intro hd
  have hdN : q ∣ 2 := by exact_mod_cast hd
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdN)

private theorem prime_not_dvd_half {q k : ℕ} {m c : ℤ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hk : 0 < k) (hm : c = 2 * m)
    (hcase : 3 * c - 2 = 4 * (q : ℤ)^k ∨ 3 * c + 2 = 8 * (q : ℤ)^k) :
    ¬ (q : ℤ) ∣ m := by
  intro hd
  have hqc : (q : ℤ) ∣ c := by
    rw [hm]
    exact dvd_mul_of_dvd_right hd 2
  have hq3c : (q : ℤ) ∣ 3 * c := dvd_mul_of_dvd_right hqc 3
  have hqQ : (q : ℤ) ∣ (q : ℤ)^k := dvd_pow_self (q : ℤ) hk.ne'
  apply prime_not_dvd_two hq hq2
  rcases hcase with h | h
  · have h2 : (2 : ℤ) = 3*c - 4*(q : ℤ)^k := by rw [← h]; ring
    rw [h2]
    exact dvd_sub hq3c (dvd_mul_of_dvd_right hqQ 4)
  · have h2 : (2 : ℤ) = 8*(q : ℤ)^k - 3*c := by rw [← h]; ring
    rw [h2]
    exact dvd_sub (dvd_mul_of_dvd_right hqQ 8) hq3c

private theorem small_roots_equal {M x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxx : 2*x < M) (hyy : 2*y < M) (h : M ∣ x-y ∨ M ∣ x+y) : x = y := by
  rcases h with hd | hs
  · have hz := Int.eq_zero_of_abs_lt_dvd hd (show |x-y| < M by rw [abs_lt]; omega)
    omega
  · have hz := Int.eq_zero_of_abs_lt_dvd hs (show |x+y| < M by rw [abs_lt]; omega)
    omega

private theorem odd_of_square_add_odd_square {x m v : ℤ} (hm : m % 2 = 1)
    (hs : x^2 + m^2 = 2 * v) : x % 2 = 1 := by
  by_contra h
  obtain ⟨j, hj⟩ : ∃ j : ℤ, x = 2*j := ⟨x/2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 2*t+1 := ⟨m/2, by omega⟩
  rw [hj, ht] at hs
  have hbad : 2 * (2*(j^2+t^2+t)-v) = -1 := by linear_combination hs
  omega

private theorem eq_of_sum_and_product {a b a' b' : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hab' : a' ≤ b') (hs : (a : ℤ) + b = (a' : ℤ) + b')
    (hp : (a : ℤ) * b = (a' : ℤ) * b') : a = a' ∧ b = b' := by
  have hsq := congrArg (fun z : ℤ => z^2) hs
  have hf : (((b : ℤ)-a) - ((b' : ℤ)-a')) * (((b : ℤ)-a) + ((b' : ℤ)-a')) = 0 := by
    linear_combination hsq - 4 * hp
  have hd : (b : ℤ) - a = (b' : ℤ) - a' := by
    rcases mul_eq_zero.mp hf with h | h <;> omega
  exact eq_of_sub_eq_of_mul_eq ha hab hd hp

private theorem even_shifted_prime_power {a b c a' b' q k : ℕ}
    (ht : IsNormalizedMarkovTriple a b c) (ht' : IsNormalizedMarkovTriple a' b' c)
    (hc : Even c) (hc4 : c % 4 ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2) (hk : 0 < k)
    (hcase : 3 * (c : ℤ) - 2 = 4 * (q : ℤ)^k ∨ 3 * (c : ℤ) + 2 = 8 * (q : ℤ)^k) :
    a = a' ∧ b = b' := by
  have hc2 : 2 ∣ c := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by omega⟩
  have hcPos : 0 < c := lt_of_lt_of_le ht.1 (ht.2.1.trans ht.2.2.1)
  by_cases hsmall : c = 2
  · subst c
    obtain ⟨ha, hb⟩ := markov_small_two ht
    obtain ⟨ha', hb'⟩ := markov_small_two ht'
    exact ⟨ha.trans ha'.symm, hb.trans hb'.symm⟩
  have hcGe : 4 ≤ c := by omega
  obtain ⟨hbHalf, hsBound⟩ := size_bounds ht hcGe
  obtain ⟨hbHalf', hsBound'⟩ := size_bounds ht' hcGe
  obtain ⟨hao, hbo⟩ := odd_legs ht hc2
  obtain ⟨hao', hbo'⟩ := odd_legs ht' hc2
  obtain ⟨ha, hab, _, heq⟩ := ht
  obtain ⟨_, hab', _, heq'⟩ := ht'
  let m := (c : ℤ) / 2
  have hm : (c : ℤ) = 2 * m := by dsimp [m]; omega
  have hmOdd : m % 2 = 1 := by omega
  have hqPos : (0 : ℤ) < (q : ℤ)^k := pow_pos (by exact_mod_cast hq.pos) _
  have hcop := prime_not_dvd_half hq hq2 hk hm hcase
  rcases hcase with hminus | hplus
  · obtain ⟨x, hx⟩ : ∃ x : ℤ, (b : ℤ) - a = 2*x := ⟨((b : ℤ)-a)/2, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℤ, (b' : ℤ) - a' = 2*y := ⟨((b' : ℤ)-a')/2, by omega⟩
    have ex : x^2 + m^2 = (a : ℤ) * b * (q : ℤ)^k := by
      have h := markov_sub_identity heq
      rw [hminus, hx, hm] at h
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
      linear_combination h
    have ey : y^2 + m^2 = (a' : ℤ) * b' * (q : ℤ)^k := by
      have h := markov_sub_identity heq'
      rw [hminus, hy, hm] at h
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
      linear_combination h
    have hd := prime_pow_dvd_sub_or_add hq hq2 hk
      (show (q : ℤ)^k ∣ x^2+m^2 by rw [ex]; exact dvd_mul_left _ _)
      (show (q : ℤ)^k ∣ y^2+m^2 by rw [ey]; exact dvd_mul_left _ _) hcop
    have he : x = y :=
      small_roots_equal (by omega) (by omega) (by omega) (by omega) hd
    have hp : (a : ℤ)*b = (a' : ℤ)*b' := by
      apply mul_right_cancel₀ hqPos.ne'
      rw [← ex, ← ey, he]
    exact eq_of_sub_eq_of_mul_eq ha hab (by omega) hp
  · obtain ⟨x, hx⟩ : ∃ x : ℤ, (a : ℤ) + b = 2*x := ⟨((a : ℤ)+b)/2, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℤ, (a' : ℤ) + b' = 2*y := ⟨((a' : ℤ)+b')/2, by omega⟩
    have ex : x^2 + m^2 = (a : ℤ) * b * (2 * (q : ℤ)^k) := by
      have h := markov_add_identity heq
      rw [hplus, hx, hm] at h
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
      linear_combination h
    have ey : y^2 + m^2 = (a' : ℤ) * b' * (2 * (q : ℤ)^k) := by
      have h := markov_add_identity heq'
      rw [hplus, hy, hm] at h
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
      linear_combination h
    have hxo := odd_of_square_add_odd_square hmOdd
      (show x^2 + m^2 = 2*((a : ℤ)*b*(q : ℤ)^k) by rw [ex]; ring)
    have hyo := odd_of_square_add_odd_square hmOdd
      (show y^2 + m^2 = 2*((a' : ℤ)*b'*(q : ℤ)^k) by rw [ey]; ring)
    have hpow : (q : ℤ)^k ∣ 2*(q : ℤ)^k := dvd_mul_left _ _
    have hd := prime_pow_dvd_sub_or_add hq hq2 hk
      (hpow.trans (show 2*(q : ℤ)^k ∣ x^2+m^2 by rw [ex]; exact dvd_mul_left _ _))
      (hpow.trans (show 2*(q : ℤ)^k ∣ y^2+m^2 by rw [ey]; exact dvd_mul_left _ _)) hcop
    have hcopTwo : IsCoprime ((q : ℤ)^k) 2 :=
      ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hq)).mpr
        (prime_not_dvd_two hq hq2)).pow_left
    have liftEven (t : ℤ) (htwo : 2 ∣ t) (hqt : (q : ℤ)^k ∣ t) : 2*(q : ℤ)^k ∣ t := by
      obtain ⟨u, rfl⟩ := htwo
      obtain ⟨v, hv⟩ := hcopTwo.dvd_of_dvd_mul_left hqt
      exact ⟨v, by rw [hv, mul_assoc]⟩
    have hv : 2*(q : ℤ)^k ∣ x-y ∨ 2*(q : ℤ)^k ∣ x+y :=
      hd.imp (liftEven (x-y) (by omega)) (liftEven (x+y) (by omega))
    have he : x = y :=
      small_roots_equal (by omega) (by omega) (by omega) (by omega) hv
    have hp : (a : ℤ)*b = (a' : ℤ)*b' := by
      apply mul_right_cancel₀ (mul_ne_zero (show (2 : ℤ) ≠ 0 by norm_num) hqPos.ne')
      rw [← ex, ← ey, he]
    exact eq_of_sum_and_product ha hab hab' (by omega) hp

/-- The remaining odd composite core. -/
def H1 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
    c % 4 ≠ 0 → 2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    Odd c → ¬ (IsPrimePow (3*c-2) ∨ IsPrimePow (3*c+2)) →
    a = a' ∧ b = b'

/-- The even composite core after removing both shifted prime-power families. -/
def H2 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
    c % 4 ≠ 0 → 2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    Even c →
    (¬ ∃ q k : ℕ, q.Prime ∧ q ≠ 2 ∧ 0 < k ∧
      (3*(c : ℤ)-2 = 4*(q : ℤ)^k ∨ 3*(c : ℤ)+2 = 8*(q : ℤ)^k)) →
    a = a' ∧ b = b'

theorem main : H1 → H2 → OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1.H2 := by
  intro hodd heven a b c a' b' ht ht' hc4 hcard hmod hprior
  rcases Nat.even_or_odd c with hc | hc
  · by_cases h : ∃ q k : ℕ, q.Prime ∧ q ≠ 2 ∧ 0 < k ∧
        (3*(c : ℤ)-2 = 4*(q : ℤ)^k ∨ 3*(c : ℤ)+2 = 8*(q : ℤ)^k)
    · obtain ⟨q, k, hq, hq2, hk, hcase⟩ := h
      exact even_shifted_prime_power ht ht' hc hc4 hq hq2 hk hcase
    · exact heven a b c a' b' ht ht' hc4 hcard hmod hc h
  · exact hodd a b c a' b' ht ht' hc4 hcard hmod hc (fun h => hprior ⟨hc, h⟩)

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1
