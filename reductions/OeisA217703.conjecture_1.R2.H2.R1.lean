import OMAReductions.R_OeisA217703_conjecture_1_R2
import Mathlib

/-!
Reduction OeisA217703.conjecture_1.R2.H2.R1 of step OeisA217703.conjecture_1.R2.H2.
Companion to https://swarmmemo.com/r/math/d4bee3457666012ac0c079f2b151b003.
Formalizes the closed form, Theorems A and B (2-adic valuations), parity, mod-3,
and the 2-adic non-vanishing of S_n(0) for n >= 2, reducing R2.H2 to the Lucas
congruence mod p (H1) and certifying primes on the remaining 1/6 of negative
integers x0 < 0 with 4 | x0 and x0 % 3 != 2 (H2).
-/

namespace OMA.R_OeisA217703_conjecture_1_R2_H2_R1

open Polynomial OeisA217703 Finset

private lemma eval_S0 (x : ℤ) : (polyS 0).eval x = 1 := by simp [polyS]

private lemma eval_S1 (x : ℤ) : (polyS 1).eval x = x := by simp [polyS]

private lemma eval_rec (k : ℕ) (x : ℤ) :
    (polyS (k + 2)).eval x =
      (x + 2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1)) * (polyS (k + 1)).eval x -
        ((k : ℤ) + 1) ^ 4 * (polyS k).eval x := by
  rw [polyS]; simp

private lemma coeff_eq_zero {n k : ℕ} (h : n < k) :
    (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2 = 0 := by
  simp [Nat.choose_eq_zero_of_lt h]

private lemma key_coeff (n k : ℕ) :
    ((-1 : ℤ) ^ (k + 1) * ((n + 2).choose (k + 1) : ℤ) ^ 3 * ((n + 2 - (k + 1)).factorial : ℤ) ^ 2) -
      (1 + ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 + 2 * ((n : ℤ) + 1) * ((n : ℤ) + 2)) *
        ((-1 : ℤ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) ^ 3 * ((n + 1 - (k + 1)).factorial : ℤ) ^ 2) +
      ((n : ℤ) + 1) ^ 4 *
        ((-1 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ) ^ 3 * ((n - (k + 1)).factorial : ℤ) ^ 2) +
      ((-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) ^ 3 * ((n + 1 - k).factorial : ℤ) ^ 2) = 0 := by
  rcases lt_trichotomy (k + 1) (n + 1) with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    rw [show k + 1 + m + 2 - (k + 1) = m + 2 by omega,
      show k + 1 + m + 1 - (k + 1) = m + 1 by omega,
      show k + 1 + m - (k + 1) = m by omega,
      show k + 1 + m + 1 - k = m + 2 by omega]
    have h1 : ((k + 1 + m + 2).choose (k + 1) : ℚ) =
        (k + m + 3) * (k + m + 2) * (k + m + 1).factorial /
          ((k + 1) * k.factorial * ((m + 2) * (m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 2 - (k + 1) = m + 2 by omega,
        show k + 1 + m + 2 = (k + m + 1) + 1 + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h2 : ((k + 1 + m + 1).choose (k + 1) : ℚ) =
        (k + m + 2) * (k + m + 1).factorial /
          ((k + 1) * k.factorial * ((m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 1 - (k + 1) = m + 1 by omega,
        show k + 1 + m + 1 = (k + m + 1) + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h3 : ((k + 1 + m).choose (k + 1) : ℚ) =
        (k + m + 1).factorial / ((k + 1) * k.factorial * m.factorial) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m - (k + 1) = m by omega,
        show k + 1 + m = k + m + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h4 : ((k + 1 + m + 1).choose k : ℚ) =
        (k + m + 2) * (k + m + 1).factorial /
          (k.factorial * ((m + 2) * (m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 1 - k = m + 2 by omega,
        show k + 1 + m + 1 = (k + m + 1) + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have hq : ((-1 : ℤ) ^ (k + 1) * ((k + 1 + m + 2).choose (k + 1) : ℤ) ^ 3 * ((m + 2).factorial : ℤ) ^ 2 -
        (1 + ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 +
            2 * (((k + 1 + m : ℕ) : ℤ) + 1) * (((k + 1 + m : ℕ) : ℤ) + 2)) *
          ((-1) ^ (k + 1) * ((k + 1 + m + 1).choose (k + 1) : ℤ) ^ 3 * ((m + 1).factorial : ℤ) ^ 2) +
        (((k + 1 + m : ℕ) : ℤ) + 1) ^ 4 *
          ((-1) ^ (k + 1) * ((k + 1 + m).choose (k + 1) : ℤ) ^ 3 * (m.factorial : ℤ) ^ 2) +
        (-1) ^ k * ((k + 1 + m + 1).choose k : ℤ) ^ 3 * ((m + 2).factorial : ℤ) ^ 2 : ℚ) = 0 := by
      push_cast
      rw [h1, h2, h3, h4]
      simp only [Nat.factorial_succ]
      push_cast
      have hk : (k.factorial : ℚ) ≠ 0 := by positivity
      have hm : (m.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    exact_mod_cast hq
  · obtain rfl : k = n := by omega
    rw [coeff_eq_zero (show k < k + 1 by omega)]
    simp only [mul_zero, add_zero]
    rw [show k + 2 - (k + 1) = 1 by omega, show k + 1 - (k + 1) = 0 by omega,
      show k + 1 - k = 1 by omega, Nat.choose_self, Nat.choose_succ_self_right,
      show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_self_right]
    push_cast; ring
  · rcases Nat.lt_or_ge k (n + 2) with h' | h'
    · obtain rfl : k = n + 1 := by omega
      rw [coeff_eq_zero (show n + 1 < n + 1 + 1 by omega),
        coeff_eq_zero (show n < n + 1 + 1 by omega)]
      simp only [mul_zero, add_zero, Nat.choose_self, Nat.sub_self]
      push_cast; ring
    · rw [coeff_eq_zero (show n + 2 < k + 1 by omega),
        coeff_eq_zero (show n + 1 < k + 1 by omega),
        coeff_eq_zero (show n < k + 1 by omega),
        coeff_eq_zero (show n + 1 < k by omega)]
      ring

private lemma closed_form (n : ℕ) (d : ℤ) :
    (polyS n).eval (1 - d) =
      ∑ k ∈ range (n + 1),
        ((-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2) *
          ∏ j ∈ range k, ((j : ℤ) ^ 2 + j + d) := by
  let c : ℕ → ℕ → ℤ := fun r k => (-1 : ℤ) ^ k * (r.choose k : ℤ) ^ 3 * ((r - k).factorial : ℤ) ^ 2
  let P : ℕ → ℤ := fun k => ∏ j ∈ range k, ((j : ℤ) ^ 2 + j + d)
  let CF : ℕ → ℤ := fun r => ∑ k ∈ range (r + 1), c r k * P k
  have hP_succ : ∀ k : ℕ, P (k + 1) = P k * ((k : ℤ) ^ 2 + k + d) := fun k => by
    simp [P, prod_range_succ]
  have hCF_ext : ∀ (r N : ℕ), r + 1 ≤ N → ∑ k ∈ range N, c r k * P k = CF r := by
    intro r N h
    symm
    apply sum_subset (range_subset_range.mpr h)
    intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [show c r k = 0 from coeff_eq_zero (by omega), zero_mul]
  have hCF_rec : ∀ m : ℕ,
      CF (m + 2) = ((1 - d) + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1)) * CF (m + 1) -
        ((m : ℤ) + 1) ^ 4 * CF m := by
    intro m
    let g : ℕ → ℤ := fun k =>
      c (m + 2) k - (1 + (k : ℤ) + (k : ℤ) ^ 2 + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 2)) * c (m + 1) k +
        ((m : ℤ) + 1) ^ 4 * c m k
    have hg0 : g 0 = 0 := by
      simp only [g, c, pow_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.factorial_succ]
      push_cast; ring
    rw [← hCF_ext (m + 1) (m + 3) (by omega), ← hCF_ext m (m + 3) (by omega)]
    change ∑ k ∈ range (m + 2 + 1), c (m + 2) k * P k =
      ((1 - d) + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1)) * (∑ k ∈ range (m + 3), c (m + 1) k * P k) -
        ((m : ℤ) + 1) ^ 4 * (∑ k ∈ range (m + 3), c m k * P k)
    rw [mul_sum, mul_sum, ← sub_eq_zero, ← sum_sub_distrib, ← sum_sub_distrib]
    have hterm : ∀ k ∈ range (m + 2 + 1), c (m + 2) k * P k -
        ((1 - d) + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1)) * (c (m + 1) k * P k) +
        ((m : ℤ) + 1) ^ 4 * (c m k * P k) = g k * P k + c (m + 1) k * P (k + 1) := by
      intro k _
      rw [hP_succ]; simp only [g]; ring
    have hs : ∑ k ∈ range (m + 2 + 1), (c (m + 2) k * P k -
        ((1 - d) + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1)) * (c (m + 1) k * P k) +
        ((m : ℤ) + 1) ^ 4 * (c m k * P k)) = 0 := by
      rw [sum_congr rfl hterm, sum_add_distrib, sum_range_succ',
        sum_range_succ (fun k => c (m + 1) k * P (k + 1)),
        show c (m + 1) (m + 2) = 0 from coeff_eq_zero (by omega), hg0, zero_mul, zero_mul,
        add_zero, add_zero, ← sum_add_distrib]
      apply sum_eq_zero
      intro k _
      have hk := key_coeff m k
      have hgk : g (k + 1) = -c (m + 1) k := by
        simp only [g, c]
        rw [Nat.cast_add, Nat.cast_one]
        linear_combination hk
      rw [hgk]; ring
    rw [← hs]
    apply sum_congr rfl
    intro k _
    ring
  change (polyS n).eval (1 - d) = CF n
  induction n using Nat.twoStepInduction with
  | zero => simp [eval_S0, CF, c, P]
  | one => simp [eval_S1, CF, c, P, sum_range_succ]; ring
  | more k ih₀ ih₁ => rw [eval_rec, ih₀, ih₁, hCF_rec]

private lemma P_odd (d : ℤ) (hd : Odd d) (k : ℕ) :
    Odd (∏ j ∈ range k, ((j : ℤ) ^ 2 + j + d)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    apply ih.mul
    have : Even ((k : ℤ) ^ 2 + k) := by
      have := Int.even_mul_succ_self (k : ℤ)
      rw [show (k : ℤ) * (k + 1) = (k : ℤ) ^ 2 + k by ring] at this; exact this
    exact this.add_odd hd

private lemma padicValInt_two_pow_mul_odd (e : ℕ) (w : ℤ) (hw : Odd w) :
    (2 : ℤ) ^ e * w ≠ 0 ∧ padicValInt 2 ((2 : ℤ) ^ e * w) = e := by
  have hw0 : w ≠ 0 := by rintro rfl; exact absurd hw (by decide)
  have h2 : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨mul_ne_zero h2 hw0, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.mul h2 hw0, show (2 : ℤ) ^ e = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl,
    padicValInt.of_nat, padicValNat.prime_pow, padicValInt.eq_zero_of_not_dvd, add_zero]
  rintro ⟨t, ht⟩
  exact (Int.not_even_iff_odd.mpr hw) ⟨t, by push_cast at ht; omega⟩

private lemma eq_two_pow_mul_odd (x : ℤ) (hx : x ≠ 0) :
    ∃ u : ℤ, Odd u ∧ x = (2 : ℤ) ^ padicValInt 2 x * u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := 2) x
  refine ⟨u, ?_, by simpa using hu⟩
  rcases Int.even_or_odd u with ⟨t, ht⟩ | h
  · exfalso
    have hd : ((2 : ℕ) : ℤ) ^ (padicValInt 2 x + 1) ∣ x := ⟨t, by
      push_cast at hu ⊢; linear_combination hu + (2 : ℤ) ^ padicValInt 2 x * ht⟩
    rcases (padicValInt_dvd_iff (p := 2) _ x).mp hd with h | h
    · exact hx h
    · omega
  · exact h

private lemma sq_dvd_coeff (m k : ℕ) (hk : k ≤ m) :
    ((m : ℤ) + 1) ^ 2 ∣
      ((-1 : ℤ) ^ k * ((m + 2).choose k : ℤ) ^ 3 * ((m + 2 - k).factorial : ℤ) ^ 2) := by
  have hfac : (m + 1) ∣ (m + 2).choose k * (m + 2 - k).factorial := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 2 by omega)
    rw [Nat.factorial_succ, Nat.factorial_succ, hq] at h1
    have hpos : 0 < k.factorial := Nat.factorial_pos k
    refine ⟨(m + 2) * q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (m + 2).choose k * (m + 2 - k).factorial * k.factorial
        = (m + 2).choose k * k.factorial * (m + 2 - k).factorial := by ring
      _ = _ := by rw [h1]; ring
  obtain ⟨r, hr⟩ := hfac
  refine ⟨(-1) ^ k * ((m + 2).choose k : ℤ) * (r : ℤ) ^ 2, ?_⟩
  have : ((m + 2).choose k : ℤ) * ((m + 2 - k).factorial : ℤ) = ((m : ℤ) + 1) * r := by
    exact_mod_cast hr
  linear_combination ((-1) ^ k * ((m + 2).choose k : ℤ) *
    (((m + 2).choose k : ℤ) * ((m + 2 - k).factorial : ℤ) + ((m : ℤ) + 1) * r)) * this

private lemma theoremB (x₀ : ℤ) (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (hx : Even x₀) (hx0 : x₀ ≠ 0)
    (hv : padicValInt 2 x₀ ≤ padicValNat 2 (n - 1)) :
    (polyS n).eval x₀ ≠ 0 ∧ padicValInt 2 ((polyS n).eval x₀) = padicValInt 2 x₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set e := padicValInt 2 x₀ with he
  set j := padicValNat 2 (m + 2 - 1) with hj
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have h2j : (2 : ℤ) ^ j ∣ (m : ℤ) + 1 := by
    have := pow_padicValNat_dvd (p := 2) (n := m + 2 - 1)
    rw [← hj, hm1] at this; exact_mod_cast this
  have hj1 : 1 ≤ j := by
    rw [hj, hm1]; apply one_le_padicValNat_of_dvd (by omega)
    obtain ⟨r, hr⟩ := hn; exact ⟨r, by omega⟩
  have hmodd : Odd m := by
    obtain ⟨r, hr⟩ := hn; exact ⟨r - 1, by omega⟩
  have hd : Odd (1 - x₀) := by
    obtain ⟨t, ht⟩ := hx; exact ⟨-t, by omega⟩
  obtain ⟨u, hu, hxu⟩ := eq_two_pow_mul_odd x₀ hx0
  rw [← he] at hxu
  let c : ℕ → ℕ → ℤ := fun r k => (-1 : ℤ) ^ k * (r.choose k : ℤ) ^ 3 * ((r - k).factorial : ℤ) ^ 2
  let P : ℕ → ℤ := fun k => ∏ i ∈ range k, ((i : ℤ) ^ 2 + i + (1 - x₀))
  have hdiv : (2 : ℤ) ^ (e + 1) ∣ ((m : ℤ) + 1) ^ 2 := by
    calc (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ (2 * j) := pow_dvd_pow _ (by omega)
      _ = ((2 : ℤ) ^ j) ^ 2 := by ring
      _ ∣ ((m : ℤ) + 1) ^ 2 := pow_dvd_pow_of_dvd h2j 2
  have hfront : (2 : ℤ) ^ (e + 1) ∣ ∑ k ∈ range (m + 1), c (m + 2) k * P k := by
    apply dvd_sum
    intro k hk
    rw [mem_range] at hk
    exact (hdiv.trans (sq_dvd_coeff m k (by omega))).mul_right _
  have hback : (2 : ℤ) ^ (e + 1) ∣ ((m : ℤ) + 1) * (((m : ℤ) + 2) ^ 2 + 1) := by
    have h2 : (2 : ℤ) ∣ ((m : ℤ) + 2) ^ 2 + 1 := by
      obtain ⟨r, hr⟩ := hmodd; exact ⟨2 * r ^ 2 + 6 * r + 5, by rw [hr]; push_cast; ring⟩
    calc (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ (j + 1) := pow_dvd_pow _ (by omega)
      _ = (2 : ℤ) ^ j * 2 := pow_succ _ _
      _ ∣ _ := mul_dvd_mul h2j h2
  have hlast : c (m + 2) (m + 1) * P (m + 1) + c (m + 2) (m + 1 + 1) * P (m + 1 + 1) =
      P (m + 1) * (((m : ℤ) + 1) * (((m : ℤ) + 2) ^ 2 + 1) + x₀) := by
    have hs1 : (-1 : ℤ) ^ (m + 1) = 1 := (hmodd.add_one).neg_one_pow
    have hs2 : (-1 : ℤ) ^ (m + 1 + 1) = -1 := (hmodd.add_one.add_one).neg_one_pow
    have hPs : P (m + 1 + 1) = P (m + 1) * (((m + 1 : ℕ) : ℤ) ^ 2 + (m + 1 : ℕ) + (1 - x₀)) := by
      simp [P, prod_range_succ]
    simp only [c, hPs, hs1, hs2, Nat.choose_self,
      show m + 2 - (m + 1) = 1 by omega, show m + 2 - (m + 1 + 1) = 0 by omega,
      show m + 1 + 1 = m + 2 by omega, Nat.choose_succ_self_right]
    push_cast; ring
  obtain ⟨A, hA⟩ := hfront
  obtain ⟨B, hB⟩ := hback
  have hS : (polyS (m + 2)).eval x₀ = 2 ^ e * (P (m + 1) * u + 2 * (A + P (m + 1) * B)) := by
    have hcf := closed_form (m + 2) (1 - x₀)
    rw [show (1 : ℤ) - (1 - x₀) = x₀ by ring] at hcf
    change (polyS (m + 2)).eval x₀ = ∑ k ∈ range (m + 2 + 1), c (m + 2) k * P k at hcf
    rw [hcf, show m + 2 + 1 = m + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      add_assoc, hlast, hA, hB, hxu]
    ring
  rw [hS]
  apply padicValInt_two_pow_mul_odd
  exact ((P_odd _ hd _).mul hu).add_even (even_two_mul _)

private lemma hensel (a : ℤ) (ha : Even a) (N : ℕ) :
    ∃ w : ℕ, (2 : ℤ) ^ (N + 1) ∣ (w : ℤ) * (w + 1) - a := by
  induction N with
  | zero =>
    obtain ⟨t, ht⟩ := ha
    exact ⟨0, -t, by rw [ht]; ring⟩
  | succ N ih =>
    obtain ⟨w, t, ht⟩ := ih
    rcases Int.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨w, r, by rw [ht, hr, pow_succ]; ring⟩
    · refine ⟨w + 2 ^ (N + 1), r + w + 1 + 2 ^ N, ?_⟩
      push_cast
      have h := ht
      rw [hr] at h
      have e : ((w : ℤ) + 2 ^ (N + 1)) * ((w : ℤ) + 2 ^ (N + 1) + 1) - a =
          ((w : ℤ) * (w + 1) - a) + 2 ^ (N + 1) * (2 * w + 1) + 2 ^ (N + 1) * 2 ^ (N + 1) := by ring
      rw [e, h]; ring

private lemma descFactorial_cast (w k : ℕ) :
    ((w + k).descFactorial (2 * k) : ℤ) = ∏ j ∈ range k, (((w : ℤ) - j) * ((w : ℤ) + 1 + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show w + (k + 1) = (w + k) + 1 by ring, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.succ_descFactorial_succ, Nat.descFactorial_succ, prod_range_succ]
    push_cast
    rw [ih]
    rcases Nat.lt_or_ge w k with h | h
    · have hz : ∏ j ∈ range k, (((w : ℤ) - j) * ((w : ℤ) + 1 + j)) = 0 :=
        prod_eq_zero (mem_range.mpr h) (by ring)
      rw [hz]; ring
    · rw [Nat.cast_sub (by omega)]; push_cast; ring

private lemma term_dvd (n k w : ℕ) (hk : 1 ≤ k) :
    2 * (n.factorial : ℤ) ^ 2 ∣
      ((-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2) *
        ∏ j ∈ range k, ((j : ℤ) ^ 2 + j + -((w : ℤ) * (w + 1))) := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [coeff_eq_zero h, zero_mul]; exact dvd_zero _
  have hP : (∏ j ∈ range k, ((j : ℤ) ^ 2 + j + -((w : ℤ) * (w + 1)))) =
      (-1) ^ k * ((w + k).descFactorial (2 * k) : ℤ) := by
    rw [descFactorial_cast, show ((-1 : ℤ)) ^ k = ∏ _j ∈ range k, (-1 : ℤ) by simp, ← prod_mul_distrib]
    apply prod_congr rfl; intro j _; ring
  obtain ⟨E, hE⟩ := Nat.factorial_dvd_descFactorial (w + k) (2 * k)
  have h2k := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h2k
  have hnk := Nat.choose_mul_factorial_mul_factorial h
  obtain ⟨t, ht⟩ := Nat.two_dvd_centralBinom_of_one_le (n := k) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose] at ht
  refine ⟨(n.choose k : ℤ) * t * E, ?_⟩
  rw [hP, hE, ← h2k, ← hnk, ht]
  push_cast
  have hs : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination
    ((n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2 *
      (2 * t * (k.factorial : ℤ) * k.factorial) * E) * hs

private lemma theoremA (x₀ : ℤ) (hx : Odd x₀) (n : ℕ) :
    (polyS n).eval x₀ ≠ 0 ∧ padicValInt 2 ((polyS n).eval x₀) = 2 * padicValNat 2 n.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 n.factorial with hv
  obtain ⟨w, hw⟩ := hensel (x₀ - 1) (by obtain ⟨t, ht⟩ := hx; exact ⟨t, by omega⟩) (2 * v)
  set y : ℤ := 1 + (w : ℤ) * (w + 1)
  obtain ⟨T, hT⟩ : ∃ T, (polyS n).eval y = (n.factorial : ℤ) ^ 2 * (1 + 2 * T) := by
    have hcf := closed_form n (-((w : ℤ) * (w + 1)))
    rw [show (1 : ℤ) - -((w : ℤ) * (w + 1)) = y by ring] at hcf
    rw [hcf, sum_range_succ']
    obtain ⟨T, hT⟩ := dvd_sum (fun k (_ : k ∈ range n) => term_dvd n (k + 1) w (by omega))
    refine ⟨T, ?_⟩
    rw [hT]; simp; ring
  have hxy : x₀ - y = -((w : ℤ) * (w + 1) - (x₀ - 1)) := by ring
  have h2 : (2 : ℤ) ^ (2 * v + 1) ∣ x₀ - y := by rw [hxy]; exact dvd_neg.mpr hw
  obtain ⟨s, hs⟩ := h2.trans (sub_dvd_eval_sub x₀ y (polyS n))
  obtain ⟨o, ho, hno⟩ := eq_two_pow_mul_odd (n.factorial : ℤ) (by positivity)
  rw [padicValInt.of_nat, ← hv] at hno
  have hS : (polyS n).eval x₀ = 2 ^ (2 * v) * (o ^ 2 * (1 + 2 * T) + 2 * s) := by
    linear_combination hs + hT + (1 + 2 * T) * ((n.factorial : ℤ) + 2 ^ v * o) * hno
  rw [hS]
  apply padicValInt_two_pow_mul_odd
  have h1 : Odd (1 + 2 * T) := by rw [add_comm]; exact odd_two_mul_add_one T
  exact (ho.pow.mul h1).add_even (even_two_mul _)

private lemma odd_eval_even (x : ℤ) (hx : Even x) (m : ℕ) : Odd ((polyS (2 * m)).eval x) := by
  induction m with
  | zero => simp [eval_S0]
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h, eval_rec]
    apply Even.sub_odd
    · apply Even.mul_right
      exact hx.add ((even_two_mul _).mul_right _)
    · apply Odd.mul _ ih
      apply Odd.pow
      exact ⟨m, by push_cast; ring⟩

private lemma eval_zero_ne_zero (n : ℕ) (hn : 2 ≤ n) : (polyS n).eval 0 ≠ 0 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd := odd_eval_even 0 ⟨0, rfl⟩ m
    rw [← two_mul]
    intro h0
    rw [h0] at hodd
    exact absurd hodd (by decide)
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have heq : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [heq, eval_rec]
    obtain ⟨u, hu, hmu⟩ := eq_two_pow_mul_odd ((r : ℤ) + 1) (by omega)
    set k : ℕ := padicValInt 2 ((r : ℤ) + 1)
    have hodd_even : Odd ((polyS (2 * (r + 1))).eval 0) := odd_eval_even 0 ⟨0, rfl⟩ (r + 1)
    have hidx : (2 * r + 1) + 1 = 2 * (r + 1) := by omega
    rw [hidx]
    have hodd_2m1 : Odd (2 * ((r : ℤ) + 1) + 1) := odd_two_mul_add_one ((r : ℤ) + 1)
    have hrew : (0 + 2 * (((2 * r + 1 : ℕ) : ℤ) + 1) * (((2 * r + 1 : ℕ) : ℤ) + 1 + 1)) *
        (polyS (2 * (r + 1))).eval 0 -
        (((2 * r + 1 : ℕ) : ℤ) + 1) ^ 4 * (polyS (2 * r + 1)).eval 0 =
        (2 : ℤ) ^ (k + 2) *
          (u * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
            2 * ((2 : ℤ) ^ (3 * k + 1) * u ^ 4 * (polyS (2 * r + 1)).eval 0)) := by
      have h1 : (((2 * r + 1 : ℕ) : ℤ) + 1) = 2 * ((r : ℤ) + 1) := by push_cast; ring
      rw [h1]
      have hpow : (2 : ℤ) ^ (k + 2) * (2 * (2 : ℤ) ^ (3 * k + 1)) = 16 * ((2 : ℤ) ^ k) ^ 4 := by
        calc (2 : ℤ) ^ (k + 2) * (2 * (2 : ℤ) ^ (3 * k + 1))
            = (2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ (3 * k + 2) := by rw [pow_succ]; ring
          _ = (2 : ℤ) ^ (4 * k + 4) := by rw [← pow_add]; congr 1; omega
          _ = ((2 : ℤ) ^ k) ^ 4 * (2 : ℤ) ^ 4 := by rw [pow_add, mul_comm 4 k, pow_mul]
          _ = 16 * ((2 : ℤ) ^ k) ^ 4 := by ring
      have hpow2 : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by
        rw [pow_add]; ring
      calc (0 + 2 * (2 * ((r : ℤ) + 1)) * (2 * ((r : ℤ) + 1) + 1)) * (polyS (2 * (r + 1))).eval 0 -
            (2 * ((r : ℤ) + 1)) ^ 4 * (polyS (2 * r + 1)).eval 0
          = 4 * ((r : ℤ) + 1) * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
            16 * ((r : ℤ) + 1) ^ 4 * (polyS (2 * r + 1)).eval 0 := by ring
        _ = 4 * ((2 : ℤ) ^ k * u) * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
            16 * ((2 : ℤ) ^ k * u) ^ 4 * (polyS (2 * r + 1)).eval 0 := by
              linear_combination (4 * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
                16 * (((r : ℤ) + 1) ^ 3 + ((r : ℤ) + 1) ^ 2 * ((2 : ℤ) ^ k * u) +
                  ((r : ℤ) + 1) * ((2 : ℤ) ^ k * u) ^ 2 + ((2 : ℤ) ^ k * u) ^ 3) *
                  (polyS (2 * r + 1)).eval 0) * hmu
        _ = (2 : ℤ) ^ (k + 2) *
              (u * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
                2 * ((2 : ℤ) ^ (3 * k + 1) * u ^ 4 * (polyS (2 * r + 1)).eval 0)) := by
              rw [mul_sub, ← mul_assoc, hpow2]
              linear_combination -(u ^ 4 * (polyS (2 * r + 1)).eval 0) * hpow
    rw [hrew]
    refine (padicValInt_two_pow_mul_odd (k + 2) _ ?_).1
    exact ((hu.mul hodd_2m1).mul hodd_even).sub_even (even_two_mul _)

private lemma eval_ne_zero_mod_three (x : ℤ) (hx : (x : ZMod 3) = 2) (n : ℕ) :
    ((((polyS n).eval x : ℤ)) : ZMod 3) ≠ 0 := by
  set s : ℕ → ZMod 3 := fun k => (((polyS k).eval x : ℤ) : ZMod 3) with hs
  have hrec : ∀ k : ℕ, s (k + 2) =
      (2 + 2 * ((k : ZMod 3) + 1) * ((k : ZMod 3) + 1 + 1)) * s (k + 1) -
        ((k : ZMod 3) + 1) ^ 4 * s k := by
    intro k; simp only [hs]; rw [eval_rec]; push_cast; rw [hx]
  have h30 : (3 : ZMod 3) = 0 := rfl
  have key : ∀ m : ℕ, s (3 * m) = 2 ^ m ∧ s (3 * m + 1) = 2 * 2 ^ m ∧
      s (3 * m + 2) = 2 * 2 ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [hs, eval_S0], by simp [hs, eval_S1, hx], ?_⟩
      rw [hrec]; simp [hs, eval_S0, eval_S1, hx]; decide
    | succ m ih =>
      obtain ⟨e0, e1, e2⟩ := ih
      have e3 : s (3 * m + 3) = 2 * 2 ^ m := by
        rw [hrec (3 * m + 1), e2, e1]; push_cast; rw [h30]
        have hc1 : (2 + 2 * (0 * (m : ZMod 3) + 1 + 1) * (0 * (m : ZMod 3) + 1 + 1 + 1) : ZMod 3) = 2 := by
          simp; decide
        have hc2 : ((0 * (m : ZMod 3) + 1 + 1 : ZMod 3) ^ 4) = 1 := by simp; decide
        rw [hc1, hc2]; ring
      have e4 : s (3 * m + 4) = 2 ^ m := by
        rw [hrec (3 * m + 2), e3, e2]; push_cast; rw [h30]
        have hc1 : (2 + 2 * (0 * (m : ZMod 3) + 2 + 1) * (0 * (m : ZMod 3) + 2 + 1 + 1) : ZMod 3) = 2 := by
          simp [show (2 + 1 : ZMod 3) = 0 from rfl]
        have hc2 : ((0 * (m : ZMod 3) + 2 + 1 : ZMod 3) ^ 4) = 0 := by
          simp [show (2 + 1 : ZMod 3) = 0 from rfl]
        rw [hc1, hc2]
        have h22 : (2 : ZMod 3) * 2 = 1 := by decide
        calc 2 * (2 * (2 : ZMod 3) ^ m) - 0 * (2 * (2 : ZMod 3) ^ m)
            = (2 * 2) * (2 : ZMod 3) ^ m := by ring
          _ = (2 : ZMod 3) ^ m := by rw [h22, one_mul]
      have e5 : s (3 * m + 5) = 2 ^ m := by
        rw [hrec (3 * m + 3), e4, e3]; push_cast; rw [h30]
        have hc1 : (2 + 2 * (0 * (m : ZMod 3) + 0 + 1) * (0 * (m : ZMod 3) + 0 + 1 + 1) : ZMod 3) = 0 := by
          simp; decide
        have hc2 : ((0 * (m : ZMod 3) + 0 + 1 : ZMod 3) ^ 4) = 1 := by simp
        rw [hc1, hc2]
        have hneg2 : -(2 : ZMod 3) = 1 := by decide
        calc 0 * (2 : ZMod 3) ^ m - 1 * (2 * (2 : ZMod 3) ^ m)
            = (-(2 : ZMod 3)) * (2 : ZMod 3) ^ m := by ring
          _ = (2 : ZMod 3) ^ m := by rw [hneg2, one_mul]
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (m + 1) = 3 * m + 3 by ring, e3, pow_succ]; ring
      · rw [show 3 * (m + 1) + 1 = 3 * m + 4 by ring, e4, pow_succ]
        calc (2 : ZMod 3) ^ m = 1 * (2 : ZMod 3) ^ m := (one_mul _).symm
          _ = (2 * 2) * (2 : ZMod 3) ^ m := by rw [h22]
          _ = 2 * ((2 : ZMod 3) ^ m * 2) := by ring
      · rw [show 3 * (m + 1) + 2 = 3 * m + 5 by ring, e5, pow_succ]
        calc (2 : ZMod 3) ^ m = 1 * (2 : ZMod 3) ^ m := (one_mul _).symm
          _ = (2 * 2) * (2 : ZMod 3) ^ m := by rw [h22]
          _ = 2 * ((2 : ZMod 3) ^ m * 2) := by ring
  have hpow : ∀ m : ℕ, (2 : ZMod 3) ^ m ≠ 0 := fun m => pow_ne_zero _ (by decide)
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  change s n ≠ 0
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  interval_cases r
  · rw [Nat.add_zero, (key m).1]; exact hpow m
  · rw [(key m).2.1]; exact mul_ne_zero h2 (hpow m)
  · rw [(key m).2.2]; exact mul_ne_zero h2 (hpow m)

private lemma root_shape (x₀ : ℤ) (n : ℕ) (h : (polyS n).eval x₀ = 0) : Odd n ∧ 4 ∣ x₀ := by
  rcases Int.even_or_odd x₀ with hx | hx
  swap
  · exact absurd h (theoremA x₀ hx n).1
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨m, rfl⟩ := hn
    have := odd_eval_even x₀ hx m
    rw [← two_mul] at h; rw [h] at this
    exact absurd this (by decide)
  refine ⟨hn, ?_⟩
  by_contra h4
  have hx0 : x₀ ≠ 0 := by rintro rfl; exact h4 (dvd_zero _)
  by_cases h1 : n = 1
  · subst h1; rw [eval_S1] at h; exact hx0 h
  have h3 : 3 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hv : padicValInt 2 x₀ ≤ 1 := by
    by_contra hv
    exact h4 (by
      have := (padicValInt_dvd_iff (p := 2) 2 x₀).mpr (Or.inr (by omega))
      simpa using this)
  have hv' : 1 ≤ padicValNat 2 (n - 1) := by
    apply one_le_padicValNat_of_dvd (by omega)
    obtain ⟨k, rfl⟩ := hn; exact ⟨k, by omega⟩
  exact (theoremB x₀ n hn h3 hx hx0 (by omega)).1 h

/-- Lucas congruence modulo every prime `p`: `S_{mp+r}(x) = S_p(x)^m * S_r(x)` in `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (m r : ℕ), r < p → ∀ (x : ZMod p),
    ((OeisA217703.polyS (m * p + r)).map (Int.castRingHom (ZMod p))).eval x =
      (((OeisA217703.polyS p).map (Int.castRingHom (ZMod p))).eval x) ^ m *
        ((OeisA217703.polyS r).map (Int.castRingHom (ZMod p))).eval x

/-- Certifying prime conjecture restricted to the surviving 1/6 of negative integers:
every negative integer `x0` with `4 | x0` and `x0 % 3 != 2` admits a prime `p`
for which `S_p(x0) != 0 (mod p)` and `S_r(x0) != 0 (mod p)` for all `r < p`. -/
def H2 : Prop :=
  ∀ (x₀ : ℤ), x₀ < 0 → 4 ∣ x₀ → x₀ % 3 ≠ 2 →
    ∃ p : ℕ, p.Prime ∧
      ((OeisA217703.polyS p).map (Int.castRingHom (ZMod p))).eval (x₀ : ZMod p) ≠ 0 ∧
      ∀ r : ℕ, r < p →
        ((OeisA217703.polyS r).map (Int.castRingHom (ZMod p))).eval (x₀ : ZMod p) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA217703_conjecture_1_R2.H2 := by
  intro hLucas hCert n d hn hd _hdvd hroot
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℤ, x₀ = 1 - d := ⟨1 - d, rfl⟩
  rw [← hx₀] at hroot
  by_cases hx0 : x₀ = 0
  · rw [hx0] at hroot
    exact eval_zero_ne_zero n hn hroot
  · have hxneg : x₀ < 0 := by omega
    obtain ⟨_hn_odd, h4x⟩ := root_shape x₀ n hroot
    by_cases hx3 : x₀ % 3 = 2
    · have hx3z : (x₀ : ZMod 3) = 2 := by
        have hdecomp : x₀ = 3 * (x₀ / 3) + 2 := by omega
        rw [hdecomp]; push_cast
        simp [show (3 : ZMod 3) = 0 from rfl]
      have hne3 := eval_ne_zero_mod_three x₀ hx3z n
      rw [hroot] at hne3
      exact hne3 (by simp)
    · obtain ⟨p, hp, hSp, hSr⟩ := hCert x₀ hxneg h4x hx3
      have : Fact p.Prime := ⟨hp⟩
      have hdiv : (n / p) * p + n % p = n := by
        rw [mul_comm]; exact Nat.div_add_mod n p
      have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
      have hluc := hLucas p hp (n / p) (n % p) hmod_lt (x₀ : ZMod p)
      rw [hdiv] at hluc
      have heval0 : ((polyS n).map (Int.castRingHom (ZMod p))).eval (x₀ : ZMod p) = 0 := by
        change ((polyS n).map (Int.castRingHom (ZMod p))).eval ((Int.castRingHom (ZMod p)) x₀) = 0
        rw [Polynomial.eval_map_apply, hroot, map_zero]
      rw [heval0] at hluc
      have hne0 : (((polyS p).map (Int.castRingHom (ZMod p))).eval (x₀ : ZMod p)) ^ (n / p) *
          ((polyS (n % p)).map (Int.castRingHom (ZMod p))).eval (x₀ : ZMod p) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hSp) (hSr (n % p) hmod_lt)
      exact hne0 hluc.symm

end OMA.R_OeisA217703_conjecture_1_R2_H2_R1
