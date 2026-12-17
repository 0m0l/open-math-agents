import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.LinearCombination

-- Credit: @ddanila

namespace OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1

open Finset

private def rangeMoment (R : Type*) [CommRing R] (q k : ℕ) : R :=
  ∑ i ∈ range q, (i : R) ^ k

private theorem map_rangeMoment {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n k : ℕ) : f (rangeMoment R n k) = rangeMoment S n k := by
  simp [rangeMoment, map_sum]

private theorem bernoulli_valuation_le_one_of_lt (q i : ℕ) [Fact q.Prime]
    (hi : i + 1 < q) : Rat.padicValuation q (bernoulli i) ≤ 1 := by
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨j, rfl⟩ := he
    rw [← two_mul] at hi ⊢
    let s := (range (2 * j + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * j
    let c := ∑ p ∈ s, (1 : ℚ) / p
    have hc : ¬ q ∣ c.den := by
      have hcop : (∏ p ∈ s, ((1 : ℚ) / p).den).Coprime q := by
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hmem := mem_filter.mp hp
        have hprime := hmem.2.1
        have hlt : p < q := by
          have := mem_range.mp hmem.1
          omega
        rw [show ((1 : ℚ) / p).den = p by simp [hprime.ne_zero]]
        exact (Nat.coprime_primes hprime Fact.out).mpr (ne_of_lt hlt)
      exact ((Fact.out : q.Prime).coprime_iff_not_dvd).mp
        (Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) hcop).symm
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
    change (z : ℚ) = bernoulli (2 * j) + c at hz
    rw [show bernoulli (2 * j) = (z : ℚ) - c by linarith]
    exact (Rat.padicValuation q).map_sub_le
      (by rw [Rat.padicValuation_cast]; exact Int.padicValuation_le_one q z)
      (Rat.padicValuation_le_one_iff.mpr hc)
  · by_cases h : i = 1
    · subst i
      rw [Rat.padicValuation_le_one_iff, bernoulli_one]
      norm_num
      exact fun h => (not_le_of_gt hi) (Nat.le_of_dvd (by decide : 0 < 2) h)
    · rw [bernoulli_eq_zero_of_odd ho (by obtain ⟨j, hj⟩ := ho; omega)]
      simp

private theorem bernoulli_moment_decomp (q k : ℕ) [Fact q.Prime]
    (hbound : k + 1 < q) (hm : (q : ℤ) ∣ rangeMoment ℤ q k) :
    ∃ (z : ℤ) (r : ℚ), rangeMoment ℤ q k = (q : ℤ) * z ∧
      (z : ℚ) = bernoulli k + (q : ℚ) * r ∧
      Rat.padicValuation q r ≤ 1 ∧
      (bernoulli (k - 1) = 0 → Rat.padicValuation q r < 1) := by
  let v := Rat.padicValuation q
  let f (i : ℕ) : ℚ := bernoulli i * ((k + 1).choose i) * (q : ℚ) ^ (k - 1 - i) /
    ((k + 1 : ℕ) : ℚ)
  let r := ∑ i ∈ range k, f i
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hd0 : (((k + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hcast : ((rangeMoment ℤ q k : ℤ) : ℚ) = (q : ℚ) * bernoulli k + (q : ℚ) ^ 2 * r := by
    change Int.castRingHom ℚ (rangeMoment ℤ q k) = _
    rw [map_rangeMoment, rangeMoment, sum_range_pow, sum_range_succ, mul_sum]
    rw [Nat.choose_succ_self_right, show k + 1 - k = 1 by omega, pow_one]
    have hlast : bernoulli k * (↑(k + 1) : ℚ) * q / (↑k + 1) = q * bernoulli k := by
      push_cast
      field_simp
    rw [hlast, add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    rw [show k + 1 - i = 2 + (k - 1 - i) by omega, pow_add]
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hden : v (((k + 1 : ℕ) : ℚ)) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
      Int.natCast_dvd_natCast]
    exact fun h => (not_le_of_gt hbound) (Nat.le_of_dvd (by omega) h)
  have hnat (i : ℕ) : v (i : ℚ) ≤ 1 := by
    rw [← Int.cast_natCast]
    exact Int.padicValuation_le_one q i
  have hvq : v (q : ℚ) < 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]
  have hr : v r ≤ 1 := by
    apply v.map_sum_le
    intro i hi
    have hi' := mem_range.mp hi
    change v (f i) ≤ 1
    simp only [f, map_div₀, map_mul, map_pow, hden, div_one]
    exact mul_le_one' (mul_le_one' (bernoulli_valuation_le_one_of_lt q i (by omega)) (hnat _))
      (pow_le_one₀ zero_le hvq.le)
  obtain ⟨z, hz⟩ := hm
  have he : (z : ℚ) = bernoulli k + (q : ℚ) * r := by
    rw [hz, Int.cast_mul, Int.cast_natCast] at hcast
    apply mul_left_cancel₀ hq0
    linear_combination hcast
  refine ⟨z, r, hz, he, hr, ?_⟩
  intro hb
  apply v.map_sum_lt (by simp)
  intro i hi
  have hi' := mem_range.mp hi
  change v (f i) < 1
  by_cases h : i = k - 1
  · simp [f, h, hb]
  · simp only [f, map_div₀, map_mul, map_pow, hden, div_one]
    have hcoef := mul_le_one' (bernoulli_valuation_le_one_of_lt q i (by omega))
      (hnat ((k + 1).choose i))
    have hpow := pow_lt_one₀ zero_le hvq (by omega : k - 1 - i ≠ 0)
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hcoef) hpow

private theorem int_valuation_lt_prime_iff_square_dvd (q : ℕ) [Fact q.Prime] (z : ℤ) :
    Rat.padicValuation q (z : ℚ) < Rat.padicValuation q (q : ℚ) ↔ (q : ℤ) ^ 2 ∣ z := by
  let v := Rat.padicValuation q
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hvq : 0 < v (q : ℚ) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hq0
  by_cases hd : (q : ℤ) ∣ z
  · obtain ⟨t, rfl⟩ := hd
    rw [Int.cast_mul, Int.cast_natCast, map_mul, mul_lt_iff_lt_one_right hvq,
      Rat.padicValuation_cast, Int.padicValuation_lt_one_iff, pow_two,
      mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)]
  · have hn := Int.padicValuation_eq_one_iff.mpr hd
    rw [Rat.padicValuation_cast, hn, ← Int.cast_natCast, Rat.padicValuation_cast]
    exact iff_of_false (not_lt_of_ge (Int.padicValuation_le_one q _))
      (fun h => hd ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans h))

private theorem rat_valuation_lt_prime_iff_square_dvd_num (q : ℕ) [Fact q.Prime] (x : ℚ)
    (hx : Rat.padicValuation q x ≤ 1) :
    Rat.padicValuation q x < Rat.padicValuation q (q : ℚ) ↔ (q : ℤ) ^ 2 ∣ x.num := by
  have hd : ¬ (q : ℤ) ∣ (x.den : ℤ) := by
    exact fun h => (Rat.padicValuation_le_one_iff.mp hx) (Int.natCast_dvd_natCast.mp h)
  have he : Rat.padicValuation q (x.den : ℚ) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    exact hd
  nth_rw 1 [← x.num_div_den]
  rw [map_div₀, he, div_one, int_valuation_lt_prime_iff_square_dvd]

private theorem bernoulli_num_of_cube_dvd_moment (q k : ℕ) [Fact q.Prime]
    (hk : 4 ≤ k) (heven : Even k) (hbound : k + 1 < q)
    (hdiv : (q : ℤ) ^ 3 ∣ rangeMoment ℤ q k) : (q : ℤ) ^ 2 ∣ (bernoulli k).num := by
  let v := Rat.padicValuation q
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hvq : 0 < v (q : ℚ) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hq0
  have hm := (pow_dvd_pow (q : ℤ) (by decide : 1 ≤ 3)).trans hdiv
  rw [pow_one] at hm
  obtain ⟨z, r, hz, he, _, htail⟩ := bernoulli_moment_decomp q k hbound hm
  have hodd : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := heven
    exact ⟨j - 1, by omega⟩
  have hr := htail (bernoulli_eq_zero_of_odd hodd (by omega))
  have hqr : v ((q : ℚ) * r) < v (q : ℚ) := by
    rw [map_mul, mul_lt_iff_lt_one_right hvq]
    exact hr
  rw [hz, pow_succ', mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0),
    ← int_valuation_lt_prime_iff_square_dvd] at hdiv
  rw [← rat_valuation_lt_prime_iff_square_dvd_num q _ (bernoulli_valuation_le_one_of_lt q k hbound)]
  rw [show bernoulli k = (z : ℚ) - (q : ℚ) * r by linarith]
  exact v.map_sub_lt hdiv hqr

/-- Exclude square divisibility of the Bernoulli numerator at prime inputs. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ¬ (p : ℤ)^2 ∣ (bernoulli (p - 3)).num

/-- Exclude the simultaneous local tests at composite inputs with no aligned divisor. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n → ¬ n.Prime →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p^(2*d.factorization p)).totient]) →
    ¬ (¬ 3 ∣ n ∧
        (∀ p : ℕ, p.Prime → p ∣ n →
          5 ≤ p ∧ (p : ℤ)^3 ∣ ∑ i ∈ range p, (i : ℤ)^(n - 3)) ∧
        (∀ p a t : ℕ, p.Prime → n = p^(a + 1) * t → 0 < t → t.Coprime p →
          ((p : ℤ)^(a + 1))^3 ∣ ∑ i ∈ range (p^(a + 1)), (i : ℤ)^(n - 3)))

theorem main : H1 → H2 → OMA.R_oeis_a284760_R2_H2_R1_H1_R1.H2 := by
  intro hprime hcomposite n hn ho hnone htests
  by_cases hp : n.Prime
  · let : Fact n.Prime := ⟨hp⟩
    have he : Even (n - 3) := by
      obtain ⟨j, hj⟩ := ho
      exact ⟨j - 1, by omega⟩
    have hd := (htests.2.1 n hp (dvd_refl n)).2
    exact hprime n hp hn (bernoulli_num_of_cube_dvd_moment n (n - 3) (by omega) he (by omega) hd)
  · exact hcomposite n hn ho hp hnone htests

end OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1
