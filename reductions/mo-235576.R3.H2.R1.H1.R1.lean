import OMAReductions.R_mo_235576_R3_H2_R1

-- Reduction mo-235576.R3.H2.R1.H1.R1 of step mo-235576.R3.H2.R1.H1
-- Credit: @lee-pedri
-- The divisor embedding below is adapted from the parent reduction (#340299).
-- For 3 ∣ b, a second prime p ≤ 26 forces the divisor sum above the target:
-- 2 σ((3p)²) = 26(1+p+p²) ≥ 27p². This bound propagates to all multiples.

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1

open ArithmeticFunction

private lemma sigma_one_mul_ge_mul_sigma {d k : ℕ} (hk : k ≠ 0) :
    sigma 1 d * k ≤ sigma 1 (d * k) := by
  have hsub : d.divisors.image (· * k) ⊆ (d * k).divisors := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have ha_d : a ∣ d := (Nat.mem_divisors.mp ha).1
    have hd_ne : d ≠ 0 := (Nat.mem_divisors.mp ha).2
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right ha_d k, mul_ne_zero hd_ne hk⟩
  calc sigma 1 d * k
      = (∑ a ∈ d.divisors, a) * k := by simp [ArithmeticFunction.sigma_apply]
    _ = ∑ a ∈ d.divisors, a * k := Finset.sum_mul _ _ _
    _ = ∑ x ∈ d.divisors.image (· * k), x := by
          rw [Finset.sum_image]
          intro a _ b _ h
          exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) h
    _ ≤ ∑ x ∈ (d * k).divisors, x := Finset.sum_le_sum_of_subset hsub
    _ = sigma 1 (d * k) := by simp [ArithmeticFunction.sigma_apply]

private lemma pair_bound {p : ℕ} (hp : p.Prime) (hne : 3 ≠ p) (hs : p ≤ 26) :
    3 * (3 * p) ^ 2 ≤ 2 * sigma 1 ((3 * p) ^ 2) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    (Nat.coprime_pow_primes 2 2 Nat.prime_three hp hne),
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have h : p ^ 2 ≤ 26 * p := by
    rw [sq]
    exact Nat.mul_le_mul_right p hs
  omega

private lemma exclude_factor {d b : ℕ} (hb : b ≠ 0) (hd : d ∣ b)
    (h : 3 * d ^ 2 ≤ 2 * sigma 1 (d ^ 2)) :
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by intro e; simp [e] at hb
  have bound : 3 * (d * k) ^ 2 ≤ 2 * sigma 1 ((d * k) ^ 2) := by
    rw [mul_pow, ← mul_assoc]
    calc
      _ ≤ 2 * sigma 1 (d ^ 2) * k ^ 2 := Nat.mul_le_mul_right _ h
      _ = 2 * (sigma 1 (d ^ 2) * k ^ 2) := mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (sigma_one_mul_ge_mul_sigma (pow_ne_zero 2 hk))
  have hpos := Nat.one_le_pow 2 (d * k) (Nat.pos_of_ne_zero hb)
  omega

def H1 : Prop :=
  ∀ b : ℕ, Odd b → b.primeFactors.Nontrivial → ¬ 3 ∣ b →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

def H2 : Prop :=
  ∀ b : ℕ, Odd b → b.primeFactors.Nontrivial → 3 ∣ b →
    (∀ p : ℕ, p.Prime → p ∣ b → p ≠ 3 → 26 < p) →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1.H1 := by
  intro h1 h2 b ho hf _h15 heq
  by_cases h3 : 3 ∣ b
  · refine h2 b ho hf h3 ?_ heq
    intro p hp hd hne
    by_contra hs
    have hb : b ≠ 0 := by rintro rfl; simp at ho
    have hd' := ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hne)).mul_dvd_of_dvd_of_dvd h3 hd
    exact exclude_factor hb hd' (pair_bound hp (Ne.symm hne) (by omega)) heq
  · exact h1 b ho hf h3 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1
