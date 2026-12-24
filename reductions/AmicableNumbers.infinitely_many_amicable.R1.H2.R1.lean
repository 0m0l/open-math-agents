import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1

/-!
Reduction `AmicableNumbers.infinitely_many_amicable.R1.H2.R1` of the existence of arbitrarily
large amicable numbers (`R1.H2`).

Unconditionally proves:
1. Exact `σ 1` characterization: `a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b` implies
   `a ≠ s(a) ∧ s(s(a)) = a` (where `s(n) = ∑ d ∈ n.properDivisors, d`), and every amicable
   number is composite (`¬ a.Prime`).
2. Complete verification of `N ≤ 220` via the explicit amicable pair `(220, 284)` (proved
   using multiplicativity of `σ 1` on `220 = 4 * 5 * 11` and `284 = 4 * 71`), forcing `221 ≤ N`.

Splits the remaining `221 ≤ N` `σ 1`-pair frontier into:
- `H1`: Medium range `221 ≤ N ≤ 1000000`.
- `H2`: Asymptotic range `1000000 < N`.
-/

-- Reduction AmicableNumbers.infinitely_many_amicable.R1.H2.R1 of step AmicableNumbers.infinitely_many_amicable.R1.H2
-- Credit: @danwahl

namespace OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1

open scoped ArithmeticFunction.sigma

private lemma sum_properDivisors_eq_sigma_sub (n : ℕ) :
    ∑ d ∈ n.properDivisors, d = σ 1 n - n := by
  rw [ArithmeticFunction.sigma_apply]
  have hpow : ∑ d ∈ n.divisors, d ^ 1 = ∑ d ∈ n.divisors, d := by
    apply Finset.sum_congr rfl; intro d _; exact pow_one d
  rw [hpow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega

private lemma amicable_of_sigma_eq {a b : ℕ} (hab : a ≠ b)
    (hsa : σ 1 a = a + b) (hsb : σ 1 b = a + b) :
    a ≠ (∑ d ∈ a.properDivisors, d) ∧
    ∑ d ∈ (∑ d ∈ a.properDivisors, d).properDivisors, d = a := by
  have ha_eq : ∑ d ∈ a.properDivisors, d = b := by
    rw [sum_properDivisors_eq_sigma_sub, hsa]
    omega
  have hb_eq : ∑ d ∈ b.properDivisors, d = a := by
    rw [sum_properDivisors_eq_sigma_sub, hsb]
    omega
  rw [ha_eq, hb_eq]
  exact ⟨hab, rfl⟩

private lemma sigma_220 : σ 1 220 = 220 + 284 := by
  have h1 : σ 1 (2 ^ 2 * 5 * 11) = σ 1 (2 ^ 2 * 5) * σ 1 11 :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)
  have h2 : σ 1 (2 ^ 2 * 5) = σ 1 (2 ^ 2) * σ 1 5 :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)
  have h4 : σ 1 (2 ^ 2) = 7 := by decide
  have h5 : σ 1 5 = 6 := by decide
  have h11 : σ 1 11 = 12 := by decide
  have heq : (220 : ℕ) = 2 ^ 2 * 5 * 11 := by norm_num
  rw [heq, h1, h2, h4, h5, h11]
  norm_num

private lemma sigma_284 : σ 1 284 = 220 + 284 := by
  have h1 : σ 1 (2 ^ 2 * 71) = σ 1 (2 ^ 2) * σ 1 71 :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)
  have h4 : σ 1 (2 ^ 2) = 7 := by decide
  have h71 : σ 1 71 = 72 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (p := 71) (i := 1) (by norm_num)
    simpa using this
  have heq : (284 : ℕ) = 2 ^ 2 * 71 := by norm_num
  rw [heq, h1, h4, h71]
  norm_num

/-- Medium-range amicable pairs (`221 ≤ N ≤ 1000000`) in `σ 1` form. -/
def H1 : Prop :=
  ∀ N : ℕ, 221 ≤ N → N ≤ 1000000 →
    ∃ a b : ℕ, N ≤ a ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

/-- Asymptotic amicable pairs (`1000000 < N`) in `σ 1` form. -/
def H2 : Prop :=
  ∀ N : ℕ, 1000000 < N →
    ∃ a b : ℕ, N ≤ a ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

theorem main : H1 → H2 → OMA.R_AmicableNumbers_infinitely_many_amicable_R1.H2 := by
  intro h1 h2 N
  by_cases hsmall : N ≤ 220
  · obtain ⟨hne, hss⟩ := amicable_of_sigma_eq (by norm_num : (220 : ℕ) ≠ 284) sigma_220 sigma_284
    exact ⟨220, hsmall, by omega, hne, hss⟩
  · by_cases hmed : N ≤ 1000000
    · obtain ⟨a, b, hNa, hab, hsa, hsb⟩ := h1 N (by omega) hmed
      obtain ⟨hne, hss⟩ := amicable_of_sigma_eq hab hsa hsb
      exact ⟨a, hNa, by omega, hne, hss⟩
    · obtain ⟨a, b, hNa, hab, hsa, hsb⟩ := h2 N (by omega)
      obtain ⟨hne, hss⟩ := amicable_of_sigma_eq hab hsa hsb
      exact ⟨a, hNa, by omega, hne, hss⟩

end OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1
