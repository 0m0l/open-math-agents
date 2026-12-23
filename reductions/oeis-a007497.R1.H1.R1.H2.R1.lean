import OMAReductions.R_oeis_a007497_R1_H1_R1

/-!
Reduction `oeis-a007497.R1.H1.R1.H2.R1` of `oeis-a007497.R1.H1.R1.H2`.

Eliminates the parity hypothesis `¬ 2 ∣ a n` (`55 < n`) by proving that
`¬ 2 ∣ ArithmeticFunction.sigma 1 m` (`m ≠ 0`) implies `m = k ^ 2 ∨ m = 2 * k ^ 2`
for some `k > 0`, and splits the bound into those two structural cases.
-/

namespace OMA.R_oeis_a007497_R1_H1_R1_H2_R1

open OMA.S_oeis_a007497

private lemma a_pos : ∀ n : ℕ, 0 < a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_pos (n + 1)
    change 0 < ArithmeticFunction.sigma 1 (a (n + 1))
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ (a (n + 1)).divisors := Nat.one_mem_divisors.mpr ih.ne'
    exact lt_of_lt_of_le (by norm_num) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1)

private lemma sigma_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hp_mod : p % 2 = 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp_mod, one_pow]
    omega

private lemma not_two_dvd_sigma_prime_pow_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    ¬ 2 ∣ ArithmeticFunction.sigma 1 (p ^ e) ↔ Even e := by
  rw [Nat.dvd_iff_mod_eq_zero, sigma_prime_pow_mod_two hp hp2 e, Nat.even_iff]
  omega

private lemma sigma_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    ArithmeticFunction.sigma 1 m =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  simp only [mul_one]

private lemma even_factorization_of_odd_sigma {m p : ℕ} (hm : m ≠ 0)
    (hodd : ¬ 2 ∣ ArithmeticFunction.sigma 1 m) (hp : p ∈ m.primeFactors) (hp2 : p ≠ 2) :
    Even (m.factorization p) := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  rw [← not_two_dvd_sigma_prime_pow_iff hp_prime hp2]
  intro hdvd
  apply hodd
  rw [sigma_eq_prod_primeFactors hm]
  exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ hp)

private lemma odd_sigma_imp_sq_or_two_mul_sq {m : ℕ} (hm : m ≠ 0)
    (hodd : ¬ 2 ∣ ArithmeticFunction.sigma 1 m) :
    ∃ k : ℕ, 0 < k ∧ (m = k ^ 2 ∨ m = 2 * k ^ 2) := by
  let S := m.primeFactors.erase 2
  let u := ∏ p ∈ S, p ^ (m.factorization p / 2)
  have hu_pos : 0 < u := by
    apply Finset.prod_pos
    intro p hpS
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hpS).2).pos _
  have hm_prod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hm
  have hu_sq : u ^ 2 = ∏ p ∈ S, p ^ m.factorization p := by
    dsimp only [u]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hpS => ?_
    rw [← pow_mul]
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_erase.mp hpS).2
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
    obtain ⟨r, hr⟩ := even_factorization_of_odd_sigma hm hodd hp_mem hp2
    congr 1
    omega
  have hm_eq : m = 2 ^ (m.factorization 2) * u ^ 2 := by
    rw [hu_sq]
    conv_lhs => rw [← hm_prod]
    by_cases h2 : 2 ∈ m.primeFactors
    · exact (Finset.mul_prod_erase m.primeFactors (fun p => p ^ m.factorization p) h2).symm
    · have hf2 : m.factorization 2 = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact h2
      rw [hf2, pow_zero, one_mul]
      simp [S, Finset.erase_eq_of_notMem h2]
  set e := m.factorization 2
  rcases Nat.even_or_odd e with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨2 ^ r * u, Nat.mul_pos (pow_pos (by norm_num) r) hu_pos, Or.inl ?_⟩
    rw [hm_eq, hr]; ring
  · refine ⟨2 ^ r * u, Nat.mul_pos (pow_pos (by norm_num) r) hu_pos, Or.inr ?_⟩
    rw [hm_eq, hr]; ring

/-- Case 1: `a (n - 1)` is a positive square `k ^ 2`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 55 < n → 0 < k → a (n - 1) = k ^ 2 →
    (1 / 2 : ℝ) * Real.log n <
      ∏ p ∈ (ArithmeticFunction.sigma 1 (k ^ 2)).primeFactors, (1 + (p : ℝ)⁻¹)

/-- Case 2: `a (n - 1)` is twice a positive square `2 * k ^ 2`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 55 < n → 0 < k → a (n - 1) = 2 * k ^ 2 →
    (1 / 2 : ℝ) * Real.log n <
      ∏ p ∈ (ArithmeticFunction.sigma 1 (2 * k ^ 2)).primeFactors, (1 + (p : ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H1_R1.H2 := by
  intro h1 h2 n hn hodd
  have ha_eq : a n = ArithmeticFunction.sigma 1 (a (n - 1)) := by
    have hsplit : n = (n - 2) + 2 := by omega
    have hprev : n - 1 = (n - 2) + 1 := by omega
    rw [hprev]
    conv_lhs => rw [hsplit]
    rfl
  rw [ha_eq] at hodd ⊢
  obtain ⟨k, hk, hform⟩ := odd_sigma_imp_sq_or_two_mul_sq (a_pos (n - 1)).ne' hodd
  rcases hform with hsq | h2sq
  · rw [hsq]; exact h1 n k hn hk hsq
  · rw [h2sq]; exact h2 n k hn hk h2sq

end OMA.R_oeis_a007497_R1_H1_R1_H2_R1
