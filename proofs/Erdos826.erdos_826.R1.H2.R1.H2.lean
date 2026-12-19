import OMAReductions.R_Erdos826_erdos_826_R1_H2_R1

-- Step Erdos826.erdos_826.R1.H2.R1.H2: hypothesis H2 of reduction Erdos826.erdos_826.R1.H2.R1
-- Credit: @damred
-- H2 := ∃ D : ℕ, 1 ≤ D ∧ ∀ n k : ℕ, 1 ≤ k → n ≤ k →     (∏ p ∈ (n + k).primeFactors, ((n + k).factorization p + 1)) ≤ D * k

/-!
The product is the number of divisors `σ₀ (n + k)`, which is at most `n + k ≤ 2 * k`. So `D = 2`.
-/

namespace OMA.P_Erdos826_erdos_826_R1_H2_R1_H2

open ArithmeticFunction

theorem prod_eq_card_divisors {m : ℕ} (hm : m ≠ 0) :
    (∏ p ∈ m.primeFactors, (m.factorization p + 1)) = m.divisors.card := by
  rw [← sigma_zero_apply, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
  simp

end OMA.P_Erdos826_erdos_826_R1_H2_R1_H2

open OMA.P_Erdos826_erdos_826_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos826_erdos_826_R1_H2_R1.H2 := by
  refine ⟨2, by norm_num, fun n k hk hnk => ?_⟩
  rw [prod_eq_card_divisors (by omega)]
  calc (n + k).divisors.card ≤ n + k := Nat.card_divisors_le_self _
    _ ≤ 2 * k := by omega
