import OMAReductions.R_Erdos686_erdos_686_variants_four_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1.H2 := by
  intro k a b hka hab
  have hkb : k ≤ b := hka.trans hab
  have hk : 0 < k.factorial := Nat.factorial_pos k
  have e1 : ∀ n, k.factorial * n.choose k = ∏ i ∈ Finset.range k, (n - i) := by
    intro n
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hk
    have h1 : k.factorial * (b ^ k * a.choose k) = ∏ i ∈ Finset.range k, (b * (a - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← e1]; ring
    have h2 : k.factorial * (a ^ k * b.choose k) = ∏ i ∈ Finset.range k, (a * (b - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← e1]; ring
    rw [h1, h2]
    apply Finset.prod_le_prod'
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hia : i ≤ a := by omega
    have hib : i ≤ b := by omega
    zify [hia, hib]
    have hab' : (a:ℤ) ≤ b := by exact_mod_cast hab
    nlinarith [mul_nonneg (sub_nonneg.2 hab') (Int.natCast_nonneg i)]
  · apply Nat.le_of_mul_le_mul_left _ hk
    have h1 : k.factorial * ((a + 1 - k) ^ k * b.choose k) = ∏ i ∈ Finset.range k, ((a + 1 - k) * (b - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← e1]; ring
    have h2 : k.factorial * ((b + 1 - k) ^ k * a.choose k) = ∏ i ∈ Finset.range k, ((b + 1 - k) * (a - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← e1]; ring
    rw [h1, h2]
    apply Finset.prod_le_prod'
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hia : i ≤ a := by omega
    have hib : i ≤ b := by omega
    have h3 : k ≤ a + 1 := by omega
    have h4 : k ≤ b + 1 := by omega
    zify [hia, hib, h3, h4]
    have hab' : (a:ℤ) ≤ b := by exact_mod_cast hab
    have hi'' : (i:ℤ) + 1 ≤ k := by exact_mod_cast hi'
    nlinarith [mul_nonneg (sub_nonneg.2 hab') (sub_nonneg.2 hi'')]
