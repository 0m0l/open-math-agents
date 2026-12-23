import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R3
import Mathlib

open Nat Finset OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R3.H2 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have h2 : 2 ∣ n := by
    by_contra h
    have := small_two_exponent hn (by simp [factorization_eq_zero_of_not_dvd h])
    omega
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have key (g : ℕ → ℚ) : ∏ p ∈ n.primeFactors, g p = g 2 * ((∏ p ∈ R, g p) * ∏ p ∈ S, g p) := by
    rw [← mul_prod_erase _ _ (mem_primeFactors.2 ⟨prime_two, h2, hpos.ne'⟩),
      ← prod_union (disjoint_filter.2 fun _ _ h h' => h.2 h'.2)]
    congr 2
    ext
    simp [R, S]
    tauto
  have hA : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast (sum_udiv_eq_prod hpos.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hB : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = n := by
    exact_mod_cast prod_primeFactors_pow_self hpos.ne'
  have hZ : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) * ∏ p ∈ S, (p : ℚ) ^ n.factorization p =
      ∏ p ∈ S, (1 + (p : ℚ) ^ n.factorization p) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p hp => by
      rw [(mem_filter.1 hp).2.2, pow_one, add_mul, inv_mul_cancel₀ (cast_ne_zero.2 (pos_of_mem_primeFactors (mem_filter.1 hp).1).ne'), one_mul, add_comm]
  rw [key, ← hZ] at hA
  rw [key] at hB
  refine ⟨?_, ?_⟩
  · rw [← prod_pow]
    exact prod_le_prod' fun q hq => Nat.pow_le_pow_right (pos_of_mem_primeFactors (mem_filter.1 hq).1) (by
      have := (mem_filter.1 hq).2.2
      have := (Finsupp.mem_support_iff (f := n.factorization)).1 (mem_filter.1 hq).1
      omega)
  · rw [div_eq_iff (by positivity)]
    apply mul_right_cancel₀ (right_ne_zero_of_mul (right_ne_zero_of_mul (hB.trans_ne (cast_ne_zero.2 hpos.ne'))))
    push_cast at hA hB ⊢
    linear_combination 2 * hB - hA
