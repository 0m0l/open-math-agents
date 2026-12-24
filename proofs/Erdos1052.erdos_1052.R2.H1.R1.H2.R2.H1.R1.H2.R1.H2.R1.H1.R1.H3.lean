import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  refine ⟨?_, ?_⟩
  · have h1 : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
      exact_mod_cast (sum_udiv_eq_prod hpos.ne').symm.trans hsum
    have h2 : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
      exact_mod_cast prod_primeFactors_pow_self hpos.ne'
    rw [Finset.prod_congr rfl fun (p : ℕ) hp => (by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      field_simp; ring : 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p),
      Finset.prod_div_distrib, h1, h2]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  · refine (Finset.prod_le_prod (fun q _ => by positivity) fun q hq => ?_).trans
      ((odd_square_tail _ 3 le_rfl fun q hq => ?_).trans (by norm_num))
    · obtain ⟨hq, -, h⟩ := Finset.mem_filter.1 hq
      have h0 := (Nat.prime_of_mem_primeFactors hq).pos
      have := inv_anti₀ (by positivity : (0 : ℚ) < (q : ℚ) ^ 2)
        (pow_le_pow_right₀ (by exact_mod_cast h0 : (1 : ℚ) ≤ q) h)
      linarith
    · obtain ⟨hq, h, -⟩ := Finset.mem_filter.1 hq
      have hp := Nat.prime_of_mem_primeFactors hq
      exact ⟨by have := hp.two_le; omega, hp.odd_of_ne_two h⟩
