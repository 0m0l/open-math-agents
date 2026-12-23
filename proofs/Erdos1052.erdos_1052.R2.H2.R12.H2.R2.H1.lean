import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2
open Nat Finset

/-- The bound on the divisor count makes each possible number a divisor of one factorial power. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2.H1 := by
  intro P D
  let B := P.factorial ^ (D - 1)
  have hB : B ≠ 0 := pow_ne_zero _ (factorial_ne_zero _)
  apply B.divisors.finite_toSet.subset
  rintro a ⟨ha, hD, hP⟩
  refine mem_divisors.mpr ⟨(factorization_prime_le_iff_dvd ha.ne' hB).mp ?_, hB⟩
  intro p hp
  by_cases h : a.factorization p = 0
  · simp [h]
  have hmem := mem_primeFactors.mpr ⟨hp, dvd_of_factorization_pos h, ha.ne'⟩
  have hcount := (card_le_card
    (divisors_subset_of_dvd ha.ne' (ordProj_dvd a p))).trans hD
  simp only [divisors_prime_pow hp, card_map, card_range] at hcount
  rw [← hp.pow_dvd_iff_le_factorization hB]
  have hExp : a.factorization p ≤ D - 1 := by omega
  exact dvd_trans (pow_dvd_pow p hExp)
    (pow_dvd_pow_of_dvd (dvd_factorial hp.pos (hP p hmem)) (D - 1))
