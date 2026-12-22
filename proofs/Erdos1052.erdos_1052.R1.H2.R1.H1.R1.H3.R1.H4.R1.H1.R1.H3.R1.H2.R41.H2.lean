import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R41

/-!
Graham's terminal-prime observation, in Hankyone's reduction PR 106782.
Hankyone previously formalized this same step in PR 106853, filed before
the reduction merged. This proof uses adammcarter's unitary-product
divisibility lemma from the registered ancestor.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := pp.odd_of_ne_two hp2
  have split : p + 1 = 2 * (k + 1) := by omega
  have source : p + 1 ∣ 2 * n :=
    dvd_two_mul_of_src hn hp (by simp [hexp, Nat.add_comm])
  refine ⟨(p + 1).factorization 2, Nat.eq_pow_of_factorization_eq_single (by omega) ?_⟩
  ext q
  by_cases atTwo : q = 2
  · subst q
    simp
  · by_cases absent : (p + 1).factorization q = 0
    · simp [Finsupp.single_apply, atTwo, absent, Ne.symm atTwo]
    · have mem : q ∈ (p + 1).primeFactors := Finsupp.mem_support_iff.mpr absent
      have prime := Nat.prime_of_mem_primeFactors mem
      have divides := Nat.dvd_of_mem_primeFactors mem
      have cop := cop2 prime atTwo
      have dn : q ∣ n := cop.dvd_of_dvd_mul_left (divides.trans source)
      have small : q ∣ k + 1 := cop.dvd_of_dvd_mul_left (split ▸ divides)
      have low := hmin q (Nat.mem_primeFactors.mpr ⟨prime, dn, hn.2.ne'⟩) atTwo
      have high := Nat.le_of_dvd (by omega : 0 < k + 1) small
      have := pp.two_le
      omega
