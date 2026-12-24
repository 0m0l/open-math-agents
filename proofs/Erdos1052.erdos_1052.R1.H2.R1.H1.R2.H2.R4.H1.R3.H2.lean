import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3.H2 := by
  intro n hn S hS P
  have h0 := hn.2.ne'
  have hf := congrArg (·.factorization 2) (prod_eq_two_mul hn)
  simp [Nat.factorization_prod, Nat.factorization_mul, h0, Nat.prime_two.factorization_self] at hf
  refine le_trans ?_ ((Finset.sum_union (Finset.disjoint_left.2 fun p hp => (Finset.mem_filter.1 hp).2.2 :
    Disjoint P S)).symm.le.trans ((Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _)
      fun p hp => Nat.mem_primeFactors.2 ⟨((hS p).1 hp).1, (dvd_pow_self p two_ne_zero).trans ((hS p).1 hp).2.2,
        h0⟩)).trans (hf.trans (add_comm _ _)).le))
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  gcongr with p hp p hp
  · obtain ⟨hpf, hp2, hpS⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.1 hpf
    have := hpp.factorization_pos_of_dvd h0 hpn
    have := (hpp.pow_dvd_iff_le_factorization h0).not.1 fun h => hpS ((hS p).2 ⟨hpp, hp2, h⟩)
    have := hpp.eq_two_or_odd
    rw [show n.factorization p = 1 by omega, pow_one,
      ← Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)]
    split_ifs <;> omega
  · exact Nat.prime_two.factorization_pos_of_dvd (by positivity)
      (odd_one.add_odd (((hS p).1 hp).1.odd_of_ne_two ((hS p).1 hp).2.1).pow).two_dvd

