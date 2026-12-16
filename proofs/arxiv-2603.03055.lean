import OMAStatements.S_arxiv_2603_03055
import Mathlib

open Polynomial in
theorem paramMonic (p : ℕ) [Fact p.Prime] : (OMA.S_arxiv_2603_03055.parameter p).Monic ∧
    (OMA.S_arxiv_2603_03055.parameter p).natDegree = 3 := by
  · have e : OMA.S_arxiv_2603_03055.parameter p = X ^ 3 + X := by
      unfold OMA.S_arxiv_2603_03055.parameter; ring
    rw [e]
    refine ⟨?_, ?_⟩
    · monicity!
    · compute_degree!

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := by
  intro p hp h5
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  set d := (p - 1) / 2 with hd
  have h3d : p ≤ 3 * d := by omega
  obtain ⟨hm, hdeg⟩ := paramMonic p
  have LHS : ((OMA.S_arxiv_2603_03055.legendreHW p).comp (OMA.S_arxiv_2603_03055.parameter p)).coeff (3 * d) = 1 := by
    simp only [OMA.S_arxiv_2603_03055.legendreHW, ← hd]
    rw [Polynomial.sum_comp, finset_sum_coeff, Finset.sum_eq_single d]
    · rw [monomial_comp, coeff_C_mul, Nat.choose_self, Nat.cast_one, one_pow, one_mul]
      have := (hm.pow d).coeff_natDegree
      rwa [hm.natDegree_pow, hdeg, mul_comm] at this
    · intro j hj hjd
      rw [monomial_comp, coeff_C_mul]
      have hj' : j < d := by have := Finset.mem_range.mp hj; omega
      rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [hm.natDegree_pow, hdeg]; omega
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have RHS : (OMA.S_arxiv_2603_03055.truncatedPeriod p).coeff (3 * d) = 0 := by
    simp only [OMA.S_arxiv_2603_03055.truncatedPeriod, finset_sum_coeff, coeff_monomial]
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    rw [if_neg (by omega)]
  constructor
  · intro h
    have := congrArg (fun q => q.coeff (3 * d)) h
    simp only [LHS, RHS] at this
    exact one_ne_zero this
  · intro h
    have := congrArg (fun q => q.coeff (3 * d)) h
    simp only [LHS, coeff_neg, RHS, neg_zero] at this
    exact one_ne_zero this
